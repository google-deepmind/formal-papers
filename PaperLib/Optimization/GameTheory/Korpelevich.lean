module

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.Minimax.Extragradient

/-!
# Stampacchia and Minty Gaps, Minty-to-Stampacchia Transfer, and Nemirovski's Ergodic Rate

Merit-gap functionals for Stampacchia and Minty variational inequalities on real inner product
spaces, quantitative Minty-to-Stampacchia gap transfer on convex sets, Nemirovski's ergodic
$O(1 / N)$ Minty-gap convergence rate (`Nemirovski 2004`) over Korpelevich's projected extragradient
iteration (`PaperLib.Optimization.Minimax.Extragradient`), and planar skew-symmetric separation
witnesses:

1. **Gap functionals and transfer**: `GameTheory.stampacchiaGap` and `GameTheory.mintyGap` with
   compact-domain `BddAbove` criteria, nonnegativity on `K`, zero-gap equivalence with
   `GameTheory.IsVariationalInequalitySol`, `mintyGap K G x ≤ stampacchiaGap K G x`, and
   pointwise/set-wide convex-Lipschitz gap transfer alongside its sharp piecewise refinement.
2. **Nemirovski's ergodic $O(1 / N)$ Minty-gap rate**: `GameTheory.ergodicExtragradient` (defined
   over `Optimization.extragradientMidSeq`) achieves pointwise `‖x₀ - z‖ ^ 2 / (2 * α * N)` and
   compact-domain `mintyGap` $O(1 / N)$ bounds under `0 < α` and `α * L ≤ 1`, inducing an
   $O(1 / \sqrt{N})$ `stampacchiaGap` rate.
3. **Planar skew-symmetric witnesses**: on `Metric.closedBall 0 1` in `EuclideanSpace ℝ (Fin 2)`,
   `GameTheory.planarSkew` has exact gaps `‖x‖`, non-degenerate ergodic Minty-gap decay, and
   last-iterate convergence to `0`, whereas projected forward steps stay on the unit circle.

## Main declarations

Unless prefixed by a root namespace, declarations live in namespace `GameTheory`:

- Gap functionals & transfer: `stampacchiaGap`, `mintyGap`, `bddAbove_stampacchiaGap_of_isCompact`,
  `bddAbove_mintyGap_of_isCompact`, `stampacchiaGap_le_iff`, `mintyGap_le_iff`,
  `stampacchiaGap_eq_zero_iff_isVariationalInequalitySol`, `mintyGap_le_stampacchiaGap`,
  `inner_le_div_add_mul_of_minty_bound`, `inner_le_ite_of_minty_bound_convex`,
  `inner_le_of_minty_bound_convex`, `stampacchiaGap_le_of_mintyGap_le`,
  `stampacchiaGap_le_add_mintyGap`.
- Nemirovski ergodic rate & witnesses: `ergodicExtragradient`, `inner_ergodicExtragradient_le`,
  `mintyGap_ergodicExtragradient_le`, `mintyGap_ergodicExtragradient_le_of_sqrt_two`,
  `stampacchiaGap_ergodicExtragradient_le_of_diam`, `isBigO_stampacchiaGap_ergodicExtragradient`,
  `stampacchiaGap_closedBall_planarSkew`, `mintyGap_closedBall_planarSkew`,
  `tendsto_extragradientSeq_closedBall_planarSkew_zero`,
  `mintyGap_ergodicExtragradient_closedBall_planarSkew_le`,
  `norm_projectedForward_closedBall_planarSkew_eq_one`.

## References

* Alberto Bemporad, Tatiana Tatarenko, *Solving Monotone Linear-Quadratic Generalized Nash
  Equilibrium Problems via Quadratic Programming*, arXiv:2608.07336 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open scoped Topology InnerProductSpace

namespace GameTheory

/-! ### Stampacchia and Restricted Minty Gap Functionals -/

section GapFunctionalsAndTransfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Primal (Stampacchia) variational inequality gap functional `sup_{z ∈ K} ⟨G x, x - z⟩`. -/
noncomputable def stampacchiaGap (K : Set E) (G : E → E) (x : E) : ℝ :=
  sSup ((fun z ↦ inner ℝ (G x) (x - z)) '' K)

/-- Definitional unfolding of `GameTheory.stampacchiaGap`. -/
theorem stampacchiaGap_def (K : Set E) (G : E → E) (x : E) :
    stampacchiaGap K G x = sSup ((fun z ↦ inner ℝ (G x) (x - z)) '' K) := by rfl

/-- Dual (restricted Minty) variational inequality gap functional `sup_{z ∈ K} ⟨G z, x - z⟩`. -/
noncomputable def mintyGap (K : Set E) (G : E → E) (x : E) : ℝ :=
  sSup ((fun z ↦ inner ℝ (G z) (x - z)) '' K)

/-- Definitional unfolding of `GameTheory.mintyGap`. -/
theorem mintyGap_def (K : Set E) (G : E → E) (x : E) :
    mintyGap K G x = sSup ((fun z ↦ inner ℝ (G z) (x - z)) '' K) := by rfl

/-- On any compact set `K`, `z ↦ inner ℝ (G x) (x - z)` is bounded above on `K`. -/
theorem bddAbove_stampacchiaGap_of_isCompact {K : Set E} (hK : IsCompact K) (G : E → E) (x : E) :
    BddAbove ((fun z ↦ inner ℝ (G x) (x - z)) '' K) :=
  (hK.image (continuous_const.inner (continuous_const.sub continuous_id))).bddAbove

/-- On any compact set `K` where `G` is continuous, `z ↦ inner ℝ (G z) (x - z)` is bounded above. -/
theorem bddAbove_mintyGap_of_isCompact {K : Set E} (hK : IsCompact K) {G : E → E}
    (hG : ContinuousOn G K) (x : E) : BddAbove ((fun z ↦ inner ℝ (G z) (x - z)) '' K) :=
  (hK.image_of_continuousOn (hG.inner (continuousOn_const.sub continuousOn_id))).bddAbove

/-- Every feasible test point `z ∈ K` bounds `stampacchiaGap K G x` from below under `BddAbove`. -/
theorem inner_le_stampacchiaGap {K : Set E} {G : E → E} {x : E}
    (hbdd : BddAbove ((fun z ↦ inner ℝ (G x) (x - z)) '' K)) {z : E} (hz : z ∈ K) :
    inner ℝ (G x) (x - z) ≤ stampacchiaGap K G x :=
  le_csSup hbdd ⟨z, hz, rfl⟩

/-- Upper-bound characterization of `GameTheory.stampacchiaGap` on a nonempty domain `K`. -/
theorem stampacchiaGap_le_iff {K : Set E} (hne : K.Nonempty) {G : E → E} {x : E}
    (hbdd : BddAbove ((fun z ↦ inner ℝ (G x) (x - z)) '' K)) {c : ℝ} :
    stampacchiaGap K G x ≤ c ↔ ∀ z ∈ K, inner ℝ (G x) (x - z) ≤ c := by
  rw [stampacchiaGap_def, csSup_le_iff hbdd (hne.image _), Set.forall_mem_image]

/-- Every feasible test point `z ∈ K` bounds `mintyGap K G x` from below under `BddAbove`. -/
theorem inner_le_mintyGap {K : Set E} {G : E → E} {x : E}
    (hbdd : BddAbove ((fun z ↦ inner ℝ (G z) (x - z)) '' K)) {z : E} (hz : z ∈ K) :
    inner ℝ (G z) (x - z) ≤ mintyGap K G x :=
  le_csSup hbdd ⟨z, hz, rfl⟩

/-- Upper-bound characterization of `GameTheory.mintyGap` on a nonempty domain `K`. -/
theorem mintyGap_le_iff {K : Set E} (hne : K.Nonempty) {G : E → E} {x : E}
    (hbdd : BddAbove ((fun z ↦ inner ℝ (G z) (x - z)) '' K)) {c : ℝ} :
    mintyGap K G x ≤ c ↔ ∀ z ∈ K, inner ℝ (G z) (x - z) ≤ c := by
  rw [mintyGap_def, csSup_le_iff hbdd (hne.image _), Set.forall_mem_image]

/-- For any feasible point `x ∈ K`, `stampacchiaGap K G x` is nonnegative under `BddAbove`. -/
theorem stampacchiaGap_nonneg {K : Set E} {G : E → E} {x : E} (hx : x ∈ K)
    (hbdd : BddAbove ((fun z ↦ inner ℝ (G x) (x - z)) '' K)) : 0 ≤ stampacchiaGap K G x := by
  simpa using inner_le_stampacchiaGap hbdd hx

/-- For any feasible point `x ∈ K`, `mintyGap K G x` is nonnegative under `BddAbove`. -/
theorem mintyGap_nonneg {K : Set E} {G : E → E} {x : E} (hx : x ∈ K)
    (hbdd : BddAbove ((fun z ↦ inner ℝ (G z) (x - z)) '' K)) : 0 ≤ mintyGap K G x := by
  simpa using inner_le_mintyGap hbdd hx

/-- A feasible point `x ∈ K` with bounded-above Stampacchia integrand has zero Stampacchia gap if
and only if `x` solves `VI(K, G)`. -/
theorem stampacchiaGap_eq_zero_iff_isVariationalInequalitySol {K : Set E} {G : E → E} {x : E}
    (hx : x ∈ K) (hbdd : BddAbove ((fun z ↦ inner ℝ (G x) (x - z)) '' K)) :
    stampacchiaGap K G x = 0 ↔ IsVariationalInequalitySol K G x := by
  rw [le_antisymm_iff, and_iff_left (stampacchiaGap_nonneg hx hbdd),
    stampacchiaGap_le_iff ⟨x, hx⟩ hbdd, isVariationalInequalitySol_iff, and_iff_right hx]
  exact forall₂_congr fun z _ ↦ by rw [show x - z = -(z - x) by abel, inner_neg_right, neg_nonpos]

/-- If `G` is monotone on `K`, `x ∈ K`, and the Stampacchia integrand at `x` is bounded above on
`K`, then the Minty integrand at `x` is also bounded above on `K`. -/
theorem bddAbove_mintyGap_of_stampacchiaGap {K : Set E} {G : E → E}
    (hmono : IsMonotoneOperatorOn K G) {x : E} (hx : x ∈ K)
    (hbdd : BddAbove ((fun z ↦ inner ℝ (G x) (x - z)) '' K)) :
    BddAbove ((fun z ↦ inner ℝ (G z) (x - z)) '' K) := by
  refine ⟨stampacchiaGap K G x, ?_⟩; rintro _ ⟨z, hz, rfl⟩
  have hm := isMonotoneOperatorOn_iff.mp hmono x hx z hz
  rw [inner_sub_left] at hm
  exact (sub_nonneg.mp hm).trans (inner_le_stampacchiaGap hbdd hz)

/-- Monotonicity ordering between restricted Minty and Stampacchia gaps: for a monotone operator
`G` on `K` and `x ∈ K` with bounded-above Stampacchia integrand,
`mintyGap K G x ≤ stampacchiaGap K G x`. -/
theorem mintyGap_le_stampacchiaGap {K : Set E} {G : E → E} (hmono : IsMonotoneOperatorOn K G)
    {x : E} (hx : x ∈ K) (hbdd : BddAbove ((fun z ↦ inner ℝ (G x) (x - z)) '' K)) :
    mintyGap K G x ≤ stampacchiaGap K G x := by
  rw [mintyGap_le_iff ⟨x, hx⟩ (bddAbove_mintyGap_of_stampacchiaGap hmono hx hbdd)]
  intro z hz
  have hm := isMonotoneOperatorOn_iff.mp hmono x hx z hz
  rw [inner_sub_left] at hm
  exact (sub_nonneg.mp hm).trans (inner_le_stampacchiaGap hbdd hz)

/-- Pointwise convex interpolation bound for Minty-to-Stampacchia transfer: if `K` is convex,
`x ∈ K`, `G` is `L`-Lipschitz on `K`, and `inner ℝ (G w) (x - w) ≤ δ` for all `w ∈ K`, then
`inner ℝ (G x) (x - z) ≤ δ / t + t * L * ‖x - z‖ ^ 2` for every `z ∈ K` and
`t ∈ Set.Ioc 0 1`. -/
theorem inner_le_div_add_mul_of_minty_bound {K : Set E} (hconv : Convex ℝ K) {x : E} (hx : x ∈ K)
    {G : E → E} {L : ℝ} (hLip : ∀ u ∈ K, ∀ v ∈ K, ‖G u - G v‖ ≤ L * ‖u - v‖) {δ : ℝ}
    (hδ : ∀ w ∈ K, inner ℝ (G w) (x - w) ≤ δ) {z : E} (hz : z ∈ K) {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    inner ℝ (G x) (x - z) ≤ δ / t + t * L * ‖x - z‖ ^ 2 := by
  rcases ht with ⟨ht_pos, ht_le⟩
  set w : E := (1 - t) • x + t • z
  have hw : w ∈ K := hconv hx hz (sub_nonneg.mpr ht_le) ht_pos.le (sub_add_cancel 1 t)
  have hxw : x - w = t • (x - z) := by dsimp only [w]; rw [sub_smul, one_smul, smul_sub]; abel
  have h_minty : inner ℝ (G w) (x - z) ≤ δ / t := by
    have h1 := hδ w hw; rw [hxw, real_inner_smul_right] at h1; exact (le_div_iff₀' ht_pos).mpr h1
  have h_lip : inner ℝ (G x - G w) (x - z) ≤ t * L * ‖x - z‖ ^ 2 := by
    calc inner ℝ (G x - G w) (x - z) ≤ ‖G x - G w‖ * ‖x - z‖ := real_inner_le_norm _ _
      _ ≤ (L * ‖x - w‖) * ‖x - z‖ := mul_le_mul_of_nonneg_right (hLip x hx w hw) (norm_nonneg _)
      _ = t * L * ‖x - z‖ ^ 2 := by rw [hxw, norm_smul, Real.norm_of_nonneg ht_pos.le]; ring
  rw [show G x = (G x - G w) + G w by abel, inner_add_left]; linarith

/-- Sharp pointwise piecewise Minty-to-Stampacchia bound on a convex set `K` assuming only
`‖x - z‖ ≤ D`. -/
theorem inner_le_ite_of_minty_bound_convex {K : Set E} (hconv : Convex ℝ K) {x : E} (hx : x ∈ K)
    {G : E → E} {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ u ∈ K, ∀ v ∈ K, ‖G u - G v‖ ≤ L * ‖u - v‖)
    {δ : ℝ} (hδ : ∀ w ∈ K, inner ℝ (G w) (x - w) ≤ δ) {z : E} (hz : z ∈ K)
    {D : ℝ} (hxz : ‖x - z‖ ≤ D) :
    inner ℝ (G x) (x - z) ≤
      if δ ≤ L * D ^ 2 then 2 * D * Real.sqrt (L * δ) else δ + L * D ^ 2 := by
  have hD0 : 0 ≤ D := (norm_nonneg (x - z)).trans hxz
  have hδ0 : 0 ≤ δ := by simpa using hδ x hx
  have hD_sq : ‖x - z‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg (x - z)) hxz 2
  have hbound : ∀ {t : ℝ}, t ∈ Set.Ioc (0 : ℝ) 1 →
      inner ℝ (G x) (x - z) ≤ δ / t + t * L * D ^ 2 := fun {t} ht ↦
    (inner_le_div_add_mul_of_minty_bound hconv hx hLip hδ hz ht).trans <| by
      linarith [mul_le_mul_of_nonneg_left hD_sq (mul_nonneg ht.1.le hL)]
  split_ifs with h_regime
  · rcases eq_or_lt_of_le hδ0 with rfl | hδ_pos
    · simp only [mul_zero, Real.sqrt_zero]; by_contra! hc_pos
      rcases eq_or_lt_of_le (mul_nonneg hL (sq_nonneg D)) with hLD0 | hLD_pos
      · linarith [hbound ⟨zero_lt_one, le_rfl⟩]
      · set c := inner ℝ (G x) (x - z); set t := min 1 (c / (2 * (L * D ^ 2)))
        have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hc_pos (by positivity))
        have hstep := hbound ⟨ht_pos, min_le_left _ _⟩
        rw [zero_div, zero_add] at hstep
        have hmul : t * (L * D ^ 2) ≤ c / 2 :=
          ((mul_le_mul_of_nonneg_right (min_le_right _ _) hLD_pos.le).trans_eq
            (div_mul_eq_mul_div _ _ _)).trans_eq (mul_div_mul_right c 2 hLD_pos.ne')
        linarith
    · have hLD_pos : 0 < L * D ^ 2 := lt_of_lt_of_le hδ_pos h_regime
      set t := Real.sqrt (δ / (L * D ^ 2))
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hδ_pos hLD_pos)
      have ht_le_one : t ≤ 1 :=
        (Real.sqrt_le_sqrt ((div_le_one hLD_pos).mpr h_regime)).trans_eq Real.sqrt_one
      have ht_sq : t ^ 2 * (L * D ^ 2) = δ := by
        rw [Real.sq_sqrt (div_nonneg hδ_pos.le hLD_pos.le), div_mul_cancel₀ _ hLD_pos.ne']
      have hdiv_eq : δ / t = t * (L * D ^ 2) := by rw [← ht_sq]; field_simp
      have h_sq_eq : (t * (L * D ^ 2)) ^ 2 = (D * Real.sqrt (L * δ)) ^ 2 := by
        calc (t * (L * D ^ 2)) ^ 2 = (t ^ 2 * (L * D ^ 2)) * (L * D ^ 2) := by ring
          _ = D ^ 2 * (L * δ) := by rw [ht_sq]; ring
          _ = (D * Real.sqrt (L * δ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt (mul_nonneg hL hδ_pos.le)]
      have hprod_eq : t * (L * D ^ 2) = D * Real.sqrt (L * δ) := by
        nlinarith [mul_nonneg ht_pos.le hLD_pos.le, mul_nonneg hD0 (Real.sqrt_nonneg (L * δ))]
      calc inner ℝ (G x) (x - z) ≤ δ / t + t * L * D ^ 2 := hbound ⟨ht_pos, ht_le_one⟩
        _ = 2 * D * Real.sqrt (L * δ) := by rw [hdiv_eq]; linarith
  · simpa using hbound ⟨zero_lt_one, le_rfl⟩

/-- Unified pointwise Minty-to-Stampacchia bound on a convex set `K` assuming only `‖x - z‖ ≤ D`:
`inner ℝ (G x) (x - z) ≤ 2 * D * Real.sqrt (L * δ) + δ`. -/
theorem inner_le_of_minty_bound_convex {K : Set E} (hconv : Convex ℝ K) {x : E} (hx : x ∈ K)
    {G : E → E} {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ u ∈ K, ∀ v ∈ K, ‖G u - G v‖ ≤ L * ‖u - v‖)
    {δ : ℝ} (hδ : ∀ w ∈ K, inner ℝ (G w) (x - w) ≤ δ) {z : E} (hz : z ∈ K)
    {D : ℝ} (hxz : ‖x - z‖ ≤ D) :
    inner ℝ (G x) (x - z) ≤ 2 * D * Real.sqrt (L * δ) + δ := by
  have hD0 : 0 ≤ D := (norm_nonneg (x - z)).trans hxz
  have hδ0 : 0 ≤ δ := by simpa using hδ x hx
  refine (inner_le_ite_of_minty_bound_convex hconv hx hL hLip hδ hz hxz).trans ?_
  split_ifs with h_regime
  · linarith
  · push Not at h_regime
    have hLD_nonneg : 0 ≤ L * D ^ 2 := mul_nonneg hL (sq_nonneg D)
    have h_sq_le : (L * D ^ 2) ^ 2 ≤ (D * Real.sqrt (L * δ)) ^ 2 := by
      calc (L * D ^ 2) ^ 2 ≤ δ * (L * D ^ 2) := by
            rw [sq]; exact mul_le_mul_of_nonneg_right h_regime.le hLD_nonneg
        _ = (D * Real.sqrt (L * δ)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg hL hδ0)]; ring
    nlinarith [mul_nonneg hD0 (Real.sqrt_nonneg (L * δ))]

/-- On convex `K` of diameter `≤ D` with `L`-Lipschitz `G`, `BddAbove` transfers from Minty to
Stampacchia integrands at `x ∈ K`. -/
theorem bddAbove_stampacchiaGap_of_mintyGap {K : Set E} (hconv : Convex ℝ K) {x : E} (hx : x ∈ K)
    {D : ℝ} (hD : ∀ u ∈ K, ∀ v ∈ K, ‖u - v‖ ≤ D) {G : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ u ∈ K, ∀ v ∈ K, ‖G u - G v‖ ≤ L * ‖u - v‖)
    (hbdd : BddAbove ((fun z ↦ inner ℝ (G z) (x - z)) '' K)) :
    BddAbove ((fun z ↦ inner ℝ (G x) (x - z)) '' K) := by
  refine ⟨2 * D * Real.sqrt (L * mintyGap K G x) + mintyGap K G x, ?_⟩; rintro _ ⟨z, hz, rfl⟩
  exact inner_le_of_minty_bound_convex hconv hx hL hLip
    (fun _ hw ↦ inner_le_mintyGap hbdd hw) hz (hD x hx z hz)

/-- Quantitative Stampacchia-gap bound from `mintyGap K G x ≤ δ` on bounded convex `K`. -/
theorem stampacchiaGap_le_of_mintyGap_le {K : Set E} (hconv : Convex ℝ K) {x : E} (hx : x ∈ K)
    {D : ℝ} (hD : ∀ u ∈ K, ∀ v ∈ K, ‖u - v‖ ≤ D) {G : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ u ∈ K, ∀ v ∈ K, ‖G u - G v‖ ≤ L * ‖u - v‖)
    (hbdd : BddAbove ((fun z ↦ inner ℝ (G z) (x - z)) '' K)) {δ : ℝ} (hδ : mintyGap K G x ≤ δ) :
    stampacchiaGap K G x ≤ 2 * D * Real.sqrt (L * δ) + δ := by
  rw [stampacchiaGap_le_iff ⟨x, hx⟩ (bddAbove_stampacchiaGap_of_mintyGap hconv hx hD hL hLip hbdd)]
  exact fun z hz ↦ inner_le_of_minty_bound_convex hconv hx hL hLip
    (fun _ hw ↦ (inner_le_mintyGap hbdd hw).trans hδ) hz (hD x hx z hz)

/-- Quantitative Minty-to-Stampacchia gap transfer directly in terms of `mintyGap K G x`. -/
theorem stampacchiaGap_le_add_mintyGap {K : Set E} (hconv : Convex ℝ K) {x : E} (hx : x ∈ K)
    {D : ℝ} (hD : ∀ u ∈ K, ∀ v ∈ K, ‖u - v‖ ≤ D) {G : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ u ∈ K, ∀ v ∈ K, ‖G u - G v‖ ≤ L * ‖u - v‖)
    (hbdd : BddAbove ((fun z ↦ inner ℝ (G z) (x - z)) '' K)) :
    stampacchiaGap K G x ≤ 2 * D * Real.sqrt (L * mintyGap K G x) + mintyGap K G x :=
  stampacchiaGap_le_of_mintyGap_le hconv hx hD hL hLip hbdd le_rfl

end GapFunctionalsAndTransfer

/-! ### Nemirovski's Ergodic $O(1 / N)$ Minty-Gap Rate -/

section NemirovskiErgodicRate

section NormedGroup

variable {E : Type*} [NormedAddCommGroup E]

/-- On a compact set `K`, `z ↦ ‖x₀ - z‖ ^ 2` is bounded above on `K`. -/
theorem bddAbove_norm_sub_sq_of_isCompact {K : Set E} (hK : IsCompact K) (x₀ : E) :
    BddAbove ((fun z ↦ ‖x₀ - z‖ ^ 2) '' K) :=
  (hK.image (((continuous_const.sub continuous_id).norm).pow 2)).bddAbove

end NormedGroup

section ErgodicDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)

/-- Nemirovski's ergodic midpoint average `(N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, y_k` over
`Optimization.extragradientMidSeq`. -/
noncomputable def ergodicExtragradient (G : E → E) (α : ℝ) (x₀ : E) (N : ℕ) : E :=
  (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, Optimization.extragradientMidSeq K hne hcomp hconv G α x₀ k

/-- Definitional unfolding of `GameTheory.ergodicExtragradient`. -/
theorem ergodicExtragradient_def (G : E → E) (α : ℝ) (x₀ : E) (N : ℕ) :
    ergodicExtragradient K hne hcomp hconv G α x₀ N =
      (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N,
        Optimization.extragradientMidSeq K hne hcomp hconv G α x₀ k := by rfl

@[simp, grind =]
theorem ergodicExtragradient_one (G : E → E) (α : ℝ) (x₀ : E) :
    ergodicExtragradient K hne hcomp hconv G α x₀ 1 =
      Optimization.extragradientMid K hne hcomp hconv G α x₀ := by
  simp [ergodicExtragradient_def]

/-- For every `1 ≤ N`, `ergodicExtragradient K hne hcomp hconv G α x₀ N` belongs to `K`. -/
theorem ergodicExtragradient_mem (G : E → E) (α : ℝ) (x₀ : E) {N : ℕ} (hN : 1 ≤ N) :
    ergodicExtragradient K hne hcomp hconv G α x₀ N ∈ K := by
  rw [ergodicExtragradient_def, Finset.smul_sum]
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  refine hconv.sum_mem (fun _ _ ↦ inv_nonneg.mpr hN_pos.le) ?_
    (fun k _ ↦ Optimization.extragradientMidSeq_mem K hne hcomp hconv G α x₀ k)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hN_pos.ne']

end ErgodicDefs

section ErgodicRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)

/-- **Nemirovski's pointwise ergodic Minty bound**: for a monotone `L`-Lipschitz (`0 ≤ L`) operator
`G` on `K`, `x₀ ∈ K`, `0 < α` with `α * L ≤ 1`, `1 ≤ N`, and `z ∈ K`,
`inner ℝ (G z) (ergodicExtragradient K hne hcomp hconv G α x₀ N - z) ≤ ‖x₀ - z‖ ^ 2 / (2 * α * N)`.
-/
theorem inner_ergodicExtragradient_le {G : E → E} (hmono : IsMonotoneOperatorOn K G) {L : ℝ}
    (hL : 0 ≤ L) (hLip : ∀ u ∈ K, ∀ v ∈ K, ‖G u - G v‖ ≤ L * ‖u - v‖) {x₀ : E} (hx₀ : x₀ ∈ K)
    {α : ℝ} (hα : 0 < α) (hαL : α * L ≤ 1) {N : ℕ} (hN : 1 ≤ N) {z : E} (hz : z ∈ K) :
    inner ℝ (G z) (ergodicExtragradient K hne hcomp hconv G α x₀ N - z) ≤
      ‖x₀ - z‖ ^ 2 / (2 * α * (N : ℝ)) := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have herg_sub : ergodicExtragradient K hne hcomp hconv G α x₀ N - z =
      (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N,
        (Optimization.extragradientMidSeq K hne hcomp hconv G α x₀ k - z) := by
    rw [ergodicExtragradient_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hN_pos.ne', one_smul]
  have hmono_avg : inner ℝ (G z) (ergodicExtragradient K hne hcomp hconv G α x₀ N - z) ≤
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
        ⟪Optimization.extragradientMidSeq K hne hcomp hconv G α x₀ k - z,
          G (Optimization.extragradientMidSeq K hne hcomp hconv G α x₀ k)⟫_ℝ := by
    rw [herg_sub, real_inner_smul_right, inner_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
    have hm := isMonotoneOperatorOn_iff.mp hmono
      (Optimization.extragradientMidSeq K hne hcomp hconv G α x₀ k)
      (Optimization.extragradientMidSeq_mem K hne hcomp hconv G α x₀ k) z hz
    rw [inner_sub_left] at hm
    linarith [real_inner_comm
      (Optimization.extragradientMidSeq K hne hcomp hconv G α x₀ k - z)
      (G (Optimization.extragradientMidSeq K hne hcomp hconv G α x₀ k))]
  have hvi := Optimization.ergodic_vi_extragradient_le hne hcomp hconv hα hL hαL hLip hx₀ hz N
  refine hmono_avg.trans (hvi.trans_eq ?_)
  ring

private lemma inner_ergodicExtragradient_le_mul_sSup (hK : IsCompact K) {G : E → E}
    (hmono : IsMonotoneOperatorOn K G) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ u ∈ K, ∀ v ∈ K, ‖G u - G v‖ ≤ L * ‖u - v‖) {x₀ : E} (hx₀ : x₀ ∈ K) {α : ℝ}
    (hα : 0 < α) (hαL : α * L ≤ 1) {N : ℕ} (hN : 1 ≤ N) {z : E} (hz : z ∈ K) :
    inner ℝ (G z) (ergodicExtragradient K hne hcomp hconv G α x₀ N - z) ≤
      (1 / (2 * α * (N : ℝ))) * sSup ((fun w ↦ ‖x₀ - w‖ ^ 2) '' K) := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  exact ((inner_ergodicExtragradient_le hne hcomp hconv hmono hL hLip hx₀ hα hαL hN hz).trans_eq
    (by ring)).trans (mul_le_mul_of_nonneg_left
      (le_csSup (bddAbove_norm_sub_sq_of_isCompact hK x₀) ⟨z, hz, rfl⟩) (by positivity))

/-- On compact convex `K`, the Minty integrand at `ergodicExtragradient` is bounded above. -/
theorem bddAbove_mintyGap_ergodicExtragradient (hK : IsCompact K) {G : E → E}
    (hmono : IsMonotoneOperatorOn K G) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ u ∈ K, ∀ v ∈ K, ‖G u - G v‖ ≤ L * ‖u - v‖) {x₀ : E} (hx₀ : x₀ ∈ K) {α : ℝ}
    (hα : 0 < α) (hαL : α * L ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    BddAbove ((fun z ↦
      inner ℝ (G z) (ergodicExtragradient K hne hcomp hconv G α x₀ N - z)) '' K) := by
  refine ⟨(1 / (2 * α * (N : ℝ))) * sSup ((fun w ↦ ‖x₀ - w‖ ^ 2) '' K), ?_⟩; rintro _ ⟨z, hz, rfl⟩
  exact inner_ergodicExtragradient_le_mul_sSup hne hcomp hconv hK hmono hL hLip hx₀ hα hαL hN hz

/-- **Nemirovski's ergodic $O(1 / N)$ Minty-gap theorem** on a nonempty compact convex set `K`. -/
theorem mintyGap_ergodicExtragradient_le (hK : IsCompact K) {G : E → E}
    (hmono : IsMonotoneOperatorOn K G) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ u ∈ K, ∀ v ∈ K, ‖G u - G v‖ ≤ L * ‖u - v‖) {x₀ : E} (hx₀ : x₀ ∈ K) {α : ℝ}
    (hα : 0 < α) (hαL : α * L ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    mintyGap K G (ergodicExtragradient K hne hcomp hconv G α x₀ N) ≤
      (1 / (2 * α * (N : ℝ))) * sSup ((fun z ↦ ‖x₀ - z‖ ^ 2) '' K) := by
  rw [mintyGap_le_iff hne
    (bddAbove_mintyGap_ergodicExtragradient hne hcomp hconv hK hmono hL hLip hx₀ hα hαL hN)]
  exact fun _ hz ↦
    inner_ergodicExtragradient_le_mul_sSup hne hcomp hconv hK hmono hL hLip hx₀ hα hαL hN hz

/-- Supremum Nemirovski ergodic Minty-gap bound under `α * (Real.sqrt 2 * L) ≤ 1`. -/
theorem mintyGap_ergodicExtragradient_le_of_sqrt_two (hK : IsCompact K) {G : E → E}
    (hmono : IsMonotoneOperatorOn K G) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ u ∈ K, ∀ v ∈ K, ‖G u - G v‖ ≤ L * ‖u - v‖) {x₀ : E} (hx₀ : x₀ ∈ K) {α : ℝ}
    (hα : 0 < α) (hα_sqrt : α * (Real.sqrt 2 * L) ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    mintyGap K G (ergodicExtragradient K hne hcomp hconv G α x₀ N) ≤
      (1 / (2 * α * (N : ℝ))) * sSup ((fun z ↦ ‖x₀ - z‖ ^ 2) '' K) := by
  have h1_le_sqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  exact mintyGap_ergodicExtragradient_le hne hcomp hconv hK hmono hL hLip hx₀ hα
    ((mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hL h1_le_sqrt2) hα.le).trans hα_sqrt) hN

/-- Explicit finite-horizon $O(1 / \sqrt{N})$ Stampacchia-gap bound for Nemirovski's ergodic
extragradient average on a complete convex set `K` of diameter at most `D`. -/
theorem stampacchiaGap_ergodicExtragradient_le_of_diam {D : ℝ}
    (hD : ∀ u ∈ K, ∀ v ∈ K, ‖u - v‖ ≤ D) {G : E → E} (hmono : IsMonotoneOperatorOn K G) {L : ℝ}
    (hL : 0 ≤ L) (hLip : ∀ u ∈ K, ∀ v ∈ K, ‖G u - G v‖ ≤ L * ‖u - v‖) {x₀ : E} (hx₀ : x₀ ∈ K)
    {α : ℝ} (hα : 0 < α) (hαL : α * L ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    stampacchiaGap K G (ergodicExtragradient K hne hcomp hconv G α x₀ N) ≤
      (Real.sqrt (2 * L / α) * D ^ 2 + D ^ 2 / (2 * α)) * (1 / Real.sqrt (N : ℝ)) := by
  have hD0 : 0 ≤ D := by simpa using hD x₀ hx₀ x₀ hx₀
  have hN_one : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hN_pos : 0 < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN_one
  have hsqrt_one : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN_one
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := lt_of_lt_of_le zero_lt_one hsqrt_one
  have hp : ∀ z ∈ K,
      inner ℝ (G z) (ergodicExtragradient K hne hcomp hconv G α x₀ N - z) ≤
        D ^ 2 / (2 * α * (N : ℝ)) := fun z hz ↦
    (inner_ergodicExtragradient_le hne hcomp hconv hmono hL hLip hx₀ hα hαL hN hz).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hD x₀ hx₀ z hz) 2)
        (by positivity))
  have hbdd_m : BddAbove ((fun z ↦
      inner ℝ (G z) (ergodicExtragradient K hne hcomp hconv G α x₀ N - z)) '' K) := by
    refine ⟨D ^ 2 / (2 * α * (N : ℝ)), ?_⟩; rintro _ ⟨z, hz, rfl⟩; exact hp z hz
  have hstamp := stampacchiaGap_le_of_mintyGap_le hconv
    (ergodicExtragradient_mem K hne hcomp hconv G α x₀ hN) hD hL hLip hbdd_m
    ((mintyGap_le_iff hne hbdd_m).mpr hp)
  have hsq_eq : (2 * D * Real.sqrt (L * (D ^ 2 / (2 * α * (N : ℝ))))) ^ 2 =
      (Real.sqrt (2 * L / α) * D ^ 2 * (1 / Real.sqrt (N : ℝ))) ^ 2 := by
    calc (2 * D * Real.sqrt (L * (D ^ 2 / (2 * α * (N : ℝ))))) ^ 2
        = (2 * L / α) * (D ^ 2) ^ 2 * (N : ℝ)⁻¹ := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp
      _ = (Real.sqrt (2 * L / α) * D ^ 2 * (1 / Real.sqrt (N : ℝ))) ^ 2 := by
            rw [one_div, mul_pow, mul_pow, inv_pow,
              Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hL) hα.le), Real.sq_sqrt hN_pos.le]
  have hterm1 : 2 * D * Real.sqrt (L * (D ^ 2 / (2 * α * (N : ℝ)))) =
      Real.sqrt (2 * L / α) * D ^ 2 * (1 / Real.sqrt (N : ℝ)) := by
    nlinarith [show 0 ≤ 2 * D * Real.sqrt (L * (D ^ 2 / (2 * α * (N : ℝ)))) by positivity,
      show 0 ≤ Real.sqrt (2 * L / α) * D ^ 2 * (1 / Real.sqrt (N : ℝ)) by positivity]
  have hinv_le : 1 / (N : ℝ) ≤ 1 / Real.sqrt (N : ℝ) :=
    one_div_le_one_div_of_le hsqrt_pos (by
      nlinarith [Real.mul_self_sqrt hN_pos.le, mul_le_mul_of_nonneg_right hsqrt_one hsqrt_pos.le])
  have hterm2 : D ^ 2 / (2 * α * (N : ℝ)) ≤ (D ^ 2 / (2 * α)) * (1 / Real.sqrt (N : ℝ)) := by
    rw [show D ^ 2 / (2 * α * (N : ℝ)) = (D ^ 2 / (2 * α)) * (1 / (N : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left hinv_le (div_nonneg (sq_nonneg D) (by positivity))
  linarith

/-- Asymptotic $O(1 / \sqrt{N})$ Stampacchia-gap convergence rate of Nemirovski's ergodic
extragradient sequence on any nonempty compact convex set `K`. -/
theorem isBigO_stampacchiaGap_ergodicExtragradient (hK : IsCompact K) {G : E → E}
    (hmono : IsMonotoneOperatorOn K G) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ u ∈ K, ∀ v ∈ K, ‖G u - G v‖ ≤ L * ‖u - v‖) {x₀ : E} (hx₀ : x₀ ∈ K) {α : ℝ}
    (hα : 0 < α) (hαL : α * L ≤ 1) :
    Asymptotics.IsBigO Filter.atTop
      (fun N : ℕ ↦ stampacchiaGap K G (ergodicExtragradient K hne hcomp hconv G α x₀ N))
      (fun N : ℕ ↦ 1 / Real.sqrt (N : ℝ)) := by
  have hD : ∀ u ∈ K, ∀ v ∈ K, ‖u - v‖ ≤ Metric.diam K := fun u hu v hv ↦ by
    rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hK.isBounded hu hv
  refine Asymptotics.IsBigO.of_bound
    (Real.sqrt (2 * L / α) * Metric.diam K ^ 2 + Metric.diam K ^ 2 / (2 * α))
    (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  have hnonneg := stampacchiaGap_nonneg (ergodicExtragradient_mem K hne hcomp hconv G α x₀ hN)
    (bddAbove_stampacchiaGap_of_isCompact hK G _)
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _))]
  exact stampacchiaGap_ergodicExtragradient_le_of_diam hne hcomp hconv hD hmono hL hLip hx₀ hα hαL
    hN

end ErgodicRates

end NemirovskiErgodicRate

/-! ### Planar Skew-Symmetric Benchmark Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarSkewWitnesses

private lemma inner_planarSkew_self (x : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (planarSkew x) x = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Fin.isValue, planarSkew_apply_zero, planarSkew_apply_one]; ring

private lemma inner_planarSkew_sub_eq (x z : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (planarSkew x) (x - z) = inner ℝ (-planarSkew x) z := by
  rw [inner_sub_right, inner_planarSkew_self, zero_sub, ← inner_neg_left]

private lemma planarSkew_norm_sub_le (u v : EuclideanSpace ℝ (Fin 2)) :
    ‖planarSkew u - planarSkew v‖ ≤ 1 * ‖u - v‖ := by
  simpa [dist_eq_norm] using lipschitzWith_one_planarSkew.dist_le_mul u v

/-- On `Metric.closedBall 0 1` in `EuclideanSpace ℝ (Fin 2)`, the Stampacchia gap of
`GameTheory.planarSkew` at every `x` equals `‖x‖`. -/
theorem stampacchiaGap_closedBall_planarSkew (x : EuclideanSpace ℝ (Fin 2)) :
    stampacchiaGap (Metric.closedBall 0 1) planarSkew x = ‖x‖ := by
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
    Metric.nonempty_closedBall.mpr zero_le_one
  have hbdd := bddAbove_stampacchiaGap_of_isCompact (isCompact_closedBall 0 1) planarSkew x
  refine le_antisymm ((stampacchiaGap_le_iff hne hbdd).mpr fun z hz ↦ ?_) ?_
  · have hz_norm : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    calc inner ℝ (planarSkew x) (x - z) = inner ℝ (-planarSkew x) z := inner_planarSkew_sub_eq x z
      _ ≤ ‖-planarSkew x‖ * ‖z‖ := real_inner_le_norm _ _
      _ = ‖x‖ * ‖z‖ := by rw [norm_neg, norm_planarSkew]
      _ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left hz_norm (norm_nonneg x)
      _ = ‖x‖ := mul_one ‖x‖
  · rcases eq_or_ne x 0 with rfl | hx_ne
    · simpa using inner_le_stampacchiaGap hbdd (Metric.mem_closedBall_self zero_le_one)
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
      set z : EuclideanSpace ℝ (Fin 2) := ‖x‖⁻¹ • (-planarSkew x)
      have hz_norm : ‖z‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), norm_neg, norm_planarSkew,
          inv_mul_cancel₀ hx_pos.ne']
      have hval : inner ℝ (planarSkew x) (x - z) = ‖x‖ := by
        rw [inner_planarSkew_sub_eq, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
          norm_planarSkew]; field_simp
      exact hval ▸ inner_le_stampacchiaGap hbdd
        (by simp [Metric.mem_closedBall, dist_zero_right, hz_norm])

/-- On `Metric.closedBall 0 1` in `EuclideanSpace ℝ (Fin 2)`, the restricted Minty gap of
`GameTheory.planarSkew` at every `x` equals `‖x‖`. -/
theorem mintyGap_closedBall_planarSkew (x : EuclideanSpace ℝ (Fin 2)) :
    mintyGap (Metric.closedBall 0 1) planarSkew x = ‖x‖ := by
  have himg : (fun z ↦ inner ℝ (planarSkew z) (x - z)) '' Metric.closedBall 0 1 =
      (fun z ↦ inner ℝ (planarSkew x) (x - z)) '' Metric.closedBall 0 1 := by
    refine Set.image_congr fun z _ ↦ ?_
    rw [inner_sub_right, inner_planarSkew_self, sub_zero, inner_planarSkew_sub_eq]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Fin.isValue, PiLp.neg_apply, planarSkew_apply_zero, planarSkew_apply_one]; ring
  rw [mintyGap_def, himg, ← stampacchiaGap_def, stampacchiaGap_closedBall_planarSkew]

/-- Last-iterate convergence witness on `EuclideanSpace ℝ (Fin 2)`: for `GameTheory.planarSkew` on
`Metric.closedBall 0 1`, any `x₀ ∈ Metric.closedBall 0 1`, and `0 < α < 1`, both
`Optimization.extragradientSeq` and `Optimization.extragradientMidSeq` converge to `0`. -/
theorem tendsto_extragradientSeq_closedBall_planarSkew_zero
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ Metric.closedBall 0 1) {α : ℝ} (hα : 0 < α)
    (hα1 : α < 1) :
    Filter.Tendsto
        (Optimization.extragradientSeq (Metric.closedBall 0 1)
          (Metric.nonempty_closedBall.mpr zero_le_one) Metric.isClosed_closedBall.isComplete
          (convex_closedBall 0 1) planarSkew α x₀)
        Filter.atTop (𝓝 0) ∧
      Filter.Tendsto
        (Optimization.extragradientMidSeq (Metric.closedBall 0 1)
          (Metric.nonempty_closedBall.mpr zero_le_one) Metric.isClosed_closedBall.isComplete
          (convex_closedBall 0 1) planarSkew α x₀)
        Filter.atTop (𝓝 0) := by
  obtain ⟨xLim, hxLim_sol, hx_lim, hy_lim⟩ :=
    Optimization.exists_tendsto_extragradientSeq
      (Metric.nonempty_closedBall.mpr zero_le_one) Metric.isClosed_closedBall
      (convex_closedBall 0 1) hα zero_le_one (by linarith)
      (isMonotoneOperatorOn_planarSkew _) (fun u _ v _ ↦ planarSkew_norm_sub_le u v)
      hx₀ ⟨0, (isVariationalInequalitySol_closedBall_planarSkew_iff 0).mpr rfl⟩
  have h0 : xLim = 0 := (isVariationalInequalitySol_closedBall_planarSkew_iff xLim).mp hxLim_sol
  subst h0; exact ⟨hx_lim, hy_lim⟩

/-- Non-degenerate ergodic Minty-gap decay witness on `EuclideanSpace ℝ (Fin 2)`: starting from
`EuclideanSpace.single 0 1`, `planarSkew` has initial Minty gap `1` and ergodic Minty gap bounded
by `2 / (α * N)` for all `0 < α ≤ 1` and `1 ≤ N`. -/
theorem mintyGap_ergodicExtragradient_closedBall_planarSkew_le {α : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    mintyGap (Metric.closedBall 0 1) planarSkew
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 1 ∧
      mintyGap (Metric.closedBall 0 1) planarSkew
        (ergodicExtragradient (Metric.closedBall 0 1) (Metric.nonempty_closedBall.mpr zero_le_one)
          Metric.isClosed_closedBall.isComplete (convex_closedBall 0 1) planarSkew α
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) N) ≤ 2 / (α * (N : ℝ)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_mem : e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simp [Metric.mem_closedBall, dist_zero_right, he₀_norm]
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
    Metric.nonempty_closedBall.mpr zero_le_one
  refine ⟨by rw [mintyGap_closedBall_planarSkew, he₀_norm], ?_⟩
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [mintyGap_le_iff hne (bddAbove_mintyGap_ergodicExtragradient hne
    Metric.isClosed_closedBall.isComplete (convex_closedBall 0 1) (isCompact_closedBall 0 1)
    (isMonotoneOperatorOn_planarSkew _) zero_le_one (fun u _ v _ ↦ planarSkew_norm_sub_le u v)
    he₀_mem hα (by linarith) hN)]
  intro z hz
  have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hdist_sq : ‖e₀ - z‖ ^ 2 ≤ 4 := by
    nlinarith [norm_nonneg (e₀ - z), norm_sub_le e₀ z]
  exact (inner_ergodicExtragradient_le hne Metric.isClosed_closedBall.isComplete
    (convex_closedBall 0 1) (isMonotoneOperatorOn_planarSkew _) zero_le_one
    (fun u _ v _ ↦ planarSkew_norm_sub_le u v) he₀_mem hα (by linarith) hN hz).trans
    ((div_le_div_of_nonneg_right hdist_sq (by positivity)).trans_eq (by ring))

/-- Separation witness against unextrapolated projected forward steps: for `planarSkew` on
`Metric.closedBall 0 1`, any unit vector `‖x‖ = 1` and step size `α : ℝ` satisfy
`‖hilbertProjection (Metric.closedBall 0 1) _ _ _ (x - α • planarSkew x)‖ = 1`. -/
theorem norm_projectedForward_closedBall_planarSkew_eq_one
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 1) (α : ℝ) :
    ‖hilbertProjection (Metric.closedBall 0 1) (Metric.nonempty_closedBall.mpr zero_le_one)
        Metric.isClosed_closedBall.isComplete (convex_closedBall 0 1)
        (x - α • planarSkew x)‖ = 1 := by
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
    Metric.nonempty_closedBall.mpr zero_le_one
  set w : EuclideanSpace ℝ (Fin 2) := x - α • planarSkew x
  have hw_sq : ‖w‖ ^ 2 = 1 + α ^ 2 := by
    dsimp only [w]
    rw [norm_sub_sq_real, hx, one_pow, real_inner_smul_right, real_inner_comm (planarSkew x) x,
      inner_planarSkew_self, mul_zero, mul_zero, sub_zero, norm_smul, norm_planarSkew, hx, mul_one,
      Real.norm_eq_abs, sq_abs]
  have hw_ge_one : 1 ≤ ‖w‖ := by nlinarith [norm_nonneg w, sq_nonneg α]
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le zero_lt_one hw_ge_one
  set p : EuclideanSpace ℝ (Fin 2) := ‖w‖⁻¹ • w
  have hp_norm : ‖p‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  have hp_eq : p = hilbertProjection (Metric.closedBall 0 1) hne
      Metric.isClosed_closedBall.isComplete (convex_closedBall 0 1) w := by
    rw [eq_hilbertProjection_iff hne Metric.isClosed_closedBall.isComplete (convex_closedBall 0 1)]
    refine ⟨by simp [Metric.mem_closedBall, dist_zero_right, hp_norm], fun y hy ↦ ?_⟩
    have hy_norm : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hwy : inner ℝ w y ≤ ‖w‖ := (real_inner_le_norm w y).trans
      ((mul_le_mul_of_nonneg_left hy_norm hw_pos.le).trans_eq (mul_one ‖w‖))
    have hwp_val : inner ℝ w p = ‖w‖ := by
      dsimp only [p]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
    rw [show w - p = (1 - ‖w‖⁻¹) • w by dsimp only [p]; rw [sub_smul, one_smul],
      real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (inv_le_one_of_one_le₀ hw_ge_one))
      (by rw [inner_sub_right]; linarith)
  rw [← hp_eq, hp_norm]

end PlanarSkewWitnesses

end GameTheory
