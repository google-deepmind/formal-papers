module

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution

import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# Unconditional Functions, Slack Elimination, and Generalized Slack Projections

General theory of coordinatewise sign-flip invariance (unconditional functions), absolute
monotonicity, extended box projection residuals, infimal-convolution slack elimination, and the
generalized slack projection operator on `EuclideanSpace ℝ p`:

1. **Coordinate sign flips and unconditional functions**: `BoxProjection.signFlip` and
   `BoxProjection.IsUnconditional`, norm preservation, sign-reversal invariance, and **absolute
   monotonicity** (`BoxProjection.IsUnconditional.le_of_abs_le`) for proper convex epigraph
   unconditional functionals.
2. **Extended box projection residual**: `BoxProjection.extendedBoxResidual`, zero-set
   characterization on `extendedBox l u`, coordinatewise distance dominance against feasible points
   (`BoxProjection.abs_extendedBoxResidual_le_abs_sub`), coordinatewise and global `1`-Lipschitz
   regularity, and continuity.
3. **Relaxed box indicator and slack elimination**: `BoxProjection.relaxedBoxIndicator` defined as
   the infimal convolution of `Phi` with `VariationalAnalysis.charIndicator (extendedBox l u)`,
   exact slack elimination `relaxedBoxIndicator l u Phi z = Phi (-extendedBoxResidual l u z) =
   Phi (extendedBoxResidual l u z)` with explicit attainment, properness, lower semicontinuity, and
   epigraphical convexity.
4. **Generalized slack projection**: `BoxProjection.generalizedSlackProj`, zero-residual box
   containment of the proximal step (`BoxProjection.proximalMap_mem_zeroResidualBox`), exact box
   projection and residual invariance, and exact identification with
   `TauCeti.proximalMap (relaxedBoxIndicator l u Phi) (Real.toNNReal rho⁻¹)`.
5. **Non-vacuity and counterexamples**: nontrivial sign-flip separation on
   `[Nontrivial (EuclideanSpace ℝ p)]` and a counterexample showing `IsExtendedBox` is necessary
   for exact slack elimination.

## Main declarations

- `BoxProjection.signFlip`, `BoxProjection.IsUnconditional`,
  `BoxProjection.isUnconditional_iff_forall_sq_eq_one`, `BoxProjection.IsUnconditional.apply_neg`,
  `BoxProjection.IsUnconditional.comp_norm`, `BoxProjection.IsUnconditional.le_of_abs_le`.
- `BoxProjection.extendedBoxResidual`, `BoxProjection.extendedBoxResidual_eq_zero_of_mem`,
  `BoxProjection.extendedBoxResidual_eq_zero_iff`,
  `BoxProjection.abs_extendedBoxResidual_le_abs_sub`,
  `BoxProjection.abs_extendedBoxResidual_sub_le`,
  `BoxProjection.lipschitzWith_one_extendedBoxResidual`,
  `BoxProjection.continuous_extendedBoxResidual`.
- `BoxProjection.relaxedBoxIndicator`, `BoxProjection.relaxedBoxIndicator_eq_iInf_mem`,
  `BoxProjection.relaxedBoxIndicator_eq_apply_residual`,
  `BoxProjection.relaxedBoxIndicator_eq_apply_neg_residual`,
  `BoxProjection.relaxedBoxIndicator_attained_neg_residual`,
  `BoxProjection.relaxedBoxIndicator_eq_zero_of_mem`,
  `BoxProjection.isProper_relaxedBoxIndicator`,
  `BoxProjection.lowerSemicontinuous_relaxedBoxIndicator`,
  `BoxProjection.convex_epigraph_relaxedBoxIndicator`.
- `BoxProjection.generalizedSlackProj`, `BoxProjection.proximalMap_mem_zeroResidualBox`,
  `BoxProjection.extendedEuclideanBoxProj_generalizedSlackProj`,
  `BoxProjection.extendedBoxResidual_generalizedSlackProj`,
  `BoxProjection.proximalMap_relaxedBoxIndicator_eq_generalizedSlackProj`,
  `BoxProjection.isMinOn_relaxedBoxIndicator_add_half_mul_norm_sq_iff`.
- `BoxProjection.exists_isUnconditional_and_not`,
  `BoxProjection.exists_not_isExtendedBox_relaxedBoxIndicator_ne`.
-/

public section

open Filter Set
open scoped Topology NNReal ENNReal

namespace BoxProjection

/-! ### Coordinate Sign Flips and Unconditional Functions -/

section SignFlips

variable {p : Type*}

/-- Coordinatewise scaling of `xi : EuclideanSpace ℝ p` by `d : p → ℝ`, representing diagonal
sign reflections when `d i ∈ {-1, 1}`. -/
@[expose] def signFlip (d : p → ℝ) (xi : EuclideanSpace ℝ p) : EuclideanSpace ℝ p :=
  WithLp.toLp 2 fun i ↦ d i * xi i

theorem signFlip_def (d : p → ℝ) (xi : EuclideanSpace ℝ p) :
    signFlip d xi = WithLp.toLp 2 fun i ↦ d i * xi i := rfl

@[simp, grind =]
theorem signFlip_apply (d : p → ℝ) (xi : EuclideanSpace ℝ p) (i : p) :
    signFlip d xi i = d i * xi i := rfl

@[simp]
theorem signFlip_zero (d : p → ℝ) : signFlip d 0 = 0 := by
  ext i; simp

/-- Involutive reflection property: applying `signFlip d` twice when `d i ∈ {1, -1}` recovers
`xi`. -/
theorem signFlip_idem {d : p → ℝ} (hd : ∀ i, d i = 1 ∨ d i = -1) (xi : EuclideanSpace ℝ p) :
    signFlip d (signFlip d xi) = xi := by
  ext i
  rcases hd i with h | h <;> simp [h]

/-- Coordinatewise sign reflections (`d i ∈ {1, -1}`) preserve the absolute value of every
coordinate. -/
theorem abs_signFlip_apply {d : p → ℝ} (hd : ∀ i, d i = 1 ∨ d i = -1)
    (xi : EuclideanSpace ℝ p) (i : p) : |(signFlip d xi) i| = |xi i| := by
  rw [signFlip_apply, abs_mul]
  rcases hd i with h | h <;> simp [h]

/-- Coordinatewise sign reflections (`d i ∈ {1, -1}`) preserve the Euclidean norm. -/
theorem norm_signFlip [Fintype p] {d : p → ℝ} (hd : ∀ i, d i = 1 ∨ d i = -1)
    (xi : EuclideanSpace ℝ p) : ‖signFlip d xi‖ = ‖xi‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hd i with h | h <;> simp [h]

/-- An extended-real functional `Phi : EuclideanSpace ℝ p → EReal` is *unconditional* if it is
invariant under every coordinatewise sign reflection `signFlip d` with `d i ∈ {1, -1}`. -/
@[expose] def IsUnconditional (Phi : EuclideanSpace ℝ p → EReal) : Prop :=
  ∀ d : p → ℝ, (∀ i, d i = 1 ∨ d i = -1) → ∀ xi, Phi (signFlip d xi) = Phi xi

theorem isUnconditional_def (Phi : EuclideanSpace ℝ p → EReal) :
    IsUnconditional Phi =
      ∀ d : p → ℝ, (∀ i, d i = 1 ∨ d i = -1) → ∀ xi, Phi (signFlip d xi) = Phi xi := rfl

theorem isUnconditional_iff {Phi : EuclideanSpace ℝ p → EReal} :
    IsUnconditional Phi ↔
      ∀ d : p → ℝ, (∀ i, d i = 1 ∨ d i = -1) → ∀ xi, Phi (signFlip d xi) = Phi xi := Iff.rfl

/-- Equivalent characterization of `IsUnconditional` in terms of `d i ^ 2 = 1`. -/
theorem isUnconditional_iff_forall_sq_eq_one {Phi : EuclideanSpace ℝ p → EReal} :
    IsUnconditional Phi ↔
      ∀ d : p → ℝ, (∀ i, d i ^ 2 = 1) → ∀ xi, Phi (signFlip d xi) = Phi xi := by
  simp only [isUnconditional_iff, sq_eq_one_iff]

/-- Every unconditional functional is even: `Phi (-xi) = Phi xi`. -/
theorem IsUnconditional.apply_neg {Phi : EuclideanSpace ℝ p → EReal} (h : IsUnconditional Phi)
    (xi : EuclideanSpace ℝ p) : Phi (-xi) = Phi xi := by
  have hneg : -xi = signFlip (fun _ ↦ -1) xi := by ext i; simp
  rw [hneg]
  exact h (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) xi

/-- Any radial composition `xi ↦ f ‖xi‖` is unconditional on `EuclideanSpace ℝ p`. -/
theorem IsUnconditional.comp_norm [Fintype p] (f : ℝ → EReal) :
    IsUnconditional (fun xi : EuclideanSpace ℝ p ↦ f ‖xi‖) :=
  fun _ hd xi ↦ congrArg f (norm_signFlip hd xi)

private lemma IsUnconditional.le_of_single_coord_abs_le {Phi : EuclideanSpace ℝ p → EReal}
    (hunc : IsUnconditional Phi)
    (hconv : Convex ℝ {w : EuclideanSpace ℝ p × ℝ | Phi w.1 ≤ (w.2 : EReal)})
    (hbot : ∀ xi, Phi xi ≠ ⊥) (i : p) {x y : EuclideanSpace ℝ p}
    (heq : ∀ j ≠ i, x j = y j) (habs : |x i| ≤ |y i|) : Phi x ≤ Phi y := by
  classical
  rcases eq_or_ne (Phi y) ⊤ with htop | htop
  · rw [htop]; exact le_top
  by_cases hyi : y i = 0
  · have hxi : x i = 0 := abs_nonpos_iff.mp (habs.trans_eq (by simp [hyi]))
    have hxy : x = y := by
      ext j; by_cases hj : j = i <;> [exact hj ▸ hxi.trans hyi.symm; exact heq j hj]
    rw [hxy]
  · let d : p → ℝ := fun j ↦ if j = i then -1 else 1
    have hd : ∀ j, d j = 1 ∨ d j = -1 := fun j ↦ by by_cases hj : j = i <;> simp [d, hj]
    have hflip : Phi (signFlip d y) = Phi y := hunc d hd y
    have hdiv : |x i / y i| ≤ 1 := by
      rw [abs_div]; exact (div_le_one (abs_pos.mpr hyi)).mpr habs
    have hbounds := abs_le.mp hdiv
    let t : ℝ := (1 + x i / y i) / 2
    have ht0 : 0 ≤ t := by dsimp [t]; linarith
    have ht1 : 0 ≤ 1 - t := by dsimp [t]; linarith
    have hcomb : x = t • y + (1 - t) • signFlip d y := by
      ext j
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, signFlip_apply]
      by_cases hj : j = i
      · subst hj; simp only [d, ↓reduceIte, t]; field_simp; ring
      · simp only [d, hj, ↓reduceIte]; rw [heq j hj]; ring
    have hepi := TauCeti.le_coe_of_convex_epigraph hconv htop (hflip ▸ htop) ht0 ht1 (by ring)
    rw [← hcomb, hflip] at hepi
    refine hepi.trans_eq ?_
    have hsum : t * (Phi y).toReal + (1 - t) * (Phi y).toReal = (Phi y).toReal := by ring
    rw [hsum, EReal.coe_toReal htop (hbot y)]

/-- **Absolute monotonicity** of convex unconditional functionals: if `Phi` is unconditional with
convex real epigraph and never takes `⊥`, then `|a i| ≤ |b i|` for all `i` implies `Phi a ≤ Phi b`.
-/
theorem IsUnconditional.le_of_abs_le [Finite p] {Phi : EuclideanSpace ℝ p → EReal}
    (hunc : IsUnconditional Phi)
    (hconv : Convex ℝ {w : EuclideanSpace ℝ p × ℝ | Phi w.1 ≤ (w.2 : EReal)})
    (hbot : ∀ xi, Phi xi ≠ ⊥) {a b : EuclideanSpace ℝ p} (hab : ∀ i, |a i| ≤ |b i|) :
    Phi a ≤ Phi b := by
  classical
  have := Fintype.ofFinite p
  have hind : ∀ s : Finset p, ∀ x : EuclideanSpace ℝ p,
      (∀ i ∈ s, |x i| ≤ |b i|) → (∀ i ∉ s, x i = b i) → Phi x ≤ Phi b := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x _ hrest
      have hxb : x = b := by ext i; exact hrest i (Finset.notMem_empty i)
      rw [hxb]
    | @insert i s hi ih =>
      intro x hx_in hx_out
      let y : EuclideanSpace ℝ p := WithLp.toLp 2 fun j ↦ if j = i then b i else x j
      have hy_in : ∀ j ∈ s, |y j| ≤ |b j| := fun j hj ↦ by
        have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
        change |if j = i then b i else x j| ≤ |b j|
        simp only [hji, ↓reduceIte]
        exact hx_in j (Finset.mem_insert_of_mem hj)
      have hy_out : ∀ j ∉ s, y j = b j := fun j hj ↦ by
        change (if j = i then b i else x j) = b j
        by_cases hji : j = i
        · simp [hji]
        · simp only [hji, ↓reduceIte]
          exact hx_out j (fun hmem ↦ (Finset.mem_insert.mp hmem).elim hji hj)
      have hxy : Phi x ≤ Phi y := hunc.le_of_single_coord_abs_le hconv hbot i
        (fun j hj ↦ by change x j = if j = i then b i else x j; simp [hj])
        (by
          change |x i| ≤ |if i = i then b i else x i|
          simp only [↓reduceIte]
          exact hx_in i (Finset.mem_insert_self i s))
      exact hxy.trans (ih y hy_in hy_out)
  exact hind Finset.univ a (fun i _ ↦ hab i) (fun i hi ↦ (hi (Finset.mem_univ i)).elim)

/-- A convex unconditional functional avoiding `⊥` attains its global minimum at `0`. -/
theorem IsUnconditional.apply_zero_le [Finite p] {Phi : EuclideanSpace ℝ p → EReal}
    (hunc : IsUnconditional Phi)
    (hconv : Convex ℝ {w : EuclideanSpace ℝ p × ℝ | Phi w.1 ≤ (w.2 : EReal)})
    (hbot : ∀ xi, Phi xi ≠ ⊥) (xi : EuclideanSpace ℝ p) : Phi 0 ≤ Phi xi :=
  hunc.le_of_abs_le hconv hbot fun i ↦ by simp

/-- A proper convex unconditional functional is finite (not `⊤`) at `0`. -/
theorem IsUnconditional.apply_zero_ne_top [Finite p] {Phi : EuclideanSpace ℝ p → EReal}
    (hunc : IsUnconditional Phi)
    (hconv : Convex ℝ {w : EuclideanSpace ℝ p × ℝ | Phi w.1 ≤ (w.2 : EReal)})
    (hPhi : TauCeti.IsProper Phi) : Phi 0 ≠ ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hPhi.exists_ne_top
  exact ne_top_of_le_ne_top hx₀ (hunc.apply_zero_le hconv hPhi.ne_bot x₀)

end SignFlips

/-! ### Extended Box Projection Residual -/

section ExtendedBoxResidual

variable {p : Type*}

/-- Extended box projection residual `v - extendedEuclideanBoxProj l u v` on
`EuclideanSpace ℝ p`. -/
@[expose] def extendedBoxResidual (l u : p → EReal) (v : EuclideanSpace ℝ p) :
    EuclideanSpace ℝ p :=
  v - extendedEuclideanBoxProj l u v

theorem extendedBoxResidual_def (l u : p → EReal) (v : EuclideanSpace ℝ p) :
    extendedBoxResidual l u v = v - extendedEuclideanBoxProj l u v := rfl

@[simp, grind =]
theorem extendedBoxResidual_apply (l u : p → EReal) (v : EuclideanSpace ℝ p) (i : p) :
    extendedBoxResidual l u v i = v i - extendedScalarBoxProj (l i) (u i) (v i) := rfl

/-- The extended box residual vanishes on `extendedBox l u`. -/
theorem extendedBoxResidual_eq_zero_of_mem {l u : p → EReal} {v : EuclideanSpace ℝ p}
    (hv : v ∈ extendedBox l u) : extendedBoxResidual l u v = 0 := by
  rw [extendedBoxResidual_def, extendedEuclideanBoxProj_eq_self hv, sub_self]

/-- On any non-degenerate extended box, `extendedBoxResidual l u v = 0` iff
`v ∈ extendedBox l u`. -/
theorem extendedBoxResidual_eq_zero_iff {l u : p → EReal} (hbox : IsExtendedBox l u)
    {v : EuclideanSpace ℝ p} : extendedBoxResidual l u v = 0 ↔ v ∈ extendedBox l u := by
  refine ⟨fun hzero ↦ ?_, extendedBoxResidual_eq_zero_of_mem⟩
  rw [extendedBoxResidual_def, sub_eq_zero] at hzero
  rw [hzero]
  exact extendedEuclideanBoxProj_mem hbox v

private lemma abs_sub_extendedScalarBoxProj_le_abs_sub {a b : EReal} {t v : ℝ}
    (ht : t ∈ extendedScalarInterval a b) :
    |v - extendedScalarBoxProj a b v| ≤ |t - v| := by
  cases a with
  | top => exact (EReal.coe_ne_top t (top_le_iff.mp ht.1)).elim
  | bot =>
    cases b with
    | bot => exact (EReal.coe_ne_bot t (le_bot_iff.mp ht.2)).elim
    | top => simp
    | coe s =>
      have hts : t ≤ s := EReal.coe_le_coe_iff.mp ht.2
      rw [extendedScalarBoxProj_bot_coe]
      rcases le_total v s with hvs | hvs
      · rw [min_eq_left hvs, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_right hvs, abs_of_nonneg (sub_nonneg.mpr hvs),
          abs_of_nonpos (sub_nonpos.mpr (hts.trans hvs))]
        linarith
  | coe r =>
    cases b with
    | bot => exact (EReal.coe_ne_bot t (le_bot_iff.mp ht.2)).elim
    | top =>
      have hrt : r ≤ t := EReal.coe_le_coe_iff.mp ht.1
      rw [extendedScalarBoxProj_coe_top]
      rcases le_total r v with hrv | hrv
      · rw [max_eq_left hrv, sub_self, abs_zero]; exact abs_nonneg _
      · rw [max_eq_right hrv, abs_of_nonpos (sub_nonpos.mpr hrv),
          abs_of_nonneg (sub_nonneg.mpr (hrv.trans hrt))]
        linarith
    | coe s =>
      have hrt : r ≤ t := EReal.coe_le_coe_iff.mp ht.1
      have hts : t ≤ s := EReal.coe_le_coe_iff.mp ht.2
      rw [extendedScalarBoxProj_coe_coe]
      rcases le_total v r with hvr | hvr
      · rw [min_eq_left (hvr.trans (hrt.trans hts)), max_eq_right hvr,
          abs_of_nonpos (sub_nonpos.mpr hvr), abs_of_nonneg (sub_nonneg.mpr (hvr.trans hrt))]
        linarith
      · rcases le_total v s with hvs | hvs
        · rw [min_eq_left hvs, max_eq_left hvr, sub_self, abs_zero]; exact abs_nonneg _
        · rw [min_eq_right hvs, max_eq_left (hrt.trans hts),
            abs_of_nonneg (sub_nonneg.mpr hvs), abs_of_nonpos (sub_nonpos.mpr (hts.trans hvs))]
          linarith

/-- Coordinatewise dominance of the box residual: for every feasible `y ∈ extendedBox l u` and
coordinate `i`, `|(extendedBoxResidual l u v) i| ≤ |y i - v i|`. -/
theorem abs_extendedBoxResidual_le_abs_sub {l u : p → EReal} {v y : EuclideanSpace ℝ p}
    (hy : y ∈ extendedBox l u) (i : p) :
    |(extendedBoxResidual l u v) i| ≤ |y i - v i| :=
  abs_sub_extendedScalarBoxProj_le_abs_sub (hy i)

private lemma monotone_extendedScalarBoxProj (a b : EReal) :
    Monotone (extendedScalarBoxProj a b) := by
  intro t₁ t₂ h
  cases a with
  | top => simp
  | bot =>
    cases b with
    | bot => simp
    | top => simpa using h
    | coe s => simpa using min_le_min_right s h
  | coe r =>
    cases b with
    | bot => simp
    | top => simpa using max_le_max_right r h
    | coe s => simpa using max_le_max_right r (min_le_min_right s h)

private lemma abs_sub_extendedScalarBoxProj_sub_le (a b : EReal) (t₁ t₂ : ℝ) :
    |(t₁ - extendedScalarBoxProj a b t₁) - (t₂ - extendedScalarBoxProj a b t₂)| ≤ |t₁ - t₂| := by
  wlog h : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [abs_sub_comm, abs_sub_comm t₁ t₂]
    exact this t₂ t₁ (le_of_not_ge h)
  have hmono : extendedScalarBoxProj a b t₁ ≤ extendedScalarBoxProj a b t₂ :=
    monotone_extendedScalarBoxProj a b h
  have hlip := abs_extendedScalarBoxProj_sub_le a b t₁ t₂
  rw [abs_of_nonpos (sub_nonpos.mpr hmono), abs_of_nonpos (sub_nonpos.mpr h)] at hlip
  have hdiff_nonneg : 0 ≤ (t₂ - extendedScalarBoxProj a b t₂) -
      (t₁ - extendedScalarBoxProj a b t₁) := by linarith
  rw [abs_sub_comm, abs_of_nonneg hdiff_nonneg, abs_of_nonpos (sub_nonpos.mpr h)]
  linarith

/-- Coordinatewise `1`-Lipschitz property of `extendedBoxResidual l u`. -/
theorem abs_extendedBoxResidual_sub_le (l u : p → EReal) (v₁ v₂ : EuclideanSpace ℝ p) (i : p) :
    |(extendedBoxResidual l u v₁) i - (extendedBoxResidual l u v₂) i| ≤ |v₁ i - v₂ i| :=
  abs_sub_extendedScalarBoxProj_sub_le (l i) (u i) (v₁ i) (v₂ i)

/-- Global `1`-Lipschitz continuity of `extendedBoxResidual l u` in `EuclideanSpace ℝ p`. -/
theorem lipschitzWith_one_extendedBoxResidual [Fintype p] (l u : p → EReal) :
    LipschitzWith 1 (extendedBoxResidual l u) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro v₁ v₂
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
    (abs_extendedBoxResidual_sub_le l u v₁ v₂ i) 2

/-- Norm non-expansiveness of `extendedBoxResidual l u`. -/
theorem norm_extendedBoxResidual_sub_le [Fintype p] (l u : p → EReal)
    (v₁ v₂ : EuclideanSpace ℝ p) :
    ‖extendedBoxResidual l u v₁ - extendedBoxResidual l u v₂‖ ≤ ‖v₁ - v₂‖ := by
  simpa [dist_eq_norm] using (lipschitzWith_one_extendedBoxResidual l u).dist_le_mul v₁ v₂

/-- Global continuity of `extendedBoxResidual l u` in `EuclideanSpace ℝ p`. -/
theorem continuous_extendedBoxResidual [Finite p] (l u : p → EReal) :
    Continuous (extendedBoxResidual l u) := by
  have := Fintype.ofFinite p
  exact (lipschitzWith_one_extendedBoxResidual l u).continuous

end ExtendedBoxResidual

/-! ### Relaxed Box Indicator and Slack Elimination -/

section RelaxedBoxIndicator

variable {p : Type*}

/-- Relaxed box indicator `(Phi □ δ_{extendedBox l u})`, obtained by infimal convolution of `Phi`
with the characteristic indicator of `extendedBox l u`. -/
@[expose] noncomputable def relaxedBoxIndicator (l u : p → EReal)
    (Phi : EuclideanSpace ℝ p → EReal) : EuclideanSpace ℝ p → EReal :=
  VariationalAnalysis.infConv Phi (VariationalAnalysis.charIndicator (extendedBox l u))

theorem relaxedBoxIndicator_def (l u : p → EReal) (Phi : EuclideanSpace ℝ p → EReal) :
    relaxedBoxIndicator l u Phi =
      VariationalAnalysis.infConv Phi (VariationalAnalysis.charIndicator (extendedBox l u)) := rfl

theorem relaxedBoxIndicator_apply (l u : p → EReal) (Phi : EuclideanSpace ℝ p → EReal)
    (z : EuclideanSpace ℝ p) :
    relaxedBoxIndicator l u Phi z =
      ⨅ xi : EuclideanSpace ℝ p,
        Phi xi + VariationalAnalysis.charIndicator (extendedBox l u) (z - xi) := by
  rw [relaxedBoxIndicator_def, VariationalAnalysis.infConv_apply]

/-- Restricted-infimum formulation of `relaxedBoxIndicator` over `y ∈ extendedBox l u`. -/
theorem relaxedBoxIndicator_eq_iInf_mem {l u : p → EReal}
    {Phi : EuclideanSpace ℝ p → EReal} (hbot : ∀ xi, Phi xi ≠ ⊥)
    (z : EuclideanSpace ℝ p) :
    relaxedBoxIndicator l u Phi z = ⨅ y ∈ extendedBox l u, Phi (z - y) := by
  rw [relaxedBoxIndicator_apply, ← (Equiv.subLeft z).iInf_comp]
  refine iInf_congr fun y ↦ ?_
  change Phi (z - y) + VariationalAnalysis.charIndicator (extendedBox l u) (z - (z - y)) =
    ⨅ (_ : y ∈ extendedBox l u), Phi (z - y)
  rw [sub_sub_cancel]
  by_cases hy : y ∈ extendedBox l u
  · simp [hy]
  · rw [VariationalAnalysis.charIndicator_of_notMem hy, EReal.add_top_of_ne_bot (hbot _)]
    simp [hy]

/-- **Exact slack elimination** (positive residual form): for any non-degenerate extended box
`(l, u)` and any unconditional convex functional `Phi` avoiding `⊥`,
`relaxedBoxIndicator l u Phi z = Phi (extendedBoxResidual l u z)`. -/
theorem relaxedBoxIndicator_eq_apply_residual [Finite p] {l u : p → EReal}
    (hbox : IsExtendedBox l u) {Phi : EuclideanSpace ℝ p → EReal} (hunc : IsUnconditional Phi)
    (hconv : Convex ℝ {w : EuclideanSpace ℝ p × ℝ | Phi w.1 ≤ (w.2 : EReal)})
    (hbot : ∀ xi, Phi xi ≠ ⊥) (z : EuclideanSpace ℝ p) :
    relaxedBoxIndicator l u Phi z = Phi (extendedBoxResidual l u z) := by
  have := Fintype.ofFinite p
  refine le_antisymm ?_ ?_
  · have hmem : z - extendedBoxResidual l u z ∈ extendedBox l u := by
      rw [extendedBoxResidual_def, sub_sub_cancel]
      exact extendedEuclideanBoxProj_mem hbox z
    rw [relaxedBoxIndicator_def]
    simpa [VariationalAnalysis.charIndicator_of_mem hmem] using
      VariationalAnalysis.infConv_le_add Phi
        (VariationalAnalysis.charIndicator (extendedBox l u)) z (extendedBoxResidual l u z)
  · rw [relaxedBoxIndicator_def, VariationalAnalysis.le_infConv_iff]
    intro xi
    by_cases hy : z - xi ∈ extendedBox l u
    · rw [VariationalAnalysis.charIndicator_of_mem hy, add_zero]
      refine hunc.le_of_abs_le hconv hbot fun i ↦ ?_
      have hdom := abs_extendedBoxResidual_le_abs_sub (v := z) hy i
      have hsub : (z - xi) i - z i = -xi i := by simp
      rwa [hsub, abs_neg] at hdom
    · rw [VariationalAnalysis.charIndicator_of_notMem hy, EReal.add_top_of_ne_bot (hbot xi)]
      exact le_top

/-- **Exact slack elimination** (negative residual form):
`relaxedBoxIndicator l u Phi z = Phi (-extendedBoxResidual l u z)`. -/
theorem relaxedBoxIndicator_eq_apply_neg_residual [Finite p] {l u : p → EReal}
    (hbox : IsExtendedBox l u) {Phi : EuclideanSpace ℝ p → EReal} (hunc : IsUnconditional Phi)
    (hconv : Convex ℝ {w : EuclideanSpace ℝ p × ℝ | Phi w.1 ≤ (w.2 : EReal)})
    (hbot : ∀ xi, Phi xi ≠ ⊥) (z : EuclideanSpace ℝ p) :
    relaxedBoxIndicator l u Phi z = Phi (-extendedBoxResidual l u z) := by
  rw [relaxedBoxIndicator_eq_apply_residual hbox hunc hconv hbot z, hunc.apply_neg]

/-- Attainment of the `z + xi` slack objective at `xi★(z) = -extendedBoxResidual l u z`. -/
theorem relaxedBoxIndicator_attained_neg_residual [Finite p] {l u : p → EReal}
    (hbox : IsExtendedBox l u) {Phi : EuclideanSpace ℝ p → EReal} (hunc : IsUnconditional Phi)
    (hconv : Convex ℝ {w : EuclideanSpace ℝ p × ℝ | Phi w.1 ≤ (w.2 : EReal)})
    (hbot : ∀ xi, Phi xi ≠ ⊥) (z : EuclideanSpace ℝ p) :
    Phi (-extendedBoxResidual l u z) +
        VariationalAnalysis.charIndicator (extendedBox l u) (z + -extendedBoxResidual l u z) =
      relaxedBoxIndicator l u Phi z := by
  have hmem : z + -extendedBoxResidual l u z ∈ extendedBox l u := by
    rw [extendedBoxResidual_def, neg_sub, add_sub_cancel]
    exact extendedEuclideanBoxProj_mem hbox z
  rw [VariationalAnalysis.charIndicator_of_mem hmem, add_zero,
    relaxedBoxIndicator_eq_apply_neg_residual hbox hunc hconv hbot z]

/-- Attainment of the infimal convolution objective at `extendedBoxResidual l u z`. -/
theorem relaxedBoxIndicator_attained_residual [Finite p] {l u : p → EReal}
    (hbox : IsExtendedBox l u) {Phi : EuclideanSpace ℝ p → EReal} (hunc : IsUnconditional Phi)
    (hconv : Convex ℝ {w : EuclideanSpace ℝ p × ℝ | Phi w.1 ≤ (w.2 : EReal)})
    (hbot : ∀ xi, Phi xi ≠ ⊥) (z : EuclideanSpace ℝ p) :
    Phi (extendedBoxResidual l u z) +
        VariationalAnalysis.charIndicator (extendedBox l u) (z - extendedBoxResidual l u z) =
      relaxedBoxIndicator l u Phi z := by
  have hmem : z - extendedBoxResidual l u z ∈ extendedBox l u := by
    rw [extendedBoxResidual_def, sub_sub_cancel]
    exact extendedEuclideanBoxProj_mem hbox z
  rw [VariationalAnalysis.charIndicator_of_mem hmem, add_zero,
    relaxedBoxIndicator_eq_apply_residual hbox hunc hconv hbot z]

/-- Exact infimal-convolution attainment at `extendedBoxResidual l u z` whenever
`relaxedBoxIndicator l u Phi z ≠ ⊤`. -/
theorem isInfConvExactAt_relaxedBoxIndicator_residual [Finite p] {l u : p → EReal}
    (hbox : IsExtendedBox l u) {Phi : EuclideanSpace ℝ p → EReal} (hunc : IsUnconditional Phi)
    (hconv : Convex ℝ {w : EuclideanSpace ℝ p × ℝ | Phi w.1 ≤ (w.2 : EReal)})
    (hbot : ∀ xi, Phi xi ≠ ⊥) {z : EuclideanSpace ℝ p}
    (hz_top : relaxedBoxIndicator l u Phi z ≠ ⊤) :
    VariationalAnalysis.IsInfConvExactAt Phi
      (VariationalAnalysis.charIndicator (extendedBox l u)) z (extendedBoxResidual l u z) := by
  have hmem : z - extendedBoxResidual l u z ∈ extendedBox l u := by
    rw [extendedBoxResidual_def, sub_sub_cancel]
    exact extendedEuclideanBoxProj_mem hbox z
  have heq := relaxedBoxIndicator_eq_apply_residual hbox hunc hconv hbot z
  rw [VariationalAnalysis.isInfConvExactAt_iff]
  refine ⟨hbot _, ?_, VariationalAnalysis.charIndicator_ne_bot _ _, ?_, ?_⟩
  · rwa [← heq]
  · simp [hmem]
  · rw [relaxedBoxIndicator_def] at heq
    simp [heq, hmem]

/-- When `Phi 0 = 0`, `relaxedBoxIndicator l u Phi` vanishes identically on `extendedBox l u`. -/
theorem relaxedBoxIndicator_eq_zero_of_mem [Finite p] {l u : p → EReal}
    {Phi : EuclideanSpace ℝ p → EReal} (hunc : IsUnconditional Phi)
    (hconv : Convex ℝ {w : EuclideanSpace ℝ p × ℝ | Phi w.1 ≤ (w.2 : EReal)})
    (hbot : ∀ xi, Phi xi ≠ ⊥) (hzero : Phi 0 = 0) {z : EuclideanSpace ℝ p}
    (hz : z ∈ extendedBox l u) : relaxedBoxIndicator l u Phi z = 0 := by
  have hbox : IsExtendedBox l u := nonempty_extendedBox_iff.mp ⟨z, hz⟩
  rw [relaxedBoxIndicator_eq_apply_residual hbox hunc hconv hbot z,
    extendedBoxResidual_eq_zero_of_mem hz, hzero]

/-- Properness of `relaxedBoxIndicator l u Phi` for a proper convex unconditional `Phi` on a
non-degenerate extended box. -/
theorem isProper_relaxedBoxIndicator [Finite p] {l u : p → EReal} (hbox : IsExtendedBox l u)
    {Phi : EuclideanSpace ℝ p → EReal} (hunc : IsUnconditional Phi)
    (hconv : Convex ℝ {w : EuclideanSpace ℝ p × ℝ | Phi w.1 ≤ (w.2 : EReal)})
    (hPhi : TauCeti.IsProper Phi) : TauCeti.IsProper (relaxedBoxIndicator l u Phi) := by
  rw [TauCeti.isProper_iff]
  refine ⟨fun z ↦ ?_, ?_⟩
  · rw [relaxedBoxIndicator_eq_apply_residual hbox hunc hconv hPhi.ne_bot z]
    exact hPhi.ne_bot _
  · obtain ⟨z₀, hz₀⟩ := nonempty_extendedBox_iff.mpr hbox
    refine ⟨z₀, ?_⟩
    rw [relaxedBoxIndicator_eq_apply_residual hbox hunc hconv hPhi.ne_bot z₀,
      extendedBoxResidual_eq_zero_of_mem hz₀]
    exact hunc.apply_zero_ne_top hconv hPhi

/-- Lower semicontinuity of `relaxedBoxIndicator l u Phi` obtained from `Phi ∘ extendedBoxResidual`.
-/
theorem lowerSemicontinuous_relaxedBoxIndicator [Finite p] {l u : p → EReal}
    (hbox : IsExtendedBox l u) {Phi : EuclideanSpace ℝ p → EReal} (hunc : IsUnconditional Phi)
    (hconv : Convex ℝ {w : EuclideanSpace ℝ p × ℝ | Phi w.1 ≤ (w.2 : EReal)})
    (hbot : ∀ xi, Phi xi ≠ ⊥) (hlsc : LowerSemicontinuous Phi) :
    LowerSemicontinuous (relaxedBoxIndicator l u Phi) := by
  have heq : relaxedBoxIndicator l u Phi = Phi ∘ extendedBoxResidual l u :=
    funext (relaxedBoxIndicator_eq_apply_residual hbox hunc hconv hbot)
  rw [heq]
  exact hlsc.comp (continuous_extendedBoxResidual l u)

/-- Convexity of the real epigraph of `relaxedBoxIndicator l u Phi`. -/
theorem convex_epigraph_relaxedBoxIndicator (l u : p → EReal)
    {Phi : EuclideanSpace ℝ p → EReal} (hbot : ∀ xi, Phi xi ≠ ⊥)
    (hconv : Convex ℝ {w : EuclideanSpace ℝ p × ℝ | Phi w.1 ≤ (w.2 : EReal)}) :
    Convex ℝ {w : EuclideanSpace ℝ p × ℝ | relaxedBoxIndicator l u Phi w.1 ≤ (w.2 : EReal)} :=
  VariationalAnalysis.convex_epigraph_infConv hbot (VariationalAnalysis.charIndicator_ne_bot _)
    hconv (VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr (convex_extendedBox l u))

end RelaxedBoxIndicator

/-! ### Generalized Slack Projection and Proximal Equivalence -/

section GeneralizedSlackProj

variable {p : Type*} [Fintype p]

/-- Generalized slack projection `Π_{[l, u]}^Φ(v) := Π_{[l, u]}(v) + prox_{Φ/ρ}(R(v))` for an
extended box `(l, u)`, penalty `Phi`, and penalty parameter `rho > 0`. -/
@[expose] noncomputable def generalizedSlackProj (l u : p → EReal)
    (Phi : EuclideanSpace ℝ p → EReal)
    (rho : ℝ) (v : EuclideanSpace ℝ p) : EuclideanSpace ℝ p :=
  extendedEuclideanBoxProj l u v +
    TauCeti.proximalMap Phi (Real.toNNReal rho⁻¹) (extendedBoxResidual l u v)

theorem generalizedSlackProj_def (l u : p → EReal) (Phi : EuclideanSpace ℝ p → EReal) (rho : ℝ)
    (v : EuclideanSpace ℝ p) :
    generalizedSlackProj l u Phi rho v =
      extendedEuclideanBoxProj l u v +
        TauCeti.proximalMap Phi (Real.toNNReal rho⁻¹) (extendedBoxResidual l u v) := rfl

private lemma proximalMap_mem_zeroResidualBox_nnreal {Phi : EuclideanSpace ℝ p → EReal}
    (hunc : IsUnconditional Phi)
    (hconv : Convex ℝ {w : EuclideanSpace ℝ p × ℝ | Phi w.1 ≤ (w.2 : EReal)})
    (hPhi : TauCeti.IsProper Phi) {τ : ℝ≥0} (hτ : 0 < τ) (r : EuclideanSpace ℝ p) (i : p) :
    TauCeti.proximalMap Phi τ r i ∈ Set.Icc (min 0 (r i)) (max 0 (r i)) := by
  classical
  set sStar := TauCeti.proximalMap Phi τ r
  by_cases hne : (TauCeti.moreauYosidaResolvent Phi τ r).Nonempty
  · have hsStar : sStar ∈ TauCeti.moreauYosidaResolvent Phi τ r :=
      TauCeti.proximalMap_mem_of_nonempty hne
    let sBar : EuclideanSpace ℝ p :=
      WithLp.toLp 2 fun j ↦ max (min (sStar j) (max 0 (r j))) (min 0 (r j))
    have hsBar_abs : ∀ j, |sBar j| ≤ |sStar j| := fun j ↦ by
      change |max (min (sStar j) (max 0 (r j))) (min 0 (r j))| ≤ |sStar j|
      rcases lt_or_ge (sStar j) (min 0 (r j)) with hlt | hge
      · have hs_neg : sStar j ≤ 0 := (hlt.trans_le (min_le_left _ _)).le
        have hm_nonpos : min 0 (r j) ≤ 0 := min_le_left _ _
        rw [min_eq_left (hlt.le.trans min_le_max), max_eq_right hlt.le,
          abs_of_nonpos hm_nonpos, abs_of_nonpos hs_neg]
        linarith
      · rcases le_or_gt (sStar j) (max 0 (r j)) with hle | hgt
        · rw [min_eq_left hle, max_eq_left hge]
        · have hs_nonneg : 0 ≤ sStar j := (le_max_left 0 (r j)).trans hgt.le
          have hM_nonneg : 0 ≤ max 0 (r j) := le_max_left _ _
          rw [min_eq_right hgt.le, max_eq_left min_le_max,
            abs_of_nonneg hM_nonneg, abs_of_nonneg hs_nonneg]
          exact hgt.le
    have hPhi_le : Phi sBar ≤ Phi sStar := hunc.le_of_abs_le hconv hPhi.ne_bot hsBar_abs
    have hdist_coord : ∀ j, (r j - sBar j) ^ 2 ≤ (r j - sStar j) ^ 2 := fun j ↦ by
      have hr_mem : r j ∈ Set.Icc (min 0 (r j)) (max 0 (r j)) :=
        ⟨min_le_right _ _, le_max_right _ _⟩
      change (r j - max (min (sStar j) (max 0 (r j))) (min 0 (r j))) ^ 2 ≤ (r j - sStar j) ^ 2
      rcases lt_or_ge (sStar j) (min 0 (r j)) with hlt | hge
      · rw [min_eq_left (hlt.le.trans min_le_max), max_eq_right hlt.le]
        have h1 : 0 ≤ r j - min 0 (r j) := sub_nonneg.mpr hr_mem.1
        have h2 : r j - min 0 (r j) ≤ r j - sStar j := by linarith
        nlinarith
      · rcases le_or_gt (sStar j) (max 0 (r j)) with hle | hgt
        · rw [min_eq_left hle, max_eq_left hge]
        · rw [min_eq_right hgt.le, max_eq_left min_le_max]
          have h1 : 0 ≤ max 0 (r j) - r j := sub_nonneg.mpr hr_mem.2
          have h2 : max 0 (r j) - r j ≤ sStar j - r j := by linarith
          nlinarith
    by_contra hi
    have hlt_i : (r i - sBar i) ^ 2 < (r i - sStar i) ^ 2 := by
      rcases lt_or_ge (sStar i) (min 0 (r i)) with hlt | hge
      · have hbar : sBar i = min 0 (r i) := by
          change max (min (sStar i) (max 0 (r i))) (min 0 (r i)) = min 0 (r i)
          rw [min_eq_left (hlt.le.trans min_le_max), max_eq_right hlt.le]
        rw [hbar]
        have h1 : 0 ≤ r i - min 0 (r i) := sub_nonneg.mpr (min_le_right _ _)
        nlinarith
      · have hgt : max 0 (r i) < sStar i := lt_of_not_ge fun hle ↦ hi ⟨hge, hle⟩
        have hbar : sBar i = max 0 (r i) := by
          change max (min (sStar i) (max 0 (r i))) (min 0 (r i)) = max 0 (r i)
          rw [min_eq_right hgt.le, max_eq_left min_le_max]
        rw [hbar]
        have h1 : 0 ≤ max 0 (r i) - r i := sub_nonneg.mpr (le_max_right _ _)
        nlinarith
    have hdist_lt : dist r sBar ^ 2 < dist r sStar ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_lt_sum (fun j _ ↦ hdist_coord j) ⟨i, Finset.mem_univ i, hlt_i⟩
    have hτ_pos : (0 : ℝ) < (2 * (τ : ℝ)) := mul_pos two_pos (NNReal.coe_pos.mpr hτ)
    have hpen_lt : dist r sBar ^ 2 / (2 * (τ : ℝ)) < dist r sStar ^ 2 / (2 * (τ : ℝ)) :=
      div_lt_div_of_pos_right hdist_lt hτ_pos
    have hsStar_top : Phi sStar ≠ ⊤ :=
      TauCeti.apply_ne_top_of_mem_moreauYosidaResolvent hsStar
        (TauCeti.moreauYosida_ne_top_of_isProper hPhi hτ r)
    have hsBar_top : Phi sBar ≠ ⊤ := ne_top_of_le_ne_top hsStar_top hPhi_le
    have hopt := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτ hsStar sBar
    rw [← EReal.coe_toReal hsStar_top (hPhi.ne_bot sStar),
      ← EReal.coe_toReal hsBar_top (hPhi.ne_bot sBar), ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hopt
    have hPhi_real : (Phi sBar).toReal ≤ (Phi sStar).toReal :=
      EReal.toReal_le_toReal hPhi_le (hPhi.ne_bot sBar) hsStar_top
    linarith
  · have hEq : sStar = r := by dsimp [sStar]; simp [TauCeti.proximalMap_def, hne]
    rw [hEq]
    exact ⟨min_le_right _ _, le_max_right _ _⟩

/-- **Zero-residual box containment**: for `0 < rho`,
`sStar = TauCeti.proximalMap Phi (Real.toNNReal rho⁻¹) r` lies coordinatewise inside
`[min 0 (r i), max 0 (r i)]`. -/
theorem proximalMap_mem_zeroResidualBox {Phi : EuclideanSpace ℝ p → EReal}
    (hunc : IsUnconditional Phi)
    (hconv : Convex ℝ {w : EuclideanSpace ℝ p × ℝ | Phi w.1 ≤ (w.2 : EReal)})
    (hPhi : TauCeti.IsProper Phi) {rho : ℝ} (hrho : 0 < rho)
    (r : EuclideanSpace ℝ p) (i : p) :
    TauCeti.proximalMap Phi (Real.toNNReal rho⁻¹) r i ∈ Set.Icc (min 0 (r i)) (max 0 (r i)) :=
  proximalMap_mem_zeroResidualBox_nnreal hunc hconv hPhi
    (Real.toNNReal_pos.mpr (inv_pos.mpr hrho)) r i

private lemma extendedScalarBoxProj_add_zeroResidualBox {a b : EReal} (hab : a ≤ b)
    (ha : a ≠ ⊤) (hb : b ≠ ⊥) (t s : ℝ)
    (hs : s ∈ Set.Icc (min 0 (t - extendedScalarBoxProj a b t))
      (max 0 (t - extendedScalarBoxProj a b t))) :
    extendedScalarBoxProj a b (extendedScalarBoxProj a b t + s) = extendedScalarBoxProj a b t := by
  by_cases ht_mem : t ∈ extendedScalarInterval a b
  · rw [extendedScalarBoxProj_eq_self ht_mem] at hs ⊢
    rw [sub_self, min_self, max_self, Set.mem_Icc] at hs
    rw [le_antisymm hs.2 hs.1, add_zero, extendedScalarBoxProj_eq_self ht_mem]
  · rw [mem_extendedScalarInterval_iff, not_and_or, not_le, not_le] at ht_mem
    rcases ht_mem with hta | htb
    · cases a with
      | top => exact (ha rfl).elim
      | bot => exact (not_lt_bot hta).elim
      | coe r =>
        have htr : t < r := EReal.coe_lt_coe_iff.mp hta
        have hproj_eq : extendedScalarBoxProj (r : EReal) b t = r := by
          cases b with
          | bot => exact (hb rfl).elim
          | top => simp [htr.le]
          | coe s' =>
            have hrs' : r ≤ s' := EReal.coe_le_coe_iff.mp hab
            rw [extendedScalarBoxProj_coe_coe, min_eq_left (htr.le.trans hrs'), max_eq_right htr.le]
        rw [hproj_eq] at hs ⊢
        have hs0 : s ≤ 0 := hs.2.trans (max_le le_rfl (by linarith))
        cases b with
        | bot => exact (hb rfl).elim
        | top => simp [hs0]
        | coe s' =>
          have hrs' : r ≤ s' := EReal.coe_le_coe_iff.mp hab
          rw [extendedScalarBoxProj_coe_coe, min_eq_left (by linarith), max_eq_right (by linarith)]
    · cases b with
      | bot => exact (hb rfl).elim
      | top => exact (not_top_lt htb).elim
      | coe s' =>
        have hs't : s' < t := EReal.coe_lt_coe_iff.mp htb
        have hproj_eq : extendedScalarBoxProj a (s' : EReal) t = s' := by
          cases a with
          | top => exact (ha rfl).elim
          | bot => simp [hs't.le]
          | coe r =>
            have hrs' : r ≤ s' := EReal.coe_le_coe_iff.mp hab
            rw [extendedScalarBoxProj_coe_coe, min_eq_right hs't.le, max_eq_left hrs']
        rw [hproj_eq] at hs ⊢
        have hs0 : 0 ≤ s := (le_min le_rfl (by linarith)).trans hs.1
        cases a with
        | top => exact (ha rfl).elim
        | bot => simp [hs0]
        | coe r =>
          have hrs' : r ≤ s' := EReal.coe_le_coe_iff.mp hab
          rw [extendedScalarBoxProj_coe_coe, min_eq_right (by linarith), max_eq_left hrs']

/-- Box-projection invariance of `generalizedSlackProj`: projecting
`generalizedSlackProj l u Phi rho v` back onto `extendedBox l u` recovers
`extendedEuclideanBoxProj l u v`. -/
theorem extendedEuclideanBoxProj_generalizedSlackProj {l u : p → EReal}
    (hbox : IsExtendedBox l u) {Phi : EuclideanSpace ℝ p → EReal} (hunc : IsUnconditional Phi)
    (hconv : Convex ℝ {w : EuclideanSpace ℝ p × ℝ | Phi w.1 ≤ (w.2 : EReal)})
    (hPhi : TauCeti.IsProper Phi) {rho : ℝ} (hrho : 0 < rho)
    (v : EuclideanSpace ℝ p) :
    extendedEuclideanBoxProj l u (generalizedSlackProj l u Phi rho v) =
      extendedEuclideanBoxProj l u v := by
  ext i
  rw [extendedEuclideanBoxProj_apply, generalizedSlackProj_def, PiLp.add_apply,
    extendedEuclideanBoxProj_apply]
  have hs := proximalMap_mem_zeroResidualBox hunc hconv hPhi hrho (extendedBoxResidual l u v) i
  rw [extendedBoxResidual_apply] at hs
  exact extendedScalarBoxProj_add_zeroResidualBox (hbox i).1 (hbox i).2.1 (hbox i).2.2 (v i) _ hs

/-- Residual invariance of `generalizedSlackProj`: the box projection residual of
`generalizedSlackProj l u Phi rho v` equals
`TauCeti.proximalMap Phi (Real.toNNReal rho⁻¹) (extendedBoxResidual l u v)`. -/
theorem extendedBoxResidual_generalizedSlackProj {l u : p → EReal} (hbox : IsExtendedBox l u)
    {Phi : EuclideanSpace ℝ p → EReal} (hunc : IsUnconditional Phi)
    (hconv : Convex ℝ {w : EuclideanSpace ℝ p × ℝ | Phi w.1 ≤ (w.2 : EReal)})
    (hPhi : TauCeti.IsProper Phi) {rho : ℝ} (hrho : 0 < rho)
    (v : EuclideanSpace ℝ p) :
    extendedBoxResidual l u (generalizedSlackProj l u Phi rho v) =
      TauCeti.proximalMap Phi (Real.toNNReal rho⁻¹) (extendedBoxResidual l u v) := by
  rw [extendedBoxResidual_def,
    extendedEuclideanBoxProj_generalizedSlackProj hbox hunc hconv hPhi hrho v,
    generalizedSlackProj_def, add_sub_cancel_left]

/-- **Main Theorem (Generalized Slack Projection)**: for any non-degenerate extended box `(l, u)`,
proper lower semicontinuous convex unconditional penalty `Phi`, and `rho > 0`, the proximal
operator of `relaxedBoxIndicator l u Phi` with step `rho⁻¹` coincides with
`generalizedSlackProj l u Phi rho`. -/
theorem proximalMap_relaxedBoxIndicator_eq_generalizedSlackProj {l u : p → EReal}
    (hbox : IsExtendedBox l u) {Phi : EuclideanSpace ℝ p → EReal} (hunc : IsUnconditional Phi)
    (hconv : Convex ℝ {w : EuclideanSpace ℝ p × ℝ | Phi w.1 ≤ (w.2 : EReal)})
    (hlsc : LowerSemicontinuous Phi) (hPhi : TauCeti.IsProper Phi) {rho : ℝ}
    (hrho : 0 < rho) (v : EuclideanSpace ℝ p) :
    TauCeti.proximalMap (relaxedBoxIndicator l u Phi) (Real.toNNReal rho⁻¹) v =
      generalizedSlackProj l u Phi rho v := by
  set τ := Real.toNNReal rho⁻¹
  have hτ : 0 < τ := Real.toNNReal_pos.mpr (inv_pos.mpr hrho)
  have hg_prop := isProper_relaxedBoxIndicator hbox hunc hconv hPhi
  have hg_conv := convex_epigraph_relaxedBoxIndicator l u hPhi.ne_bot hconv
  have hg_lsc := lowerSemicontinuous_relaxedBoxIndicator hbox hunc hconv hPhi.ne_bot hlsc
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hg_prop hg_conv hg_lsc hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  intro z
  set zStar := generalizedSlackProj l u Phi rho v
  set r := extendedBoxResidual l u v
  set sStar := TauCeti.proximalMap Phi τ r
  have hzStar_res : extendedBoxResidual l u zStar = sStar :=
    extendedBoxResidual_generalizedSlackProj hbox hunc hconv hPhi hrho v
  have hzStar_diff : v - zStar = r - sStar := by
    simp only [zStar, generalizedSlackProj_def, r, extendedBoxResidual_def]; abel
  have hdist_eq : dist v zStar = dist r sStar := by
    rw [dist_eq_norm, dist_eq_norm, hzStar_diff]
  have hdist_le : dist r (extendedBoxResidual l u z) ≤ dist v z := by
    rw [dist_eq_norm, dist_eq_norm]; exact norm_extendedBoxResidual_sub_le l u v z
  have hpen_le : ((dist r (extendedBoxResidual l u z) ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) ≤
      ((dist v z ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := by
    rw [EReal.coe_le_coe_iff]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ dist_nonneg hdist_le 2) (by positivity)
  have hsStar_min := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτ
    (TauCeti.proximalMap_mem_moreauYosidaResolvent hPhi hconv hlsc hτ r)
    (extendedBoxResidual l u z)
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
    relaxedBoxIndicator_eq_apply_residual hbox hunc hconv hPhi.ne_bot zStar,
    relaxedBoxIndicator_eq_apply_residual hbox hunc hconv hPhi.ne_bot z,
    hzStar_res, hdist_eq]
  exact hsStar_min.trans (add_le_add le_rfl hpen_le)

/-- Unique global optimality characterization of `generalizedSlackProj l u Phi rho v` for the
proximal subproblem `w ↦ relaxedBoxIndicator l u Phi w + (rho / 2) * ‖w - v‖ ^ 2`. -/
theorem isMinOn_relaxedBoxIndicator_add_half_mul_norm_sq_iff {l u : p → EReal}
    (hbox : IsExtendedBox l u) {Phi : EuclideanSpace ℝ p → EReal} (hunc : IsUnconditional Phi)
    (hconv : Convex ℝ {w : EuclideanSpace ℝ p × ℝ | Phi w.1 ≤ (w.2 : EReal)})
    (hlsc : LowerSemicontinuous Phi) (hPhi : TauCeti.IsProper Phi) {rho : ℝ}
    (hrho : 0 < rho) (v z : EuclideanSpace ℝ p) :
    IsMinOn (fun w ↦ relaxedBoxIndicator l u Phi w +
        ((rho / 2 * ‖w - v‖ ^ 2 : ℝ) : EReal)) Set.univ z ↔
      z = generalizedSlackProj l u Phi rho v := by
  set τ := Real.toNNReal rho⁻¹
  have hτ : 0 < τ := Real.toNNReal_pos.mpr (inv_pos.mpr hrho)
  have hτ_val : (τ : ℝ) = rho⁻¹ := Real.coe_toNNReal rho⁻¹ (inv_nonneg.mpr hrho.le)
  have hobj : (fun w ↦ relaxedBoxIndicator l u Phi w + ((rho / 2 * ‖w - v‖ ^ 2 : ℝ) : EReal)) =
      (fun w ↦ relaxedBoxIndicator l u Phi w +
        ((edist v w ^ 2 / (2 * τ) : ℝ≥0∞) : EReal)) := by
    ext w
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, norm_sub_rev v w, hτ_val]
    congr 2; field_simp
  rw [hobj, ← TauCeti.mem_moreauYosidaResolvent_iff_isMinOn,
    ← TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
      (isProper_relaxedBoxIndicator hbox hunc hconv hPhi)
      (convex_epigraph_relaxedBoxIndicator l u hPhi.ne_bot hconv)
      (lowerSemicontinuous_relaxedBoxIndicator hbox hunc hconv hPhi.ne_bot hlsc) hτ,
    proximalMap_relaxedBoxIndicator_eq_generalizedSlackProj hbox hunc hconv hlsc hPhi hrho v]

end GeneralizedSlackProj

/-! ### Non-Vacuity and Counterexamples -/

section Counterexamples

/-- Nontrivial positive and negative witnesses for `IsUnconditional` on any nontrivial
finite-dimensional Euclidean space `EuclideanSpace ℝ p`. -/
theorem exists_isUnconditional_and_not {p : Type*} [Finite p]
    [Nontrivial (EuclideanSpace ℝ p)] :
    (∃ Phi : EuclideanSpace ℝ p → EReal, IsUnconditional Phi) ∧
      (∃ Psi : EuclideanSpace ℝ p → EReal, ¬ IsUnconditional Psi) := by
  classical
  have := Fintype.ofFinite p
  obtain ⟨x, hx⟩ := exists_ne (0 : EuclideanSpace ℝ p)
  have hi : ∃ i₀ : p, x i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (by ext i; exact hall i)
  obtain ⟨i₀, _⟩ := hi
  refine ⟨⟨fun xi ↦ (‖xi‖ : EReal), IsUnconditional.comp_norm (fun t ↦ (t : EReal))⟩,
    ⟨fun xi ↦ (xi i₀ : EReal), fun hunc ↦ ?_⟩⟩
  let xi : EuclideanSpace ℝ p := WithLp.toLp 2 fun j ↦ if j = i₀ then (1 : ℝ) else 0
  have heq := hunc (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) xi
  simp only [signFlip_apply, xi, ↓reduceIte, EReal.coe_eq_coe_iff] at heq
  norm_num at heq

/-- Counterexample showing `IsExtendedBox` is necessary: when `l = u = ⊤`, `extendedBox l u = ∅`,
so `relaxedBoxIndicator l u Phi 0 = ⊤ ≠ Phi (extendedBoxResidual l u 0)`. -/
theorem exists_not_isExtendedBox_relaxedBoxIndicator_ne :
    ∃ (l u : Fin 2 → EReal) (Phi : EuclideanSpace ℝ (Fin 2) → EReal),
      ¬ IsExtendedBox l u ∧ IsUnconditional Phi ∧
        Convex ℝ {w : EuclideanSpace ℝ (Fin 2) × ℝ | Phi w.1 ≤ (w.2 : EReal)} ∧
        LowerSemicontinuous Phi ∧ TauCeti.IsProper Phi ∧
        relaxedBoxIndicator l u Phi 0 ≠ Phi (extendedBoxResidual l u 0) := by
  refine ⟨fun _ ↦ ⊤, fun _ ↦ ⊤, fun xi ↦ ((‖xi‖ ^ 2 / 2 : ℝ) : EReal), fun h ↦ (h 0).2.1 rfl,
    IsUnconditional.comp_norm (fun t ↦ ((t ^ 2 / 2 : ℝ) : EReal)),
    TauCeti.convex_epigraph_half_norm_sq, TauCeti.lowerSemicontinuous_half_norm_sq,
    TauCeti.isProper_half_norm_sq, ?_⟩
  have hempty : extendedBox (fun _ : Fin 2 ↦ (⊤ : EReal)) (fun _ : Fin 2 ↦ ⊤) = ∅ :=
    eq_empty_of_forall_notMem fun x hx ↦ EReal.coe_ne_top (x 0) (top_le_iff.mp (hx 0).1)
  have hlhs : relaxedBoxIndicator (fun _ : Fin 2 ↦ (⊤ : EReal)) (fun _ : Fin 2 ↦ ⊤)
      (fun xi ↦ ((‖xi‖ ^ 2 / 2 : ℝ) : EReal)) 0 = ⊤ := by
    rw [relaxedBoxIndicator_apply, hempty, VariationalAnalysis.charIndicator_empty]
    simp [Pi.top_apply, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  rw [hlhs]
  exact (EReal.coe_ne_top _).symm

end Counterexamples

end BoxProjection

end
