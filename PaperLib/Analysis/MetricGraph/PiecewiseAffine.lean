module

public import PaperLib.Analysis.MetricGraph.Gluing
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Data.Finset.Sort

/-!
# Piecewise-Affine and Piecewise Integral-Affine Functions on Metric Multigraphs

One-dimensional and metric-multigraph piecewise-affine calculus on `MetricGraph V BEdge Ray`:

1. **One-dimensional piecewise-affine functions** (`IsPiecewiseAffineOnIcc`,
   `IsPiecewiseAffineOnIci`): exact right/left slopes (`rightSlopeOnIcc`, `leftSlopeOnIcc`,
   `rightSlopeOnIci`, `leftSlopeOnIci`, `terminalSlope`), algebraic and lattice closure,
   subinterval restriction, splitting/gluing at interior points, one-dimensional integration by
   parts (`oneDim_pa_ibp`), and constancy from vanishing Dirichlet energy
   (`IsPiecewiseAffineOnIcc.eq_const_of_integral_sq_eq_zero`).
2. **Metric-graph piecewise-affine and piecewise integral-affine functions**
   (`IsPiecewiseAffine`, `IsPiecewiseIntegralAffine`): algebraic/lattice closure, global
   continuity on walk-preconnected graphs with finitely many bounded edges and rays
   (`IsPiecewiseAffine.continuous`), and subdivision invariance under `subdivideEdgeFun` and
   `subdivideEdgeIsometryEquiv`.
3. **Non-vacuity witnesses on `segmentGraph`**: positive witness (`segmentCoord` is piecewise
   integral-affine) and negative witnesses (`(segmentCoord)^2` is continuous but not piecewise
   affine; `(1 / 2) * segmentCoord` is piecewise affine but not piecewise integral-affine).

Graph Laplacian, integration by parts on compact metric graphs, maximum principles, Poisson
solvability, and two-point Green kernels are developed in
`PaperLib.Analysis.MetricGraph.Laplacian`.

## Main declarations

- `MetricGraph.IsPiecewiseAffineOnIcc`, `MetricGraph.IsPiecewiseAffineOnIci`,
  `MetricGraph.rightSlopeOnIcc`, `MetricGraph.leftSlopeOnIcc`, `MetricGraph.rightSlopeOnIci`,
  `MetricGraph.leftSlopeOnIci`, `MetricGraph.terminalSlope`
- `MetricGraph.oneDim_pa_ibp`, `MetricGraph.IsPiecewiseAffineOnIcc.eq_const_of_integral_sq_eq_zero`
- `MetricGraph.IsPiecewiseAffine`, `MetricGraph.IsPiecewiseIntegralAffine`,
  `MetricGraph.IsPiecewiseAffine.continuous`,
  `MetricGraph.isPiecewiseAffine_comp_subdivideEdgeFun`,
  `MetricGraph.isPiecewiseAffine_comp_subdivideEdgeIsometryEquiv`
- `MetricGraph.isPiecewiseIntegralAffine_segmentCoord`,
  `MetricGraph.isPiecewiseAffine_segmentCoord`,
  `MetricGraph.not_isPiecewiseAffine_segmentCoord_sq`,
  `MetricGraph.not_isPiecewiseIntegralAffine_half_segmentCoord`

## References

* JuAe Song, *$\boldsymbol{T}$-algebra homomorphisms between rational function semifields of
  tropical curves*, arXiv:2304.03508 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MetricGraph

/-! ### 1. One-Dimensional Piecewise-Affine Functions on `[a, b]` and `[0, +∞)` -/

section OneDimPiecewiseAffine

/-- A real function `f : ℝ → ℝ` is *piecewise affine on `[a, b]`* if it is continuous on `[a, b]`
and there exists a finite set `S : Finset ℝ` in `(a, b)` such that on every `[u, v] ⊆ [a, b]`
whose interior `(u, v)` avoids `S`, `f` is affine. -/
def IsPiecewiseAffineOnIcc (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Set.Icc a b) ∧
    ∃ S : Finset ℝ, (↑S : Set ℝ) ⊆ Set.Ioo a b ∧
      ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → Disjoint (↑S : Set ℝ) (Set.Ioo u v) →
        ∃ m c : ℝ, ∀ t ∈ Set.Icc u v, f t = m * t + c

lemma isPiecewiseAffineOnIcc_def (a b : ℝ) (f : ℝ → ℝ) :
    IsPiecewiseAffineOnIcc a b f = (ContinuousOn f (Set.Icc a b) ∧
      ∃ S : Finset ℝ, (↑S : Set ℝ) ⊆ Set.Ioo a b ∧
        ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → Disjoint (↑S : Set ℝ) (Set.Ioo u v) →
          ∃ m c : ℝ, ∀ t ∈ Set.Icc u v, f t = m * t + c) := rfl

@[grind =] lemma isPiecewiseAffineOnIcc_iff (a b : ℝ) (f : ℝ → ℝ) :
    IsPiecewiseAffineOnIcc a b f ↔ ContinuousOn f (Set.Icc a b) ∧
      ∃ S : Finset ℝ, (↑S : Set ℝ) ⊆ Set.Ioo a b ∧
        ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → Disjoint (↑S : Set ℝ) (Set.Ioo u v) →
          ∃ m c : ℝ, ∀ t ∈ Set.Icc u v, f t = m * t + c := Iff.rfl

/-- Exact right-hand affine slope of `f` at `t ∈ [a, b)` on `[a, b]` (`0` otherwise). -/
noncomputable def rightSlopeOnIcc (a b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := by
  classical
  exact if h : ∃ m : ℝ, ∃ ε > 0, ∀ s ∈ Set.Icc t (min b (t + ε)), f s = f t + m * (s - t) then
    if a ≤ t ∧ t < b then Classical.choose h else 0 else 0

lemma rightSlopeOnIcc_def (a b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    rightSlopeOnIcc a b f t = (by
      classical
      exact if h : ∃ m : ℝ, ∃ ε > 0, ∀ s ∈ Set.Icc t (min b (t + ε)), f s = f t + m * (s - t) then
        if a ≤ t ∧ t < b then Classical.choose h else 0 else 0) := rfl

/-- Exact left-hand affine slope of `f` at `t ∈ (a, b]` on `[a, b]` (`0` otherwise). -/
noncomputable def leftSlopeOnIcc (a b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := by
  classical
  exact if h : ∃ m : ℝ, ∃ ε > 0, ∀ s ∈ Set.Icc (max a (t - ε)) t, f s = f t + m * (s - t) then
    if a < t ∧ t ≤ b then Classical.choose h else 0 else 0

lemma leftSlopeOnIcc_def (a b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    leftSlopeOnIcc a b f t = (by
      classical
      exact if h : ∃ m : ℝ, ∃ ε > 0, ∀ s ∈ Set.Icc (max a (t - ε)) t, f s = f t + m * (s - t) then
        if a < t ∧ t ≤ b then Classical.choose h else 0 else 0) := rfl

private lemma affine_slope_unique_right {b t m₁ m₂ ε₁ ε₂ : ℝ} (htb : t < b) (hε₁ : 0 < ε₁)
    (hε₂ : 0 < ε₂) {f : ℝ → ℝ}
    (h₁ : ∀ s ∈ Set.Icc t (min b (t + ε₁)), f s = f t + m₁ * (s - t))
    (h₂ : ∀ s ∈ Set.Icc t (min b (t + ε₂)), f s = f t + m₂ * (s - t)) : m₁ = m₂ := by
  let δ := min (b - t) (min ε₁ ε₂)
  have hδ : 0 < δ := lt_min (sub_pos.mpr htb) (lt_min hε₁ hε₂)
  have heq := (h₁ (t + δ) ⟨by linarith, le_min (by linarith [min_le_left (b - t) (min ε₁ ε₂)])
    (by linarith [(min_le_right (b - t) (min ε₁ ε₂)).trans (min_le_left ε₁ ε₂)])⟩).symm.trans
    (h₂ (t + δ) ⟨by linarith, le_min (by linarith [min_le_left (b - t) (min ε₁ ε₂)])
      (by linarith [(min_le_right (b - t) (min ε₁ ε₂)).trans (min_le_right ε₁ ε₂)])⟩)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (m₁ - m₂) * δ = 0)).resolve_right hδ.ne')

private lemma affine_slope_unique_left {a t m₁ m₂ ε₁ ε₂ : ℝ} (hat : a < t) (hε₁ : 0 < ε₁)
    (hε₂ : 0 < ε₂) {f : ℝ → ℝ}
    (h₁ : ∀ s ∈ Set.Icc (max a (t - ε₁)) t, f s = f t + m₁ * (s - t))
    (h₂ : ∀ s ∈ Set.Icc (max a (t - ε₂)) t, f s = f t + m₂ * (s - t)) : m₁ = m₂ := by
  let δ := min (t - a) (min ε₁ ε₂)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hat) (lt_min hε₁ hε₂)
  have heq := (h₁ (t - δ) ⟨max_le (by linarith [min_le_left (t - a) (min ε₁ ε₂)])
    (by linarith [(min_le_right (t - a) (min ε₁ ε₂)).trans (min_le_left ε₁ ε₂)]),
    by linarith⟩).symm.trans
    (h₂ (t - δ) ⟨max_le (by linarith [min_le_left (t - a) (min ε₁ ε₂)])
      (by linarith [(min_le_right (t - a) (min ε₁ ε₂)).trans (min_le_right ε₁ ε₂)]), by linarith⟩)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (m₁ - m₂) * δ = 0)).resolve_right hδ.ne')

/-- If `f` is affine with slope `m` on `[t, min b (t + ε)]` with `a ≤ t < b`, `0 < ε`, then
`rightSlopeOnIcc a b f t = m`. -/
theorem rightSlopeOnIcc_eq_of_affine {a b t m ε : ℝ} (hat : a ≤ t) (htb : t < b) (hε : 0 < ε)
    {f : ℝ → ℝ} (hf : ∀ s ∈ Set.Icc t (min b (t + ε)), f s = f t + m * (s - t)) :
    rightSlopeOnIcc a b f t = m := by
  classical
  have hex : ∃ m' : ℝ, ∃ ε' > 0, ∀ s ∈ Set.Icc t (min b (t + ε')), f s = f t + m' * (s - t) :=
    ⟨m, ε, hε, hf⟩
  simp only [rightSlopeOnIcc, hex, ↓reduceDIte, hat, htb, and_self, ↓reduceIte]
  obtain ⟨ε', hε', hspec⟩ := Classical.choose_spec hex
  exact affine_slope_unique_right htb hε' hε hspec hf

/-- If `f` is affine with slope `m` on `[max a (t - ε), t]` with `a < t ≤ b`, `0 < ε`, then
`leftSlopeOnIcc a b f t = m`. -/
theorem leftSlopeOnIcc_eq_of_affine {a b t m ε : ℝ} (hat : a < t) (htb : t ≤ b) (hε : 0 < ε)
    {f : ℝ → ℝ} (hf : ∀ s ∈ Set.Icc (max a (t - ε)) t, f s = f t + m * (s - t)) :
    leftSlopeOnIcc a b f t = m := by
  classical
  have hex : ∃ m' : ℝ, ∃ ε' > 0, ∀ s ∈ Set.Icc (max a (t - ε')) t, f s = f t + m' * (s - t) :=
    ⟨m, ε, hε, hf⟩
  simp only [leftSlopeOnIcc, hex, ↓reduceDIte, hat, htb, and_self, ↓reduceIte]
  obtain ⟨ε', hε', hspec⟩ := Classical.choose_spec hex
  exact affine_slope_unique_left hat hε' hε hspec hf

lemma rightSlopeOnIcc_eq_of_eq_mul_add {a b u v t m c : ℝ} (hau : a ≤ u) (hvb : v ≤ b) (hut : u ≤ t)
    (htv : t < v) {f : ℝ → ℝ} (hf : ∀ s ∈ Set.Icc u v, f s = m * s + c) :
    rightSlopeOnIcc a b f t = m :=
  rightSlopeOnIcc_eq_of_affine (hau.trans hut) (htv.trans_le hvb) (sub_pos.mpr htv) fun s hs ↦ by
    rw [hf s ⟨hut.trans hs.1, hs.2.trans ((min_le_right _ _).trans (by linarith))⟩,
      hf t ⟨hut, htv.le⟩]; ring

lemma leftSlopeOnIcc_eq_of_eq_mul_add {a b u v t m c : ℝ} (hau : a ≤ u) (hvb : v ≤ b) (hut : u < t)
    (htv : t ≤ v) {f : ℝ → ℝ} (hf : ∀ s ∈ Set.Icc u v, f s = m * s + c) :
    leftSlopeOnIcc a b f t = m :=
  leftSlopeOnIcc_eq_of_affine (hau.trans_lt hut) (htv.trans hvb) (sub_pos.mpr hut) fun s hs ↦ by
    rw [hf s ⟨(by linarith : u ≤ t - (t - u)).trans ((le_max_right _ _).trans hs.1),
        hs.2.trans htv⟩,
      hf t ⟨hut.le, htv⟩]; ring

private lemma exists_right_avoiding (S : Finset ℝ) {t b : ℝ} (htb : t < b) :
    ∃ v : ℝ, t < v ∧ v ≤ b ∧ Disjoint (↑S : Set ℝ) (Set.Ioo t v) := by
  classical
  let R := S.filter (fun x ↦ t < x ∧ x < b)
  by_cases hR : R.Nonempty
  · have hm := Finset.mem_filter.mp (R.min'_mem hR)
    refine ⟨R.min' hR, hm.2.1, hm.2.2.le, Set.disjoint_left.mpr fun x hxS hxI ↦
      hxI.2.not_ge (R.min'_le x (Finset.mem_filter.mpr
        ⟨Finset.mem_coe.mp hxS, hxI.1, hxI.2.trans_le hm.2.2.le⟩))⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hR
    exact ⟨b, htb, le_rfl, Set.disjoint_left.mpr fun x hxS hxI ↦
      Finset.notMem_empty x (hR ▸ Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hxS, hxI.1, hxI.2⟩)⟩

private lemma exists_left_avoiding (S : Finset ℝ) {a t : ℝ} (hat : a < t) :
    ∃ u : ℝ, a ≤ u ∧ u < t ∧ Disjoint (↑S : Set ℝ) (Set.Ioo u t) := by
  classical
  let L := S.filter (fun x ↦ a < x ∧ x < t)
  by_cases hL : L.Nonempty
  · have hm := Finset.mem_filter.mp (L.max'_mem hL)
    refine ⟨L.max' hL, hm.2.1.le, hm.2.2, Set.disjoint_left.mpr fun x hxS hxI ↦
      hxI.1.not_ge (L.le_max' x (Finset.mem_filter.mpr
        ⟨Finset.mem_coe.mp hxS, hm.2.1.le.trans_lt hxI.1, hxI.2⟩))⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hL
    exact ⟨a, le_rfl, hat, Set.disjoint_left.mpr fun x hxS hxI ↦
      Finset.notMem_empty x (hL ▸ Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hxS, hxI.1, hxI.2⟩)⟩

/-- Every piecewise-affine function on `[a, b]` is affine with slope `rightSlopeOnIcc a b f t` on
some `[t, min b (t + ε)]` for any `t ∈ [a, b)`. -/
theorem IsPiecewiseAffineOnIcc.exists_right_affine {a b : ℝ} {f : ℝ → ℝ}
    (hf : IsPiecewiseAffineOnIcc a b f) {t : ℝ} (ha : a ≤ t) (hb : t < b) :
    ∃ ε > 0, ∀ s ∈ Set.Icc t (min b (t + ε)), f s = f t + rightSlopeOnIcc a b f t * (s - t) := by
  obtain ⟨_, S, _, hS⟩ := hf
  obtain ⟨v, htv, hvb, hdisj⟩ := exists_right_avoiding S hb
  obtain ⟨m, c, hmc⟩ := hS t v ha htv hvb hdisj
  rw [rightSlopeOnIcc_eq_of_eq_mul_add ha hvb le_rfl htv hmc]
  exact ⟨v - t, sub_pos.mpr htv, fun s hs ↦ by
    rw [hmc s ⟨hs.1, hs.2.trans ((min_le_right _ _).trans (by linarith))⟩,
      hmc t ⟨le_rfl, htv.le⟩]; ring⟩

/-- Every piecewise-affine function on `[a, b]` is affine with slope `leftSlopeOnIcc a b f t` on
some `[max a (t - ε), t]` for any `t ∈ (a, b]`. -/
theorem IsPiecewiseAffineOnIcc.exists_left_affine {a b : ℝ} {f : ℝ → ℝ}
    (hf : IsPiecewiseAffineOnIcc a b f) {t : ℝ} (ha : a < t) (hb : t ≤ b) :
    ∃ ε > 0, ∀ s ∈ Set.Icc (max a (t - ε)) t, f s = f t + leftSlopeOnIcc a b f t * (s - t) := by
  obtain ⟨_, S, _, hS⟩ := hf
  obtain ⟨u, hau, hut, hdisj⟩ := exists_left_avoiding S ha
  obtain ⟨m, c, hmc⟩ := hS u t hau hut hb hdisj
  rw [leftSlopeOnIcc_eq_of_eq_mul_add hau hb hut le_rfl hmc]
  exact ⟨t - u, sub_pos.mpr hut, fun s hs ↦ by
    rw [hmc s ⟨(by linarith : u ≤ t - (t - u)).trans ((le_max_right _ _).trans hs.1), hs.2⟩,
      hmc t ⟨hut.le, le_rfl⟩]; ring⟩

/-- Away from the breakpoint set `S`, right and left slopes coincide. -/
theorem IsPiecewiseAffineOnIcc.rightSlope_eq_leftSlope_of_notMem {a b : ℝ} {f : ℝ → ℝ}
    {S : Finset ℝ}
    (hS : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → Disjoint (↑S : Set ℝ) (Set.Ioo u v) →
      ∃ m c : ℝ, ∀ t ∈ Set.Icc u v, f t = m * t + c)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) (htS : t ∉ S) :
    rightSlopeOnIcc a b f t = leftSlopeOnIcc a b f t := by
  obtain ⟨u, hau, hut, hdu⟩ := exists_left_avoiding S ht.1
  obtain ⟨v, htv, hvb, hdv⟩ := exists_right_avoiding S ht.2
  have hdisj : Disjoint (↑S : Set ℝ) (Set.Ioo u v) := Set.disjoint_left.mpr fun x hxS hxI ↦ by
    rcases lt_trichotomy x t with hlt | rfl | hgt
    · exact Set.disjoint_left.mp hdu hxS ⟨hxI.1, hlt⟩
    · exact htS (Finset.mem_coe.mp hxS)
    · exact Set.disjoint_left.mp hdv hxS ⟨hgt, hxI.2⟩
  obtain ⟨m, c, hmc⟩ := hS u v hau (hut.trans htv) hvb hdisj
  rw [rightSlopeOnIcc_eq_of_eq_mul_add hau hvb hut.le htv hmc,
    leftSlopeOnIcc_eq_of_eq_mul_add hau hvb hut htv.le hmc]

theorem isPiecewiseAffineOnIcc_affine (a b m c : ℝ) :
    IsPiecewiseAffineOnIcc a b (fun t ↦ m * t + c) :=
  ⟨((continuous_const.mul continuous_id).add continuous_const).continuousOn, ∅, by simp,
    fun _ _ _ _ _ _ ↦ ⟨m, c, fun _ _ ↦ rfl⟩⟩

theorem isPiecewiseAffineOnIcc_const (a b c : ℝ) : IsPiecewiseAffineOnIcc a b (fun _ ↦ c) := by
  simpa using isPiecewiseAffineOnIcc_affine a b 0 c

theorem IsPiecewiseAffineOnIcc.congr {a b : ℝ} {f g : ℝ → ℝ}
    (hf : IsPiecewiseAffineOnIcc a b f) (hfg : ∀ t ∈ Set.Icc a b, g t = f t) :
    IsPiecewiseAffineOnIcc a b g := by
  obtain ⟨hc, S, hSsub, hS⟩ := hf
  refine ⟨hc.congr hfg, S, hSsub, fun u v hau huv hvb hd ↦ ?_⟩
  obtain ⟨m, c, hmc⟩ := hS u v hau huv hvb hd
  exact ⟨m, c, fun t ht ↦ (hfg t ⟨hau.trans ht.1, ht.2.trans hvb⟩).trans (hmc t ht)⟩

theorem IsPiecewiseAffineOnIcc.mono {a b a' b' : ℝ} {f : ℝ → ℝ}
    (hf : IsPiecewiseAffineOnIcc a b f) (ha : a ≤ a') (hb : b' ≤ b) :
    IsPiecewiseAffineOnIcc a' b' f := by
  classical
  obtain ⟨hc, S, _, hS⟩ := hf
  refine ⟨hc.mono (Set.Icc_subset_Icc ha hb), S.filter (fun x ↦ a' < x ∧ x < b'),
    fun _ hx ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2, fun u v hau huv hvb hd ↦
    hS u v (ha.trans hau) huv (hvb.trans hb) (Set.disjoint_left.mpr fun x hxS hxI ↦
      Set.disjoint_left.mp hd (Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_coe.mp hxS, hau.trans_lt hxI.1, hxI.2.trans_le hvb⟩)) hxI)⟩

theorem isPiecewiseAffineOnIcc_comp_add_right {a b d : ℝ} {f : ℝ → ℝ} :
    IsPiecewiseAffineOnIcc (a - d) (b - d) (fun t ↦ f (t + d)) ↔ IsPiecewiseAffineOnIcc a b f := by
  classical
  have fwd : ∀ {a₁ b₁ d₁ : ℝ} {g : ℝ → ℝ}, IsPiecewiseAffineOnIcc a₁ b₁ g →
      IsPiecewiseAffineOnIcc (a₁ - d₁) (b₁ - d₁) (fun t ↦ g (t + d₁)) := by
    intro a₁ b₁ d₁ g ⟨hc, S, hSsub, hS⟩
    refine ⟨hc.comp (continuous_id.add continuous_const).continuousOn
        (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩), S.image (· - d₁), fun x hx ↦ ?_,
      fun u v hau huv hvb hd ↦ ?_⟩
    · obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      have hy := hSsub (Finset.mem_coe.mpr hyS); exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · obtain ⟨m, c, hmc⟩ := hS (u + d₁) (v + d₁) (by linarith) (by linarith) (by linarith)
        (Set.disjoint_left.mpr fun x hxS hxI ↦ Set.disjoint_left.mp hd
          (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, Finset.mem_coe.mp hxS, rfl⟩))
          ⟨by linarith [hxI.1], by linarith [hxI.2]⟩)
      exact ⟨m, m * d₁ + c, fun t ht ↦ by
        dsimp only; rw [hmc (t + d₁) ⟨by linarith [ht.1], by linarith [ht.2]⟩]; ring⟩
  refine ⟨fun h ↦ ?_, fwd⟩
  have h' := fwd (d₁ := -d) h
  rw [show a - d - -d = a by ring, show b - d - -d = b by ring] at h'
  exact h'.congr fun t _ ↦ by simp

theorem isPiecewiseAffineOnIcc_of_split {a t₀ b : ℝ} {f : ℝ → ℝ} (ht₀ : t₀ ∈ Set.Ioo a b)
    (hL : IsPiecewiseAffineOnIcc a t₀ f) (hR : IsPiecewiseAffineOnIcc t₀ b f) :
    IsPiecewiseAffineOnIcc a b f := by
  classical
  obtain ⟨hcL, SL, hSLsub, hSL⟩ := hL; obtain ⟨hcR, SR, hSRsub, hSR⟩ := hR
  refine ⟨(Set.Icc_union_Icc_eq_Icc ht₀.1.le ht₀.2.le).symm ▸
      hcL.union_of_isClosed hcR isClosed_Icc isClosed_Icc,
    insert t₀ (SL ∪ SR), fun x hx ↦ ?_, fun u v hau huv hvb hd ↦ ?_⟩
  · simp only [Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff, Set.mem_union] at hx
    rcases hx with rfl | hxL | hxR
    · exact ht₀
    · exact ⟨(hSLsub hxL).1, (hSLsub hxL).2.trans ht₀.2⟩
    · exact ⟨ht₀.1.trans (hSRsub hxR).1, (hSRsub hxR).2⟩
  · rcases le_or_gt v t₀ with hvt | htv
    · exact hSL u v hau huv hvt (Set.disjoint_left.mpr fun x hxS hxI ↦ Set.disjoint_left.mp hd
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_coe.mp hxS)))) hxI)
    · have htu : t₀ ≤ u := by
        by_contra hlt; push Not at hlt
        exact Set.disjoint_left.mp hd (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)) ⟨hlt, htv⟩
      exact hSR u v htu huv hvb (Set.disjoint_left.mpr fun x hxS hxI ↦ Set.disjoint_left.mp hd
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_coe.mp hxS)))) hxI)

theorem IsPiecewiseAffineOnIcc.add {a b : ℝ} {f g : ℝ → ℝ}
    (hf : IsPiecewiseAffineOnIcc a b f) (hg : IsPiecewiseAffineOnIcc a b g) :
    IsPiecewiseAffineOnIcc a b (fun t ↦ f t + g t) := by
  classical
  obtain ⟨hcf, Sf, hSfsub, hSf⟩ := hf; obtain ⟨hcg, Sg, hSgsub, hSg⟩ := hg
  refine ⟨hcf.add hcg, Sf ∪ Sg, Finset.coe_union Sf Sg ▸ Set.union_subset hSfsub hSgsub,
    fun u v hau huv hvb hd ↦ ?_⟩
  rw [Finset.coe_union, Set.disjoint_union_left] at hd
  obtain ⟨mf, cf, hmf⟩ := hSf u v hau huv hvb hd.1
  obtain ⟨mg, cg, hmg⟩ := hSg u v hau huv hvb hd.2
  exact ⟨mf + mg, cf + cg, fun t ht ↦ by dsimp only; rw [hmf t ht, hmg t ht]; ring⟩

theorem IsPiecewiseAffineOnIcc.smul {a b : ℝ} (c : ℝ) {f : ℝ → ℝ}
    (hf : IsPiecewiseAffineOnIcc a b f) : IsPiecewiseAffineOnIcc a b (fun t ↦ c * f t) := by
  obtain ⟨hc, S, hSsub, hS⟩ := hf
  refine ⟨continuousOn_const.mul hc, S, hSsub, fun u v hau huv hvb hd ↦ ?_⟩
  obtain ⟨m, d, hmd⟩ := hS u v hau huv hvb hd
  exact ⟨c * m, c * d, fun t ht ↦ by dsimp only; rw [hmd t ht]; ring⟩

theorem IsPiecewiseAffineOnIcc.neg {a b : ℝ} {f : ℝ → ℝ}
    (hf : IsPiecewiseAffineOnIcc a b f) : IsPiecewiseAffineOnIcc a b (fun t ↦ -f t) := by
  simpa using hf.smul (-1)

theorem IsPiecewiseAffineOnIcc.sub {a b : ℝ} {f g : ℝ → ℝ}
    (hf : IsPiecewiseAffineOnIcc a b f) (hg : IsPiecewiseAffineOnIcc a b g) :
    IsPiecewiseAffineOnIcc a b (fun t ↦ f t - g t) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Build the sorted partition `a = p₀ < p₁ < ... < pₙ = b` from `S ⊆ (a, b)`. -/
private lemma exists_partition_of_finset {a b : ℝ} (hab : a < b) (S : Finset ℝ)
    (hS : (↑S : Set ℝ) ⊆ Set.Ioo a b) :
    ∃ (n : ℕ) (p : Fin (n + 1) → ℝ),
      StrictMono p ∧ p 0 = a ∧ p (Fin.last n) = b ∧
      Set.range p = ↑(insert a (insert b S)) ∧
      ∀ i : Fin n, Disjoint (↑S : Set ℝ) (Set.Ioo (p i.castSucc) (p i.succ)) := by
  classical
  let T : Finset ℝ := insert a (insert b S)
  have haT : a ∈ T := Finset.mem_insert_self _ _
  have hbT : b ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have h2 : 2 ≤ T.card := by
    calc 2 = ({a, b} : Finset ℝ).card := (Finset.card_pair hab.ne).symm
      _ ≤ T.card := Finset.card_le_card fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl; exacts [haT, hbT]
  let n := T.card - 1
  have hcard : T.card = n + 1 := by omega
  let e : Fin (n + 1) ↪o ℝ := T.orderEmbOfFin hcard
  have hp0 : e 0 = a := le_antisymm (by
    obtain ⟨j, hj⟩ : a ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr haT
    exact hj ▸ e.monotone (Fin.zero_le j)) (by
    have hx := T.orderEmbOfFin_mem hcard 0
    simp only [T, Finset.mem_insert] at hx
    rcases hx with h | h | h
    exacts [h.symm.le, h ▸ hab.le, (hS (Finset.mem_coe.mpr h)).1.le])
  have hplast : e (Fin.last n) = b := le_antisymm (by
    have hx := T.orderEmbOfFin_mem hcard (Fin.last n)
    simp only [T, Finset.mem_insert] at hx
    rcases hx with h | h | h
    exacts [h ▸ hab.le, h.le, (hS (Finset.mem_coe.mpr h)).2.le]) (by
    obtain ⟨j, hj⟩ : b ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr hbT
    exact hj ▸ e.monotone (Fin.le_last j))
  refine ⟨n, e, e.strictMono, hp0, hplast, Finset.range_orderEmbOfFin T hcard,
    fun i ↦ Set.disjoint_left.mpr fun x hxS hxI ↦ ?_⟩
  obtain ⟨j, rfl⟩ : x ∈ Set.range e := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_coe.mp hxS))
  have h1 : i.val < j.val := e.strictMono.lt_iff_lt.mp hxI.1
  have h2 : j.val < i.val + 1 := e.strictMono.lt_iff_lt.mp hxI.2
  omega

private lemma exists_interval_containing {n : ℕ} {p : Fin (n + 1) → ℝ}
    {u v : ℝ} (huv : u < v) (hu : p 0 ≤ u) (hv : v ≤ p (Fin.last n))
    (hnot : ∀ j : Fin (n + 1), p j ∉ Set.Ioo u v) :
    ∃ i : Fin n, p i.castSucc ≤ u ∧ v ≤ p i.succ := by
  classical
  let s : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ p j ≤ u
  have hs : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hu⟩⟩
  let j := s.max' hs
  have hju : p j ≤ u := (Finset.mem_filter.mp (s.max'_mem hs)).2
  have hj_lt : j.val < n := by
    by_contra hge
    have hjl : j = Fin.last n := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
    linarith [hjl ▸ hju]
  let i : Fin n := ⟨j.val, hj_lt⟩
  refine ⟨i, hju, ?_⟩
  have hnot_le : ¬ p i.succ ≤ u := fun hle ↦ by
    have h1 : i.val + 1 ≤ j.val := s.le_max' i.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    have h2 : i.val = j.val := rfl; omega
  push Not at hnot_le; by_contra hlt; push Not at hlt; exact hnot i.succ ⟨hnot_le, hlt⟩

theorem IsPiecewiseAffineOnIcc.posPart {a b : ℝ} {f : ℝ → ℝ}
    (hf : IsPiecewiseAffineOnIcc a b f) : IsPiecewiseAffineOnIcc a b (fun t ↦ max (f t) 0) := by
  classical
  obtain ⟨hc, S, hSsub, hS⟩ := hf
  by_cases hab : a < b
  · obtain ⟨n, p, hp_mono, hp0, hplast, hprange, hdisj⟩ := exists_partition_of_finset hab S hSsub
    let roots : Finset ℝ := Finset.univ.biUnion fun i : Fin n ↦
      if h : ∃ r ∈ Set.Ioo (p i.castSucc) (p i.succ), f r = 0 then {Classical.choose h} else ∅
    have hroots_sub : (↑roots : Set ℝ) ⊆ Set.Ioo a b := fun x hx ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hx)
      split_ifs at hi with h
      · rw [Finset.mem_singleton] at hi; subst hi
        obtain ⟨hr, _⟩ := Classical.choose_spec h
        exact ⟨(hp0 ▸ hp_mono.monotone (Fin.zero_le i.castSucc)).trans_lt hr.1,
          hr.2.trans_le (hplast ▸ hp_mono.monotone (Fin.le_last i.succ))⟩
      · exact (Finset.notMem_empty _ hi).elim
    refine ⟨hc.sup continuousOn_const, S ∪ roots,
      Finset.coe_union S roots ▸ Set.union_subset hSsub hroots_sub, fun u v hau huv hvb hd ↦ ?_⟩
    rw [Finset.coe_union, Set.disjoint_union_left] at hd
    obtain ⟨m, c, hmc⟩ := hS u v hau huv hvb hd.1
    have hcont_aff : Continuous fun s : ℝ ↦ m * s + c :=
      (continuous_const.mul continuous_id).add continuous_const
    by_cases hneg : ∃ t ∈ Set.Ioo u v, f t < 0
    · by_cases hpos : ∃ t ∈ Set.Ioo u v, 0 < f t
      · exfalso
        obtain ⟨t₁, ht₁, hlt₁⟩ := hneg; obtain ⟨t₂, ht₂, hgt₂⟩ := hpos
        have hnot_p : ∀ j : Fin (n + 1), p j ∉ Set.Ioo u v := fun j hj ↦ by
          have hmem : p j ∈ (↑(insert a (insert b S)) : Set ℝ) := hprange ▸ ⟨j, rfl⟩
          simp only [Finset.coe_insert, Set.mem_insert_iff] at hmem
          rcases hmem with hpa | hpb | hpS
          · linarith [hj.1]
          · linarith [hj.2]
          · exact Set.disjoint_left.mp hd.1 hpS hj
        obtain ⟨i, hpiu, hvpi⟩ :=
          exists_interval_containing huv (hp0.symm ▸ hau) (hplast.symm ▸ hvb) hnot_p
        obtain ⟨mi, ci, hmci⟩ := hS (p i.castSucc) (p i.succ)
          (hp0 ▸ hp_mono.monotone (Fin.zero_le _)) (hp_mono i.castSucc_lt_succ)
          (hplast ▸ hp_mono.monotone (Fin.le_last _)) (hdisj i)
        have h1 := hmci t₁ ⟨hpiu.trans ht₁.1.le, ht₁.2.le.trans hvpi⟩
        have h2 := hmci t₂ ⟨hpiu.trans ht₂.1.le, ht₂.2.le.trans hvpi⟩
        have hmi_ne : mi ≠ 0 := fun h0 ↦ by simp [h0] at h1 h2; linarith
        let r := -ci / mi
        have hfr_eq : mi * r + ci = 0 := by dsimp only [r]; rw [mul_div_cancel₀ _ hmi_ne]; ring
        have hruv : r ∈ Set.Ioo u v := by
          rcases lt_or_gt_of_ne hmi_ne with hmi | hmi
          · exact ⟨ht₂.1.trans (lt_of_mul_lt_mul_of_nonpos_left (by linarith) hmi.le),
              (lt_of_mul_lt_mul_of_nonpos_left (by linarith) hmi.le).trans ht₁.2⟩
          · exact ⟨ht₁.1.trans (lt_of_mul_lt_mul_left (by linarith) hmi.le),
              (lt_of_mul_lt_mul_left (by linarith) hmi.le).trans ht₂.2⟩
        have hr_in : r ∈ Set.Ioo (p i.castSucc) (p i.succ) :=
          ⟨hpiu.trans_lt hruv.1, hruv.2.trans_le hvpi⟩
        have hex : ∃ r' ∈ Set.Ioo (p i.castSucc) (p i.succ), f r' = 0 :=
          ⟨r, hr_in, (hmci r ⟨hr_in.1.le, hr_in.2.le⟩).trans hfr_eq⟩
        have hch_mem : Classical.choose hex ∈ roots := Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ i, by split_ifs; exact Finset.mem_singleton_self _⟩
        obtain ⟨hch_I, hch_zero⟩ := Classical.choose_spec hex
        have hch_eq : Classical.choose hex = r := by
          have heq := hmci (Classical.choose hex) ⟨hch_I.1.le, hch_I.2.le⟩
          exact sub_eq_zero.mp ((mul_eq_zero.mp
            (by linarith : mi * (Classical.choose hex - r) = 0)).resolve_left hmi_ne)
        exact Set.disjoint_left.mp hd.2 (Finset.mem_coe.mpr (hch_eq ▸ hch_mem)) hruv
      · push Not at hpos
        refine ⟨0, 0, fun t ht ↦ ?_⟩
        have hsub : Set.Ioo u v ⊆ {s | m * s + c ≤ 0} :=
          fun s hs ↦ (hmc s ⟨hs.1.le, hs.2.le⟩).symm.trans_le (hpos s hs)
        have hle : f t ≤ 0 := (hmc t ht).trans_le <|
          (isClosed_Iic.preimage hcont_aff).closure_subset_iff.mpr hsub
            (by rw [closure_Ioo huv.ne]; exact ht)
        simp [max_eq_right hle]
    · push Not at hneg
      refine ⟨m, c, fun t ht ↦ ?_⟩
      have hsub : Set.Ioo u v ⊆ {s | 0 ≤ m * s + c} :=
        fun s hs ↦ (hneg s hs).trans_eq (hmc s ⟨hs.1.le, hs.2.le⟩)
      have hge : 0 ≤ f t := ((isClosed_Ici.preimage hcont_aff).closure_subset_iff.mpr hsub
        (by rw [closure_Ioo huv.ne]; exact ht)).trans_eq (hmc t ht).symm
      dsimp only; rw [max_eq_left hge, hmc t ht]
  · exact ⟨hc.sup continuousOn_const, ∅, by simp, fun u v hau huv hvb _ ↦ by linarith⟩

theorem IsPiecewiseAffineOnIcc.max {a b : ℝ} {f g : ℝ → ℝ}
    (hf : IsPiecewiseAffineOnIcc a b f) (hg : IsPiecewiseAffineOnIcc a b g) :
    IsPiecewiseAffineOnIcc a b (fun t ↦ max (f t) (g t)) :=
  (hg.add (hf.sub hg).posPart).congr fun t _ ↦ by
    rcases le_total (f t) (g t) with h | h
    · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h), add_zero]
    · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h), add_sub_cancel]

theorem IsPiecewiseAffineOnIcc.min {a b : ℝ} {f g : ℝ → ℝ}
    (hf : IsPiecewiseAffineOnIcc a b f) (hg : IsPiecewiseAffineOnIcc a b g) :
    IsPiecewiseAffineOnIcc a b (fun t ↦ min (f t) (g t)) :=
  (hf.neg.max hg.neg).neg.congr fun t _ ↦ by
    rcases le_total (f t) (g t) with h | h
    · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
    · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]

theorem rightSlopeOnIcc_add {a b t : ℝ} {f g : ℝ → ℝ}
    (hf : IsPiecewiseAffineOnIcc a b f) (hg : IsPiecewiseAffineOnIcc a b g)
    (ha : a ≤ t) (hb : t < b) :
    rightSlopeOnIcc a b (fun s ↦ f s + g s) t =
      rightSlopeOnIcc a b f t + rightSlopeOnIcc a b g t := by
  obtain ⟨εf, hεf, hfa⟩ := hf.exists_right_affine ha hb
  obtain ⟨εg, hεg, hga⟩ := hg.exists_right_affine ha hb
  exact rightSlopeOnIcc_eq_of_affine ha hb (lt_min hεf hεg) fun s hs ↦ by
    rw [hfa s ⟨hs.1, hs.2.trans (min_le_min_left b (by linarith [min_le_left εf εg]))⟩,
      hga s ⟨hs.1, hs.2.trans (min_le_min_left b (by linarith [min_le_right εf εg]))⟩]; ring

theorem leftSlopeOnIcc_add {a b t : ℝ} {f g : ℝ → ℝ}
    (hf : IsPiecewiseAffineOnIcc a b f) (hg : IsPiecewiseAffineOnIcc a b g)
    (ha : a < t) (hb : t ≤ b) :
    leftSlopeOnIcc a b (fun s ↦ f s + g s) t =
      leftSlopeOnIcc a b f t + leftSlopeOnIcc a b g t := by
  obtain ⟨εf, hεf, hfa⟩ := hf.exists_left_affine ha hb
  obtain ⟨εg, hεg, hga⟩ := hg.exists_left_affine ha hb
  exact leftSlopeOnIcc_eq_of_affine ha hb (lt_min hεf hεg) fun s hs ↦ by
    rw [hfa s ⟨(max_le_max_left a (by linarith [min_le_left εf εg])).trans hs.1, hs.2⟩,
      hga s ⟨(max_le_max_left a (by linarith [min_le_right εf εg])).trans hs.1, hs.2⟩]; ring

theorem rightSlopeOnIcc_smul {a b t : ℝ} (c : ℝ) {f : ℝ → ℝ}
    (hf : IsPiecewiseAffineOnIcc a b f) (ha : a ≤ t) (hb : t < b) :
    rightSlopeOnIcc a b (fun s ↦ c * f s) t = c * rightSlopeOnIcc a b f t := by
  obtain ⟨ε, hε, hfa⟩ := hf.exists_right_affine ha hb
  exact rightSlopeOnIcc_eq_of_affine ha hb hε fun s hs ↦ by rw [hfa s hs]; ring

theorem leftSlopeOnIcc_smul {a b t : ℝ} (c : ℝ) {f : ℝ → ℝ}
    (hf : IsPiecewiseAffineOnIcc a b f) (ha : a < t) (hb : t ≤ b) :
    leftSlopeOnIcc a b (fun s ↦ c * f s) t = c * leftSlopeOnIcc a b f t := by
  obtain ⟨ε, hε, hfa⟩ := hf.exists_left_affine ha hb
  exact leftSlopeOnIcc_eq_of_affine ha hb hε fun s hs ↦ by rw [hfa s hs]; ring

@[simp] lemma rightSlopeOnIcc_const {a b t : ℝ} (c : ℝ) (ha : a ≤ t) (hb : t < b) :
    rightSlopeOnIcc a b (fun _ ↦ c) t = 0 :=
  rightSlopeOnIcc_eq_of_affine ha hb zero_lt_one fun _ _ ↦ by ring

@[simp] lemma leftSlopeOnIcc_const {a b t : ℝ} (c : ℝ) (ha : a < t) (hb : t ≤ b) :
    leftSlopeOnIcc a b (fun _ ↦ c) t = 0 :=
  leftSlopeOnIcc_eq_of_affine ha hb zero_lt_one fun _ _ ↦ by ring

lemma rightSlopeOnIcc_congr {a b t : ℝ} {f g : ℝ → ℝ} (hf : IsPiecewiseAffineOnIcc a b f)
    (hfg : ∀ s ∈ Set.Icc a b, g s = f s) (ha : a ≤ t) (hb : t < b) :
    rightSlopeOnIcc a b g t = rightSlopeOnIcc a b f t := by
  obtain ⟨ε, hε, hfa⟩ := hf.exists_right_affine ha hb
  exact rightSlopeOnIcc_eq_of_affine ha hb hε fun s hs ↦ by
    rw [hfg s ⟨ha.trans hs.1, hs.2.trans (min_le_left _ _)⟩, hfg t ⟨ha, hb.le⟩, hfa s hs]

lemma leftSlopeOnIcc_congr {a b t : ℝ} {f g : ℝ → ℝ} (hf : IsPiecewiseAffineOnIcc a b f)
    (hfg : ∀ s ∈ Set.Icc a b, g s = f s) (ha : a < t) (hb : t ≤ b) :
    leftSlopeOnIcc a b g t = leftSlopeOnIcc a b f t := by
  obtain ⟨ε, hε, hfa⟩ := hf.exists_left_affine ha hb
  exact leftSlopeOnIcc_eq_of_affine ha hb hε fun s hs ↦ by
    rw [hfg s ⟨(le_max_left _ _).trans hs.1, hs.2.trans hb⟩, hfg t ⟨ha.le, hb⟩, hfa s hs]

lemma rightSlopeOnIcc_mono {a b a' b' t : ℝ} {f : ℝ → ℝ} (hf : IsPiecewiseAffineOnIcc a b f)
    (ha : a ≤ a') (hb : b' ≤ b) (ha' : a' ≤ t) (hb' : t < b') :
    rightSlopeOnIcc a' b' f t = rightSlopeOnIcc a b f t := by
  obtain ⟨ε, hε, hfa⟩ := hf.exists_right_affine (ha.trans ha') (hb'.trans_le hb)
  exact rightSlopeOnIcc_eq_of_affine ha' hb' hε fun s hs ↦
    hfa s ⟨hs.1, hs.2.trans (min_le_min_right _ hb)⟩

lemma leftSlopeOnIcc_mono {a b a' b' t : ℝ} {f : ℝ → ℝ} (hf : IsPiecewiseAffineOnIcc a b f)
    (ha : a ≤ a') (hb : b' ≤ b) (ha' : a' < t) (hb' : t ≤ b') :
    leftSlopeOnIcc a' b' f t = leftSlopeOnIcc a b f t := by
  obtain ⟨ε, hε, hfa⟩ := hf.exists_left_affine (ha.trans_lt ha') (hb'.trans hb)
  exact leftSlopeOnIcc_eq_of_affine ha' hb' hε fun s hs ↦
    hfa s ⟨(max_le_max_right _ ha).trans hs.1, hs.2⟩

lemma rightSlopeOnIcc_comp_add {a b d t : ℝ} {f : ℝ → ℝ} (hf : IsPiecewiseAffineOnIcc a b f)
    (ha : a ≤ t + d) (hb : t + d < b) :
    rightSlopeOnIcc (a - d) (b - d) (fun s ↦ f (s + d)) t = rightSlopeOnIcc a b f (t + d) := by
  obtain ⟨ε, hε, hfa⟩ := hf.exists_right_affine ha hb
  exact rightSlopeOnIcc_eq_of_affine (by linarith) (by linarith) hε fun s hs ↦ by
    rw [hfa (s + d) ⟨by linarith [hs.1], le_min (by linarith [hs.2.trans (min_le_left _ _)])
      (by linarith [hs.2.trans (min_le_right _ _)])⟩]; ring

lemma leftSlopeOnIcc_comp_add {a b d t : ℝ} {f : ℝ → ℝ} (hf : IsPiecewiseAffineOnIcc a b f)
    (ha : a < t + d) (hb : t + d ≤ b) :
    leftSlopeOnIcc (a - d) (b - d) (fun s ↦ f (s + d)) t = leftSlopeOnIcc a b f (t + d) := by
  obtain ⟨ε, hε, hfa⟩ := hf.exists_left_affine ha hb
  exact leftSlopeOnIcc_eq_of_affine (by linarith) (by linarith) hε fun s hs ↦ by
    rw [hfa (s + d) ⟨max_le (by linarith [(le_max_left _ _).trans hs.1])
      (by linarith [(le_max_right _ _).trans hs.1]), by linarith [hs.2]⟩]; ring

/-- A real function `f : ℝ → ℝ` is *piecewise affine on `[0, +∞)`* if there exists `R ≥ 0` such
that `f` is piecewise affine on `[0, R]` and affine on `[R, +∞)`. -/
def IsPiecewiseAffineOnIci (f : ℝ → ℝ) : Prop :=
  ∃ R : ℝ, 0 ≤ R ∧ IsPiecewiseAffineOnIcc 0 R f ∧ ∃ m c : ℝ, ∀ t ≥ R, f t = m * t + c

lemma isPiecewiseAffineOnIci_def (f : ℝ → ℝ) : IsPiecewiseAffineOnIci f =
    (∃ R : ℝ, 0 ≤ R ∧ IsPiecewiseAffineOnIcc 0 R f ∧ ∃ m c : ℝ, ∀ t ≥ R, f t = m * t + c) := rfl

@[grind =] lemma isPiecewiseAffineOnIci_iff (f : ℝ → ℝ) : IsPiecewiseAffineOnIci f ↔
    ∃ R : ℝ, 0 ≤ R ∧ IsPiecewiseAffineOnIcc 0 R f ∧ ∃ m c : ℝ, ∀ t ≥ R, f t = m * t + c := Iff.rfl

theorem IsPiecewiseAffineOnIci.continuousOn {f : ℝ → ℝ} (hf : IsPiecewiseAffineOnIci f) :
    ContinuousOn f (Set.Ici 0) := by
  obtain ⟨R, hR, hIcc, m, c, htail⟩ := hf
  have hcont_tail : ContinuousOn f (Set.Ici R) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn.congr
      fun t ht ↦ htail t ht
  have hunion : Set.Ici (0 : ℝ) = Set.Icc 0 R ∪ Set.Ici R := by
    ext t; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc]
    exact ⟨fun ht ↦ (le_total t R).imp (fun h ↦ ⟨ht, h⟩) id, fun h ↦ h.elim (·.1) (hR.trans ·)⟩
  rw [hunion]; exact hIcc.1.union_of_isClosed hcont_tail isClosed_Icc isClosed_Ici

theorem IsPiecewiseAffineOnIci.toIcc {f : ℝ → ℝ} (hf : IsPiecewiseAffineOnIci f) (R' : ℝ) :
    IsPiecewiseAffineOnIcc 0 R' f := by
  obtain ⟨R, hR, hIcc, m, c, htail⟩ := hf
  rcases le_or_gt R' R with hle | hgt
  · exact hIcc.mono le_rfl hle
  · rcases eq_or_lt_of_le hR with rfl | hRpos
    · exact (isPiecewiseAffineOnIcc_affine 0 R' m c).congr fun t ht ↦ htail t ht.1
    · exact isPiecewiseAffineOnIcc_of_split ⟨hRpos, hgt⟩ hIcc
        ((isPiecewiseAffineOnIcc_affine R R' m c).congr fun t ht ↦ htail t ht.1)

/-- Exact right-hand slope of `f` on `[0, +∞)` at `t ≥ 0`. -/
noncomputable def rightSlopeOnIci (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  rightSlopeOnIcc 0 (max 1 (t + 1)) f t

lemma rightSlopeOnIci_def (f : ℝ → ℝ) (t : ℝ) :
    rightSlopeOnIci f t = rightSlopeOnIcc 0 (max 1 (t + 1)) f t := rfl

/-- Exact left-hand slope of `f` on `[0, +∞)` at `t > 0`. -/
noncomputable def leftSlopeOnIci (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  leftSlopeOnIcc 0 (max 1 (t + 1)) f t

lemma leftSlopeOnIci_def (f : ℝ → ℝ) (t : ℝ) :
    leftSlopeOnIci f t = leftSlopeOnIcc 0 (max 1 (t + 1)) f t := rfl

lemma rightSlopeOnIci_eq_Icc {f : ℝ → ℝ} (hf : IsPiecewiseAffineOnIci f) {t B : ℝ}
    (ht : 0 ≤ t) (htB : t < B) : rightSlopeOnIci f t = rightSlopeOnIcc 0 B f t := by
  have hIccM := hf.toIcc (max B (max 1 (t + 1)))
  rw [rightSlopeOnIci_def,
    rightSlopeOnIcc_mono hIccM le_rfl (le_max_right B _) ht
      ((by linarith : t < t + 1).trans_le (le_max_right 1 _)),
    rightSlopeOnIcc_mono hIccM le_rfl (le_max_left B _) ht htB]

lemma leftSlopeOnIci_eq_Icc {f : ℝ → ℝ} (hf : IsPiecewiseAffineOnIci f) {t B : ℝ}
    (ht : 0 < t) (htB : t ≤ B) : leftSlopeOnIci f t = leftSlopeOnIcc 0 B f t := by
  have hIccM := hf.toIcc (max B (max 1 (t + 1)))
  rw [leftSlopeOnIci_def,
    leftSlopeOnIcc_mono hIccM le_rfl (le_max_right B _) ht
      ((by linarith : t ≤ t + 1).trans (le_max_right 1 _)),
    leftSlopeOnIcc_mono hIccM le_rfl (le_max_left B _) ht htB]

/-- Terminal (eventual) slope of a piecewise-affine function on `[0, +∞)`. -/
noncomputable def terminalSlope (f : ℝ → ℝ) : ℝ := by
  classical
  exact if h : ∃ m : ℝ, ∃ R c : ℝ, ∀ t ≥ R, f t = m * t + c then Classical.choose h else 0

lemma terminalSlope_def (f : ℝ → ℝ) : terminalSlope f = (by
    classical
    exact if h : ∃ m : ℝ, ∃ R c : ℝ, ∀ t ≥ R, f t = m * t + c then Classical.choose h else 0) := rfl

theorem terminalSlope_eq_of_eventually_affine {f : ℝ → ℝ} {m R c : ℝ}
    (h : ∀ t ≥ R, f t = m * t + c) : terminalSlope f = m := by
  classical
  have hex : ∃ m' : ℝ, ∃ R' c' : ℝ, ∀ t ≥ R', f t = m' * t + c' := ⟨m, R, c, h⟩
  simp only [terminalSlope, hex, ↓reduceDIte]
  obtain ⟨R', c', h'⟩ := Classical.choose_spec hex
  have h1 := (h' (max R R') (le_max_right _ _)).symm.trans (h (max R R') (le_max_left _ _))
  have h2 := (h' (max R R' + 1) (by linarith [le_max_right R R'])).symm.trans
    (h (max R R' + 1) (by linarith [le_max_left R R']))
  linarith

theorem isPiecewiseAffineOnIci_affine (m c : ℝ) : IsPiecewiseAffineOnIci (fun t ↦ m * t + c) :=
  ⟨0, le_rfl, isPiecewiseAffineOnIcc_affine 0 0 m c, m, c, fun _ _ ↦ rfl⟩

theorem isPiecewiseAffineOnIci_const (c : ℝ) : IsPiecewiseAffineOnIci (fun _ ↦ c) := by
  simpa using isPiecewiseAffineOnIci_affine 0 c

theorem IsPiecewiseAffineOnIci.congr {f g : ℝ → ℝ} (hf : IsPiecewiseAffineOnIci f)
    (hfg : ∀ t ≥ 0, g t = f t) : IsPiecewiseAffineOnIci g := by
  obtain ⟨R, hR, hIcc, m, c, htail⟩ := hf
  exact ⟨R, hR, hIcc.congr fun t ht ↦ hfg t ht.1, m, c,
    fun t ht ↦ (hfg t (hR.trans ht)).trans (htail t ht)⟩

theorem IsPiecewiseAffineOnIci.add {f g : ℝ → ℝ}
    (hf : IsPiecewiseAffineOnIci f) (hg : IsPiecewiseAffineOnIci g) :
    IsPiecewiseAffineOnIci (fun t ↦ f t + g t) := by
  have hf' := hf; have hg' := hg
  obtain ⟨Rf, hRf, _, mf, cf, htf⟩ := hf; obtain ⟨Rg, _, _, mg, cg, htg⟩ := hg
  exact ⟨max Rf Rg, hRf.trans (le_max_left _ _), (hf'.toIcc _).add (hg'.toIcc _), mf + mg, cf + cg,
    fun t ht ↦ by
      dsimp only
      rw [htf t ((le_max_left _ _).trans ht), htg t ((le_max_right _ _).trans ht)]; ring⟩

theorem IsPiecewiseAffineOnIci.smul (c : ℝ) {f : ℝ → ℝ} (hf : IsPiecewiseAffineOnIci f) :
    IsPiecewiseAffineOnIci (fun t ↦ c * f t) := by
  obtain ⟨R, hR, hIcc, m, d, htail⟩ := hf
  exact ⟨R, hR, hIcc.smul c, c * m, c * d, fun t ht ↦ by dsimp only; rw [htail t ht]; ring⟩

theorem IsPiecewiseAffineOnIci.neg {f : ℝ → ℝ} (hf : IsPiecewiseAffineOnIci f) :
    IsPiecewiseAffineOnIci (fun t ↦ -f t) := by simpa using hf.smul (-1)

theorem IsPiecewiseAffineOnIci.sub {f g : ℝ → ℝ}
    (hf : IsPiecewiseAffineOnIci f) (hg : IsPiecewiseAffineOnIci g) :
    IsPiecewiseAffineOnIci (fun t ↦ f t - g t) := by simpa [sub_eq_add_neg] using hf.add hg.neg

theorem IsPiecewiseAffineOnIci.posPart {f : ℝ → ℝ} (hf : IsPiecewiseAffineOnIci f) :
    IsPiecewiseAffineOnIci (fun t ↦ max (f t) 0) := by
  have hf' := hf
  obtain ⟨R, hR, _, m, c, htail⟩ := hf
  by_cases hm : m = 0
  · refine ⟨R, hR, (hf'.toIcc R).posPart, 0, max c 0, fun t ht ↦ ?_⟩
    dsimp only; rw [htail t ht, hm]; simp
  · let R' := max R (max 0 (-c / m + 1))
    have hR'0 : 0 ≤ R' := (le_max_left 0 _).trans (le_max_right R _)
    rcases lt_or_gt_of_ne hm with hmneg | hmpos
    · refine ⟨R', hR'0, (hf'.toIcc R').posPart, 0, 0, fun t ht ↦ ?_⟩
      dsimp only; rw [htail t ((le_max_left R _).trans ht), zero_mul, zero_add, max_eq_right]
      have hlt : -c / m < t := by
        linarith [(le_max_right 0 (-c / m + 1)).trans ((le_max_right R _).trans ht)]
      have hmul := mul_lt_mul_of_neg_left hlt hmneg
      rw [mul_div_cancel₀ _ hm] at hmul; linarith
    · refine ⟨R', hR'0, (hf'.toIcc R').posPart, m, c, fun t ht ↦ ?_⟩
      dsimp only; rw [htail t ((le_max_left R _).trans ht), max_eq_left]
      have hlt : -c / m < t := by
        linarith [(le_max_right 0 (-c / m + 1)).trans ((le_max_right R _).trans ht)]
      have hmul := mul_lt_mul_of_pos_left hlt hmpos
      rw [mul_div_cancel₀ _ hm] at hmul; linarith

theorem IsPiecewiseAffineOnIci.max {f g : ℝ → ℝ}
    (hf : IsPiecewiseAffineOnIci f) (hg : IsPiecewiseAffineOnIci g) :
    IsPiecewiseAffineOnIci (fun t ↦ max (f t) (g t)) :=
  (hg.add (hf.sub hg).posPart).congr fun t _ ↦ by
    rcases le_total (f t) (g t) with h | h
    · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h), add_zero]
    · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h), add_sub_cancel]

theorem IsPiecewiseAffineOnIci.min {f g : ℝ → ℝ}
    (hf : IsPiecewiseAffineOnIci f) (hg : IsPiecewiseAffineOnIci g) :
    IsPiecewiseAffineOnIci (fun t ↦ min (f t) (g t)) :=
  (hf.neg.max hg.neg).neg.congr fun t _ ↦ by
    rcases le_total (f t) (g t) with h | h
    · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
    · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]

theorem rightSlopeOnIci_add {f g : ℝ → ℝ} (hf : IsPiecewiseAffineOnIci f)
    (hg : IsPiecewiseAffineOnIci g) {t : ℝ} (ht : 0 ≤ t) :
    rightSlopeOnIci (fun s ↦ f s + g s) t = rightSlopeOnIci f t + rightSlopeOnIci g t :=
  rightSlopeOnIcc_add (hf.toIcc _) (hg.toIcc _) ht
    ((by linarith : t < t + 1).trans_le (le_max_right 1 _))

theorem leftSlopeOnIci_add {f g : ℝ → ℝ} (hf : IsPiecewiseAffineOnIci f)
    (hg : IsPiecewiseAffineOnIci g) {t : ℝ} (ht : 0 < t) :
    leftSlopeOnIci (fun s ↦ f s + g s) t = leftSlopeOnIci f t + leftSlopeOnIci g t :=
  leftSlopeOnIcc_add (hf.toIcc _) (hg.toIcc _) ht
    ((by linarith : t ≤ t + 1).trans (le_max_right 1 _))

theorem rightSlopeOnIci_smul (c : ℝ) {f : ℝ → ℝ} (hf : IsPiecewiseAffineOnIci f)
    {t : ℝ} (ht : 0 ≤ t) : rightSlopeOnIci (fun s ↦ c * f s) t = c * rightSlopeOnIci f t :=
  rightSlopeOnIcc_smul c (hf.toIcc _) ht ((by linarith : t < t + 1).trans_le (le_max_right 1 _))

theorem leftSlopeOnIci_smul (c : ℝ) {f : ℝ → ℝ} (hf : IsPiecewiseAffineOnIci f)
    {t : ℝ} (ht : 0 < t) : leftSlopeOnIci (fun s ↦ c * f s) t = c * leftSlopeOnIci f t :=
  leftSlopeOnIcc_smul c (hf.toIcc _) ht ((by linarith : t ≤ t + 1).trans (le_max_right 1 _))

@[simp] lemma rightSlopeOnIci_const (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    rightSlopeOnIci (fun _ ↦ c) t = 0 :=
  rightSlopeOnIcc_const c ht ((by linarith : t < t + 1).trans_le (le_max_right 1 _))

@[simp] lemma leftSlopeOnIci_const (c : ℝ) {t : ℝ} (ht : 0 < t) :
    leftSlopeOnIci (fun _ ↦ c) t = 0 :=
  leftSlopeOnIcc_const c ht ((by linarith : t ≤ t + 1).trans (le_max_right 1 _))

/-- For a piecewise-affine function on `[0, +∞)`, only finitely many `t > 0` have a slope break. -/
theorem IsPiecewiseAffineOnIci.finite_slopeBreaks {f : ℝ → ℝ} (hf : IsPiecewiseAffineOnIci f) :
    Set.Finite {t : ℝ | 0 < t ∧ rightSlopeOnIci f t ≠ leftSlopeOnIci f t} := by
  classical
  have hf' := hf; obtain ⟨R, hR, ⟨_, S, _, hS⟩, m, c, htail⟩ := hf
  refine (insert R S).finite_toSet.subset fun t ⟨ht0, hne⟩ ↦ ?_
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe]
  by_cases htR : t = R
  · exact Or.inl htR
  · right; rcases lt_or_gt_of_ne htR with hlt | hgt
    · by_contra htS
      rw [rightSlopeOnIci_eq_Icc hf' ht0.le hlt, leftSlopeOnIci_eq_Icc hf' ht0 hlt.le] at hne
      exact hne (IsPiecewiseAffineOnIcc.rightSlope_eq_leftSlope_of_notMem hS ⟨ht0, hlt⟩ htS)
    · exfalso
      have h1 : rightSlopeOnIci f t = m :=
        rightSlopeOnIcc_eq_of_eq_mul_add hR (le_max_right 1 (t + 1)) hgt.le (by linarith)
          fun s hs ↦ htail s hs.1
      have h2 : leftSlopeOnIci f t = m :=
        leftSlopeOnIcc_eq_of_eq_mul_add hR (le_max_right 1 (t + 1)) hgt (by linarith)
          fun s hs ↦ htail s hs.1
      exact hne (h1.trans h2.symm)

/-- One-dimensional integration by parts for piecewise-affine `f, g` on `[a, b]` (`a < b`):
there exists a finite interior breakpoint set `S ⊆ (a, b)` containing all slope breaks of `f`
such that the boundary and jump sum equals `-∫_a^b f'_+(t) g'_+(t) dt`. -/
theorem oneDim_pa_ibp {a b : ℝ} {f g : ℝ → ℝ} (hab : a < b)
    (hf : IsPiecewiseAffineOnIcc a b f) (hg : IsPiecewiseAffineOnIcc a b g) :
    ∃ (S : Finset ℝ), (↑S : Set ℝ) ⊆ Set.Ioo a b ∧
      (∀ t ∈ Set.Ioo a b, t ∉ S → rightSlopeOnIcc a b f t = leftSlopeOnIcc a b f t) ∧
      (rightSlopeOnIcc a b f a * g a - leftSlopeOnIcc a b f b * g b +
        ∑ t ∈ S, (rightSlopeOnIcc a b f t - leftSlopeOnIcc a b f t) * g t =
        -(∫ t in a..b, rightSlopeOnIcc a b f t * rightSlopeOnIcc a b g t)) := by
  classical
  obtain ⟨_, Sf, hSfsub, hSf⟩ := hf; obtain ⟨_, Sg, hSgsub, hSg⟩ := hg
  let S : Finset ℝ := Sf ∪ Sg
  have hSsub : (↑S : Set ℝ) ⊆ Set.Ioo a b :=
    Finset.coe_union Sf Sg ▸ Set.union_subset hSfsub hSgsub
  obtain ⟨n, p, hp_mono, hp0, hplast, hprange, hdisj⟩ := exists_partition_of_finset hab S hSsub
  have hseg : ∀ i : Fin n, ∃ mf cf mg cg : ℝ,
      (∀ t ∈ Set.Icc (p i.castSucc) (p i.succ), f t = mf * t + cf) ∧
      (∀ t ∈ Set.Icc (p i.castSucc) (p i.succ), g t = mg * t + cg) := fun i ↦ by
    have hd := hdisj i
    rw [Finset.coe_union, Set.disjoint_union_left] at hd
    have h0i : a ≤ p i.castSucc := hp0 ▸ hp_mono.monotone (Fin.zero_le _)
    have hil : p i.succ ≤ b := hplast ▸ hp_mono.monotone (Fin.le_last _)
    obtain ⟨mf, cf, hmf⟩ := hSf _ _ h0i (hp_mono i.castSucc_lt_succ) hil hd.1
    obtain ⟨mg, cg, hmg⟩ := hSg _ _ h0i (hp_mono i.castSucc_lt_succ) hil hd.2
    exact ⟨mf, cf, mg, cg, hmf, hmg⟩
  have hint_seg : ∀ i : Fin n,
      (∫ t in p i.castSucc..p i.succ, rightSlopeOnIcc a b f t * rightSlopeOnIcc a b g t) =
        rightSlopeOnIcc a b f (p i.castSucc) * (g (p i.succ) - g (p i.castSucc)) ∧
      leftSlopeOnIcc a b f (p i.succ) = rightSlopeOnIcc a b f (p i.castSucc) := fun i ↦ by
    obtain ⟨mf, cf, mg, cg, hmf, hmg⟩ := hseg i
    have h0i : a ≤ p i.castSucc := hp0 ▸ hp_mono.monotone (Fin.zero_le _)
    have hil : p i.succ ≤ b := hplast ▸ hp_mono.monotone (Fin.le_last _)
    have hlt : p i.castSucc < p i.succ := hp_mono i.castSucc_lt_succ
    have hrf : rightSlopeOnIcc a b f (p i.castSucc) = mf :=
      rightSlopeOnIcc_eq_of_eq_mul_add h0i hil le_rfl hlt hmf
    have hlf : leftSlopeOnIcc a b f (p i.succ) = mf :=
      leftSlopeOnIcc_eq_of_eq_mul_add h0i hil hlt le_rfl hmf
    have hcongr : ∀ t ∈ Set.Ioo (p i.castSucc) (p i.succ),
        rightSlopeOnIcc a b f t * rightSlopeOnIcc a b g t = mf * mg := fun t ht ↦ by
      rw [rightSlopeOnIcc_eq_of_eq_mul_add h0i hil ht.1.le ht.2 hmf,
        rightSlopeOnIcc_eq_of_eq_mul_add h0i hil ht.1.le ht.2 hmg]
    have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc (p i.castSucc) (p i.succ) →
        rightSlopeOnIcc a b f t * rightSlopeOnIcc a b g t = mf * mg := by
      have hne : ∀ᵐ t ∂MeasureTheory.volume, t ≠ p i.succ := by
        rw [MeasureTheory.ae_iff]; simp
      filter_upwards [hne] with t htn htI
      rw [Set.uIoc_of_le hlt.le] at htI
      exact hcongr t ⟨htI.1, lt_of_le_of_ne htI.2 htn⟩
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul,
      hrf, hlf, hmg (p i.succ) ⟨hlt.le, le_rfl⟩, hmg (p i.castSucc) ⟨le_rfl, hlt.le⟩]
    exact ⟨by ring, rfl⟩
  have hint_int : ∀ i : Fin n,
      IntervalIntegrable (fun t ↦ rightSlopeOnIcc a b f t * rightSlopeOnIcc a b g t)
        MeasureTheory.volume (p i.castSucc) (p i.succ) := fun i ↦ by
    obtain ⟨mf, cf, mg, cg, hmf, hmg⟩ := hseg i
    have h0i : a ≤ p i.castSucc := hp0 ▸ hp_mono.monotone (Fin.zero_le _)
    have hil : p i.succ ≤ b := hplast ▸ hp_mono.monotone (Fin.le_last _)
    have hlt : p i.castSucc < p i.succ := hp_mono i.castSucc_lt_succ
    refine (intervalIntegrable_const (c := mf * mg)).congr_ae ?_
    have hne : ∀ᵐ t ∂MeasureTheory.volume, t ≠ p i.succ := by rw [MeasureTheory.ae_iff]; simp
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc,
      MeasureTheory.ae_restrict_of_ae hne] with t htI htn
    rw [Set.uIoc_of_le hlt.le] at htI
    symm
    rw [rightSlopeOnIcc_eq_of_eq_mul_add h0i hil htI.1.le (lt_of_le_of_ne htI.2 htn) hmf,
      rightSlopeOnIcc_eq_of_eq_mul_add h0i hil htI.1.le (lt_of_le_of_ne htI.2 htn) hmg]
  let q : ℕ → ℝ := fun k ↦ if h : k ≤ n then p ⟨k, Nat.lt_succ_of_le h⟩ else b
  have hsum_int :
      ∑ i : Fin n, ∫ t in p i.castSucc..p i.succ,
          rightSlopeOnIcc a b f t * rightSlopeOnIcc a b g t =
        ∫ t in a..b, rightSlopeOnIcc a b f t * rightSlopeOnIcc a b g t := by
    have hq := intervalIntegral.sum_integral_adjacent_intervals (a := q) (n := n)
      (f := fun t ↦ rightSlopeOnIcc a b f t * rightSlopeOnIcc a b g t)
      fun k hk ↦ by
        have hk1 : k ≤ n := hk.le; have hk2 : k + 1 ≤ n := hk
        simpa [q, hk1, hk2] using hint_int ⟨k, hk⟩
    have hq0 : q 0 = a := by simp [q, hp0]
    have hqn : q n = b := by
      simp [q, show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl, hplast]
    rw [hq0, hqn] at hq
    rw [← hq, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : i.val ≤ n := i.isLt.le; have h2 : i.val + 1 ≤ n := i.isLt
    simp only [q, h1, h2, ↓reduceDIte]; rfl
  have htele :
      rightSlopeOnIcc a b f a * g a - leftSlopeOnIcc a b f b * g b +
        ∑ t ∈ S, (rightSlopeOnIcc a b f t - leftSlopeOnIcc a b f t) * g t =
        -(∑ i : Fin n,
          rightSlopeOnIcc a b f (p i.castSucc) * (g (p i.succ) - g (p i.castSucc))) := by
    have hS_eq : ∑ t ∈ S, (rightSlopeOnIcc a b f t - leftSlopeOnIcc a b f t) * g t =
        ∑ j ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun j ↦ j ≠ 0 ∧ j ≠ Fin.last n),
          (rightSlopeOnIcc a b f (p j) - leftSlopeOnIcc a b f (p j)) * g (p j) := by
      refine (Finset.sum_bij (fun j _ ↦ p j) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
      · intro j hj
        obtain ⟨_, hj0, hjl⟩ := Finset.mem_filter.mp hj
        have hmem : p j ∈ (↑(insert a (insert b S)) : Set ℝ) := hprange ▸ ⟨j, rfl⟩
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hmem
        rcases hmem with hpa | hpb | hpS
        · exact absurd (hp_mono.injective (hpa.trans hp0.symm)) hj0
        · exact absurd (hp_mono.injective (hpb.trans hplast.symm)) hjl
        · exact hpS
      · intro j₁ _ j₂ _ h; exact hp_mono.injective h
      · intro x hxS
        have hxmem : x ∈ Set.range p := by
          rw [hprange]
          exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxS))
        obtain ⟨j, rfl⟩ := hxmem
        have hxoo := hSsub (Finset.mem_coe.mpr hxS)
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h0 ↦ by linarith [h0 ▸ hp0, hxoo.1],
          fun hl ↦ by linarith [hl ▸ hplast, hxoo.2]⟩, rfl⟩
    rw [hS_eq]
    have hsum_R : ∑ i : Fin n, rightSlopeOnIcc a b f (p i.castSucc) * g (p i.castSucc) =
        rightSlopeOnIcc a b f a * g a +
        ∑ j ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun j ↦ j ≠ 0 ∧ j ≠ Fin.last n),
          rightSlopeOnIcc a b f (p j) * g (p j) := by
      have hbij : ∑ i : Fin n, rightSlopeOnIcc a b f (p i.castSucc) * g (p i.castSucc) =
          ∑ j ∈ (Finset.univ : Finset (Fin (n + 1))).erase (Fin.last n),
            rightSlopeOnIcc a b f (p j) * g (p j) :=
        Finset.sum_bij (fun i _ ↦ i.castSucc)
          (fun i _ ↦ Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Fin.castSucc_injective n h)
          (fun j hj ↦ ⟨⟨j.val, lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
            (fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h))⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)
      have hsub : (Finset.univ.filter fun j : Fin (n + 1) ↦ j ≠ 0 ∧ j ≠ Fin.last n) =
          (Finset.univ.erase (Fin.last n)).erase 0 := by ext j; simp [and_comm]
      have h0mem : (0 : Fin (n + 1)) ∈ (Finset.univ : Finset (Fin (n + 1))).erase (Fin.last n) :=
        Finset.mem_erase.mpr ⟨by
          intro h; have := congrArg p h; rw [hp0, hplast] at this; linarith, Finset.mem_univ 0⟩
      rw [hbij, hsub, ← Finset.add_sum_erase _ _ h0mem, hp0]
    have hsum_L : ∑ i : Fin n, rightSlopeOnIcc a b f (p i.castSucc) * g (p i.succ) =
        leftSlopeOnIcc a b f b * g b +
        ∑ j ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun j ↦ j ≠ 0 ∧ j ≠ Fin.last n),
          leftSlopeOnIcc a b f (p j) * g (p j) := by
      have hrew : ∑ i : Fin n, rightSlopeOnIcc a b f (p i.castSucc) * g (p i.succ) =
          ∑ i : Fin n, leftSlopeOnIcc a b f (p i.succ) * g (p i.succ) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [(hint_seg i).2]
      have hbij : ∑ i : Fin n, leftSlopeOnIcc a b f (p i.succ) * g (p i.succ) =
          ∑ j ∈ (Finset.univ : Finset (Fin (n + 1))).erase 0,
            leftSlopeOnIcc a b f (p j) * g (p j) :=
        Finset.sum_bij (fun i _ ↦ i.succ)
          (fun i _ ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Fin.succ_injective n h)
          (fun j hj ↦ by
            have hj0 : 0 < j.val :=
                Nat.pos_of_ne_zero fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
            exact ⟨⟨j.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩)
          (fun _ _ ↦ rfl)
      have hsub : (Finset.univ.filter fun j : Fin (n + 1) ↦ j ≠ 0 ∧ j ≠ Fin.last n) =
          (Finset.univ.erase 0).erase (Fin.last n) := by ext j; simp [and_comm]
      have hlmem : Fin.last n ∈ (Finset.univ : Finset (Fin (n + 1))).erase 0 :=
        Finset.mem_erase.mpr ⟨by
          intro h; have := congrArg p h; rw [hp0, hplast] at this; linarith, Finset.mem_univ _⟩
      rw [hrew, hbij, hsub, ← Finset.add_sum_erase _ _ hlmem, hplast]
    have hexpand :
        ∑ i : Fin n, rightSlopeOnIcc a b f (p i.castSucc) * (g (p i.succ) - g (p i.castSucc)) =
          (∑ i : Fin n, rightSlopeOnIcc a b f (p i.castSucc) * g (p i.succ)) -
          (∑ i : Fin n, rightSlopeOnIcc a b f (p i.castSucc) * g (p i.castSucc)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdiff :
        ∑ j ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun j ↦ j ≠ 0 ∧ j ≠ Fin.last n),
            (rightSlopeOnIcc a b f (p j) - leftSlopeOnIcc a b f (p j)) * g (p j) =
          (∑ j ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun j ↦ j ≠ 0 ∧ j ≠ Fin.last n),
            rightSlopeOnIcc a b f (p j) * g (p j)) -
          (∑ j ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun j ↦ j ≠ 0 ∧ j ≠ Fin.last n),
            leftSlopeOnIcc a b f (p j) * g (p j)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexpand, hsum_L, hsum_R, hdiff]; ring
  refine ⟨S, hSsub, fun t ht htS ↦
    IsPiecewiseAffineOnIcc.rightSlope_eq_leftSlope_of_notMem hSf ht
      (fun htSf ↦ htS (Finset.mem_union_left _ htSf)), ?_⟩
  rw [htele, ← hsum_int]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (hint_seg i).1.symm

/-- A piecewise-affine function on `[a, b]` (`a < b`) whose squared right-slope integral vanishes
is constant on `[a, b]`. -/
theorem IsPiecewiseAffineOnIcc.eq_const_of_integral_sq_eq_zero {a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : IsPiecewiseAffineOnIcc a b f)
    (hint : ∫ t in a..b, rightSlopeOnIcc a b f t * rightSlopeOnIcc a b f t = 0) :
    ∀ t ∈ Set.Icc a b, f t = f a := by
  classical
  obtain ⟨_, S, hSsub, hS⟩ := hf
  obtain ⟨n, p, hp_mono, hp0, hplast, _, hdisj⟩ := exists_partition_of_finset hab S hSsub
  have hseg : ∀ i : Fin n, ∃ m c : ℝ,
      ∀ t ∈ Set.Icc (p i.castSucc) (p i.succ), f t = m * t + c := fun i ↦
    hS _ _ (hp0 ▸ hp_mono.monotone (Fin.zero_le _)) (hp_mono i.castSucc_lt_succ)
      (hplast ▸ hp_mono.monotone (Fin.le_last _)) (hdisj i)
  have hint_int : ∀ i : Fin n,
      IntervalIntegrable (fun t ↦ rightSlopeOnIcc a b f t * rightSlopeOnIcc a b f t)
        MeasureTheory.volume (p i.castSucc) (p i.succ) := fun i ↦ by
    obtain ⟨m, c, hm⟩ := hseg i
    have h0i : a ≤ p i.castSucc := hp0 ▸ hp_mono.monotone (Fin.zero_le _)
    have hil : p i.succ ≤ b := hplast ▸ hp_mono.monotone (Fin.le_last _)
    have hlt : p i.castSucc < p i.succ := hp_mono i.castSucc_lt_succ
    refine (intervalIntegrable_const (c := m * m)).congr_ae ?_
    have hne : ∀ᵐ t ∂MeasureTheory.volume, t ≠ p i.succ := by rw [MeasureTheory.ae_iff]; simp
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc,
      MeasureTheory.ae_restrict_of_ae hne] with t htI htn
    rw [Set.uIoc_of_le hlt.le] at htI
    symm
    rw [rightSlopeOnIcc_eq_of_eq_mul_add h0i hil htI.1.le (lt_of_le_of_ne htI.2 htn) hm]
  let q : ℕ → ℝ := fun k ↦ if h : k ≤ n then p ⟨k, Nat.lt_succ_of_le h⟩ else b
  have hsum_zero : ∑ i : Fin n, ∫ t in p i.castSucc..p i.succ,
      rightSlopeOnIcc a b f t * rightSlopeOnIcc a b f t = 0 := by
    have hq := intervalIntegral.sum_integral_adjacent_intervals (a := q) (n := n)
      (f := fun t ↦ rightSlopeOnIcc a b f t * rightSlopeOnIcc a b f t)
      fun k hk ↦ by
        have hk1 : k ≤ n := hk.le; have hk2 : k + 1 ≤ n := hk
        simpa [q, hk1, hk2] using hint_int ⟨k, hk⟩
    have hq0 : q 0 = a := by simp [q, hp0]
    have hqn : q n = b := by
      simp [q, show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl, hplast]
    rw [hq0, hqn, hint] at hq
    rw [← hq, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : i.val ≤ n := i.isLt.le; have h2 : i.val + 1 ≤ n := i.isLt
    simp only [q, h1, h2, ↓reduceDIte]; rfl
  have hseg_const : ∀ i : Fin n, ∀ t ∈ Set.Icc (p i.castSucc) (p i.succ),
      f t = f (p i.castSucc) := fun i ↦ by
    obtain ⟨m, c, hm⟩ := hseg i
    have h0i : a ≤ p i.castSucc := hp0 ▸ hp_mono.monotone (Fin.zero_le _)
    have hil : p i.succ ≤ b := hplast ▸ hp_mono.monotone (Fin.le_last _)
    have hlt : p i.castSucc < p i.succ := hp_mono i.castSucc_lt_succ
    have hi0 : ∫ t in p i.castSucc..p i.succ,
        rightSlopeOnIcc a b f t * rightSlopeOnIcc a b f t = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        intervalIntegral.integral_nonneg (hp_mono j.castSucc_lt_succ).le
          fun _ _ ↦ mul_self_nonneg _).mp hsum_zero i (Finset.mem_univ i)
    have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc (p i.castSucc) (p i.succ) →
        rightSlopeOnIcc a b f t * rightSlopeOnIcc a b f t = m * m := by
      have hne : ∀ᵐ t ∂MeasureTheory.volume, t ≠ p i.succ := by rw [MeasureTheory.ae_iff]; simp
      filter_upwards [hne] with t htn htI
      rw [Set.uIoc_of_le hlt.le] at htI
      rw [rightSlopeOnIcc_eq_of_eq_mul_add h0i hil htI.1.le (lt_of_le_of_ne htI.2 htn) hm]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul] at hi0
    have hm0 : m = 0 := by
      have hmm : m * m = 0 := (mul_eq_zero.mp hi0).resolve_left (sub_pos.mpr hlt).ne'
      exact mul_self_eq_zero.mp hmm
    intro t ht
    rw [hm t ht, hm (p i.castSucc) ⟨le_rfl, hlt.le⟩, hm0]; ring
  have hind : ∀ (k : ℕ) (hk : k ≤ n), ∀ t ∈ Set.Icc a (p ⟨k, Nat.lt_succ_of_le hk⟩), f t = f a := by
    intro k hk
    induction k with
    | zero =>
      intro t ht
      rw [le_antisymm (ht.2.trans_eq hp0) ht.1]
    | succ k ih =>
      let i : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
      intro t ht
      rcases le_total t (p i.castSucc) with hle | hge
      · exact ih i.isLt.le t ⟨ht.1, hle⟩
      · exact (hseg_const i t ⟨hge, ht.2⟩).trans
          (ih i.isLt.le (p i.castSucc) ⟨hp0 ▸ hp_mono.monotone (Fin.zero_le _), le_rfl⟩)
  intro t ht
  exact hind n le_rfl t (hplast.symm ▸ ht)

end OneDimPiecewiseAffine

/-! ### 2. Piecewise-Affine and Piecewise Integral-Affine Functions on Metric Multigraphs -/

section MetricGraphPiecewiseAffine

variable {V BEdge Ray : Type*}

/-- A real function `F : G.Point → ℝ` is *piecewise affine* if its restriction along every bounded
edge `e` is piecewise affine on `[0, G.edgeLen e]` and its restriction along every ray `r` is
piecewise affine on `[0, +∞)`. -/
def IsPiecewiseAffine (G : MetricGraph V BEdge Ray) (F : G.Point → ℝ) : Prop :=
  (∀ e : BEdge, IsPiecewiseAffineOnIcc 0 (G.edgeLen e) (fun t ↦ F (G.edgeMap e t))) ∧
    (∀ r : Ray, IsPiecewiseAffineOnIci (fun t ↦ F (G.rayMap r t)))

lemma isPiecewiseAffine_def (G : MetricGraph V BEdge Ray) (F : G.Point → ℝ) :
    G.IsPiecewiseAffine F =
      ((∀ e : BEdge, IsPiecewiseAffineOnIcc 0 (G.edgeLen e) (fun t ↦ F (G.edgeMap e t))) ∧
        (∀ r : Ray, IsPiecewiseAffineOnIci (fun t ↦ F (G.rayMap r t)))) := rfl

@[grind =] lemma isPiecewiseAffine_iff (G : MetricGraph V BEdge Ray) (F : G.Point → ℝ) :
    G.IsPiecewiseAffine F ↔
      (∀ e : BEdge, IsPiecewiseAffineOnIcc 0 (G.edgeLen e) (fun t ↦ F (G.edgeMap e t))) ∧
        (∀ r : Ray, IsPiecewiseAffineOnIci (fun t ↦ F (G.rayMap r t))) := Iff.rfl

/-- A real function `F : G.Point → ℝ` is *piecewise integral-affine* if it is piecewise affine and
all its right-hand slopes along bounded edges and rays are integers. -/
def IsPiecewiseIntegralAffine (G : MetricGraph V BEdge Ray) (F : G.Point → ℝ) : Prop :=
  G.IsPiecewiseAffine F ∧
    (∀ e : BEdge, ∀ t ∈ Set.Ico 0 (G.edgeLen e),
      rightSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ F (G.edgeMap e s)) t ∈ Set.range ((↑) : ℤ → ℝ)) ∧
    (∀ r : Ray, ∀ t ≥ 0, rightSlopeOnIci (fun s ↦ F (G.rayMap r s)) t ∈ Set.range ((↑) : ℤ → ℝ))

lemma isPiecewiseIntegralAffine_def (G : MetricGraph V BEdge Ray) (F : G.Point → ℝ) :
    G.IsPiecewiseIntegralAffine F = (G.IsPiecewiseAffine F ∧
      (∀ e : BEdge, ∀ t ∈ Set.Ico 0 (G.edgeLen e),
        rightSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ F (G.edgeMap e s)) t ∈ Set.range ((↑) : ℤ → ℝ)) ∧
      (∀ r : Ray, ∀ t ≥ 0,
        rightSlopeOnIci (fun s ↦ F (G.rayMap r s)) t ∈ Set.range ((↑) : ℤ → ℝ))) := rfl

@[grind =] lemma isPiecewiseIntegralAffine_iff (G : MetricGraph V BEdge Ray) (F : G.Point → ℝ) :
    G.IsPiecewiseIntegralAffine F ↔ G.IsPiecewiseAffine F ∧
      (∀ e : BEdge, ∀ t ∈ Set.Ico 0 (G.edgeLen e),
        rightSlopeOnIcc 0 (G.edgeLen e) (fun s ↦ F (G.edgeMap e s)) t ∈ Set.range ((↑) : ℤ → ℝ)) ∧
      (∀ r : Ray, ∀ t ≥ 0,
        rightSlopeOnIci (fun s ↦ F (G.rayMap r s)) t ∈ Set.range ((↑) : ℤ → ℝ)) := Iff.rfl

section PAClosure
variable {G : MetricGraph V BEdge Ray}

theorem IsPiecewiseIntegralAffine.isPiecewiseAffine {F : G.Point → ℝ}
    (hF : G.IsPiecewiseIntegralAffine F) : G.IsPiecewiseAffine F := hF.1

theorem isPiecewiseAffine_const (G : MetricGraph V BEdge Ray) (c : ℝ) :
    G.IsPiecewiseAffine (fun _ ↦ c) :=
  ⟨fun e ↦ isPiecewiseAffineOnIcc_const 0 (G.edgeLen e) c, fun _ ↦ isPiecewiseAffineOnIci_const c⟩

theorem IsPiecewiseAffine.add {F H : G.Point → ℝ} (hF : G.IsPiecewiseAffine F)
    (hH : G.IsPiecewiseAffine H) : G.IsPiecewiseAffine (fun x ↦ F x + H x) :=
  ⟨fun e ↦ (hF.1 e).add (hH.1 e), fun r ↦ (hF.2 r).add (hH.2 r)⟩

theorem IsPiecewiseAffine.smul (c : ℝ) {F : G.Point → ℝ} (hF : G.IsPiecewiseAffine F) :
    G.IsPiecewiseAffine (fun x ↦ c * F x) := ⟨fun e ↦ (hF.1 e).smul c, fun r ↦ (hF.2 r).smul c⟩

theorem IsPiecewiseAffine.neg {F : G.Point → ℝ} (hF : G.IsPiecewiseAffine F) :
    G.IsPiecewiseAffine (fun x ↦ -F x) := ⟨fun e ↦ (hF.1 e).neg, fun r ↦ (hF.2 r).neg⟩

theorem IsPiecewiseAffine.sub {F H : G.Point → ℝ} (hF : G.IsPiecewiseAffine F)
    (hH : G.IsPiecewiseAffine H) : G.IsPiecewiseAffine (fun x ↦ F x - H x) :=
  ⟨fun e ↦ (hF.1 e).sub (hH.1 e), fun r ↦ (hF.2 r).sub (hH.2 r)⟩

theorem IsPiecewiseAffine.max {F H : G.Point → ℝ} (hF : G.IsPiecewiseAffine F)
    (hH : G.IsPiecewiseAffine H) : G.IsPiecewiseAffine (fun x ↦ max (F x) (H x)) :=
  ⟨fun e ↦ (hF.1 e).max (hH.1 e), fun r ↦ (hF.2 r).max (hH.2 r)⟩

theorem IsPiecewiseAffine.min {F H : G.Point → ℝ} (hF : G.IsPiecewiseAffine F)
    (hH : G.IsPiecewiseAffine H) : G.IsPiecewiseAffine (fun x ↦ min (F x) (H x)) :=
  ⟨fun e ↦ (hF.1 e).min (hH.1 e), fun r ↦ (hF.2 r).min (hH.2 r)⟩

theorem isPiecewiseIntegralAffine_zero (G : MetricGraph V BEdge Ray) :
    G.IsPiecewiseIntegralAffine (fun _ ↦ 0) :=
  ⟨isPiecewiseAffine_const G 0,
    fun e t ht ↦ ⟨0, by simp [rightSlopeOnIcc_const 0 ht.1 ht.2]⟩,
    fun r t ht ↦ ⟨0, by simp [rightSlopeOnIci_const 0 ht]⟩⟩

theorem IsPiecewiseIntegralAffine.add {F H : G.Point → ℝ}
    (hF : G.IsPiecewiseIntegralAffine F) (hH : G.IsPiecewiseIntegralAffine H) :
    G.IsPiecewiseIntegralAffine (fun x ↦ F x + H x) := by
  refine ⟨hF.1.add hH.1, fun e t ht ↦ ?_, fun r t ht ↦ ?_⟩
  · obtain ⟨kf, hkf⟩ := hF.2.1 e t ht; obtain ⟨kh, hkh⟩ := hH.2.1 e t ht
    exact ⟨kf + kh, by
      rw [rightSlopeOnIcc_add (hF.1.1 e) (hH.1.1 e) ht.1 ht.2, ← hkf, ← hkh, Int.cast_add]⟩
  · obtain ⟨kf, hkf⟩ := hF.2.2 r t ht; obtain ⟨kh, hkh⟩ := hH.2.2 r t ht
    exact ⟨kf + kh, by
      rw [rightSlopeOnIci_add (hF.1.2 r) (hH.1.2 r) ht, ← hkf, ← hkh, Int.cast_add]⟩

theorem IsPiecewiseIntegralAffine.zsmul (k : ℤ) {F : G.Point → ℝ}
    (hF : G.IsPiecewiseIntegralAffine F) : G.IsPiecewiseIntegralAffine (fun x ↦ (k : ℝ) * F x) := by
  refine ⟨hF.1.smul (k : ℝ), fun e t ht ↦ ?_, fun r t ht ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hF.2.1 e t ht
    exact ⟨k * m, by rw [rightSlopeOnIcc_smul (k : ℝ) (hF.1.1 e) ht.1 ht.2, ← hm, Int.cast_mul]⟩
  · obtain ⟨m, hm⟩ := hF.2.2 r t ht
    exact ⟨k * m, by rw [rightSlopeOnIci_smul (k : ℝ) (hF.1.2 r) ht, ← hm, Int.cast_mul]⟩

theorem IsPiecewiseIntegralAffine.neg {F : G.Point → ℝ} (hF : G.IsPiecewiseIntegralAffine F) :
    G.IsPiecewiseIntegralAffine (fun x ↦ -F x) := by simpa using hF.zsmul (-1)

theorem IsPiecewiseIntegralAffine.sub {F H : G.Point → ℝ}
    (hF : G.IsPiecewiseIntegralAffine F) (hH : G.IsPiecewiseIntegralAffine H) :
    G.IsPiecewiseIntegralAffine (fun x ↦ F x - H x) := by
  simpa [sub_eq_add_neg] using hF.add hH.neg

private lemma exists_lipschitz_on_Icc {a b : ℝ} {f : ℝ → ℝ} (hf : IsPiecewiseAffineOnIcc a b f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, |f t - f s| ≤ K * |t - s| := by
  classical
  by_cases hab : a < b
  · obtain ⟨_, S, hSsub, hS⟩ := hf
    obtain ⟨n, p, hp_mono, hp0, hplast, _, hdisj⟩ := exists_partition_of_finset hab S hSsub
    have hseg : ∀ i : Fin n, ∃ m : ℝ, 0 ≤ m ∧ ∀ s ∈ Set.Icc (p i.castSucc) (p i.succ),
        ∀ t ∈ Set.Icc (p i.castSucc) (p i.succ), |f t - f s| ≤ m * |t - s| := fun i ↦ by
      obtain ⟨m, c, hmc⟩ := hS (p i.castSucc) (p i.succ)
        (hp0 ▸ hp_mono.monotone (Fin.zero_le _)) (hp_mono i.castSucc_lt_succ)
        (hplast ▸ hp_mono.monotone (Fin.le_last _)) (hdisj i)
      exact ⟨|m|, abs_nonneg m, fun s hs t ht ↦ by
        rw [hmc t ht, hmc s hs, show m * t + c - (m * s + c) = m * (t - s) by ring, abs_mul]⟩
    let K : ℝ := ∑ i : Fin n, Classical.choose (hseg i)
    have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ ↦ (Classical.choose_spec (hseg i)).1
    have hstep : ∀ i : Fin n, ∀ s ∈ Set.Icc (p i.castSucc) (p i.succ),
        ∀ t ∈ Set.Icc (p i.castSucc) (p i.succ), |f t - f s| ≤ K * |t - s| := fun i s hs t ht ↦
      ((Classical.choose_spec (hseg i)).2 s hs t ht).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ ↦ (Classical.choose_spec (hseg j)).1) (Finset.mem_univ i))
        (abs_nonneg _))
    have hind : ∀ (k : ℕ) (hk : k ≤ n),
        ∀ s ∈ Set.Icc a (p ⟨k, Nat.lt_succ_of_le hk⟩),
        ∀ t ∈ Set.Icc a (p ⟨k, Nat.lt_succ_of_le hk⟩), |f t - f s| ≤ K * |t - s| := by
      intro k hk
      induction k with
      | zero =>
        intro s hs t ht
        simp [le_antisymm (hs.2.trans_eq hp0) hs.1, le_antisymm (ht.2.trans_eq hp0) ht.1]
      | succ k ih =>
        let i : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
        have hwlog : ∀ u v : ℝ, u ≤ v → u ∈ Set.Icc a (p i.succ) → v ∈ Set.Icc a (p i.succ) →
            |f v - f u| ≤ K * (v - u) := fun u v huv hu hv ↦ by
          rcases le_total v (p i.castSucc) with hv_le | hv_ge
          · simpa [abs_of_nonneg (sub_nonneg.mpr huv)] using
              ih i.isLt.le u ⟨hu.1, huv.trans hv_le⟩ v ⟨hv.1, hv_le⟩
          · rcases le_total (p i.castSucc) u with hu_ge | hu_le
            · simpa [abs_of_nonneg (sub_nonneg.mpr huv)] using
                hstep i u ⟨hu_ge, hu.2⟩ v ⟨hv_ge, hv.2⟩
            · have h1 := ih i.isLt.le u ⟨hu.1, hu_le⟩ (p i.castSucc)
                ⟨hp0 ▸ hp_mono.monotone (Fin.zero_le _), le_rfl⟩
              have h2 := hstep i (p i.castSucc) ⟨le_rfl, (hp_mono i.castSucc_lt_succ).le⟩
                v ⟨hv_ge, hv.2⟩
              rw [abs_of_nonneg (sub_nonneg.mpr hu_le)] at h1
              rw [abs_of_nonneg (sub_nonneg.mpr hv_ge)] at h2
              calc |f v - f u| = |(f v - f (p i.castSucc)) + (f (p i.castSucc) - f u)| := by ring_nf
                _ ≤ |f v - f (p i.castSucc)| + |f (p i.castSucc) - f u| := abs_add_le _ _
                _ ≤ K * (v - p i.castSucc) + K * (p i.castSucc - u) := add_le_add h2 h1
                _ = K * (v - u) := by ring
        intro s hs t ht
        rcases le_total s t with hst | hts
        · simpa [abs_of_nonneg (sub_nonneg.mpr hst)] using hwlog s t hst hs ht
        · rw [abs_sub_comm (f t) (f s), abs_sub_comm t s]
          simpa [abs_of_nonneg (sub_nonneg.mpr hts)] using hwlog t s hts ht hs
    exact ⟨K, hK0, fun s hs t ht ↦ hind n le_rfl s (hplast.symm ▸ hs) t (hplast.symm ▸ ht)⟩
  · exact ⟨0, le_rfl, fun s hs t ht ↦ by simp [show s = t by linarith [hs.1, hs.2, ht.1, ht.2]]⟩

private lemma exists_lipschitz_on_Ici {f : ℝ → ℝ} (hf : IsPiecewiseAffineOnIci f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ≥ 0, ∀ t ≥ 0, |f t - f s| ≤ K * |t - s| := by
  obtain ⟨R, hR, hIcc, m, c, htail⟩ := hf
  obtain ⟨K₀, hK₀, hlip₀⟩ := exists_lipschitz_on_Icc hIcc
  let K := Max.max K₀ |m|
  have hwlog : ∀ u v : ℝ, 0 ≤ u → u ≤ v → |f v - f u| ≤ K * (v - u) := fun u v hu huv ↦ by
    rcases le_total v R with hvR | hRv
    · exact ((hlip₀ u ⟨hu, huv.trans hvR⟩ v ⟨hu.trans huv, hvR⟩).trans_eq
        (by rw [abs_of_nonneg (sub_nonneg.mpr huv)])).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr huv))
    · rcases le_total R u with hRu | huR
      · rw [htail v hRv, htail u hRu, show m * v + c - (m * u + c) = m * (v - u) by ring,
          abs_mul, abs_of_nonneg (sub_nonneg.mpr huv)]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr huv)
      · have h1 : |f R - f u| ≤ K * (R - u) :=
          ((hlip₀ u ⟨hu, huR⟩ R ⟨hR, le_rfl⟩).trans_eq
            (by rw [abs_of_nonneg (sub_nonneg.mpr huR)])).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr huR))
        have h2 : |f v - f R| ≤ K * (v - R) := by
          rw [htail v hRv, htail R le_rfl, show m * v + c - (m * R + c) = m * (v - R) by ring,
            abs_mul, abs_of_nonneg (sub_nonneg.mpr hRv)]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hRv)
        calc |f v - f u| = |(f v - f R) + (f R - f u)| := by ring_nf
          _ ≤ |f v - f R| + |f R - f u| := abs_add_le _ _
          _ ≤ K * (v - R) + K * (R - u) := add_le_add h2 h1
          _ = K * (v - u) := by ring
  refine ⟨K, hK₀.trans (le_max_left _ _), fun s hs t ht ↦ ?_⟩
  rcases le_total s t with hst | hts
  · simpa [abs_of_nonneg (sub_nonneg.mpr hst)] using hwlog s t hs hst
  · rw [abs_sub_comm (f t) (f s), abs_sub_comm t s]
    simpa [abs_of_nonneg (sub_nonneg.mpr hts)] using hwlog t s ht hts

/-- Every piecewise-affine function on a walk-preconnected metric multigraph with finite bounded
edges and rays is globally continuous. -/
theorem IsPiecewiseAffine.continuous [Finite BEdge] [Finite Ray]
    [Fact G.IsPreconnected] {F : G.Point → ℝ} (hF : G.IsPiecewiseAffine F) : Continuous F := by
  cases nonempty_fintype BEdge; cases nonempty_fintype Ray
  have hE := fun e ↦ exists_lipschitz_on_Icc (hF.1 e)
  have hR := fun r ↦ exists_lipschitz_on_Ici (hF.2 r)
  let M : ℝ := 1 + (∑ e : BEdge, Classical.choose (hE e)) + (∑ r : Ray, Classical.choose (hR r))
  have hE0 : 0 ≤ ∑ e : BEdge, Classical.choose (hE e) :=
    Finset.sum_nonneg fun e _ ↦ (Classical.choose_spec (hE e)).1
  have hR0 : 0 ≤ ∑ r : Ray, Classical.choose (hR r) :=
    Finset.sum_nonneg fun r _ ↦ (Classical.choose_spec (hR r)).1
  have hM : 0 < M := by linarith
  have hlip : LipschitzWith 1 (fun x ↦ F x / M) :=
    G.lipschitzWith_one_of_edge_ray_lipschitz
      (fun e s hs t ht ↦ by
        rw [← sub_div, abs_div, abs_of_pos hM, div_le_iff₀ hM]
        have hKe : Classical.choose (hE e) ≤ M := by
          linarith [Finset.single_le_sum (fun e' _ ↦ (Classical.choose_spec (hE e')).1)
            (Finset.mem_univ e)]
        exact ((Classical.choose_spec (hE e)).2 s hs t ht).trans
          (by rw [mul_comm |t - s| M]; exact mul_le_mul_of_nonneg_right hKe (abs_nonneg _)))
      (fun r s hs t ht ↦ by
        rw [← sub_div, abs_div, abs_of_pos hM, div_le_iff₀ hM]
        have hKr : Classical.choose (hR r) ≤ M := by
          linarith [Finset.single_le_sum (fun r' _ ↦ (Classical.choose_spec (hR r')).1)
            (Finset.mem_univ r)]
        exact ((Classical.choose_spec (hR r)).2 s hs t ht).trans
          (by rw [mul_comm |t - s| M]; exact mul_le_mul_of_nonneg_right hKr (abs_nonneg _)))
  exact (continuous_const.mul hlip.continuous).congr fun x ↦ mul_div_cancel₀ (F x) hM.ne'

/-- Subdivision invariance of `IsPiecewiseAffine`. -/
theorem isPiecewiseAffine_comp_subdivideEdgeFun (G : MetricGraph V BEdge Ray) (e₀ : BEdge)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo 0 (G.edgeLen e₀)) (F : G.Point → ℝ) :
    (G.subdivideEdge e₀ t₀ ht₀).IsPiecewiseAffine (F ∘ G.subdivideEdgeFun e₀ t₀ ht₀) ↔
      G.IsPiecewiseAffine F := by
  refine ⟨fun hS ↦ ⟨fun e ↦ ?_, fun r ↦ ?_⟩, fun hG ↦ ⟨fun e ↦ ?_, fun r ↦ ?_⟩⟩
  · classical
    by_cases he : e = e₀
    · subst he
      have hL : IsPiecewiseAffineOnIcc 0 t₀ (fun s ↦ F (G.edgeMap e s)) :=
        (hS.1 (.inr false)).congr fun s hs ↦ by
          dsimp only [Function.comp_apply]; rw [G.subdivideEdgeFun_edgeMap_left e t₀ ht₀ hs]
      have hR' : IsPiecewiseAffineOnIcc 0 (G.edgeLen e - t₀) (fun s ↦ F (G.edgeMap e (s + t₀))) :=
        (hS.1 (.inr true)).congr fun s hs ↦ by
          dsimp only [Function.comp_apply]
          rw [G.subdivideEdgeFun_edgeMap_right e t₀ ht₀ hs, add_comm]
      have hR : IsPiecewiseAffineOnIcc t₀ (G.edgeLen e) (fun s ↦ F (G.edgeMap e s)) := by
        rw [← isPiecewiseAffineOnIcc_comp_add_right (d := t₀)]; simpa using hR'
      exact isPiecewiseAffineOnIcc_of_split ht₀ hL hR
    · exact (hS.1 (.inl ⟨e, he⟩)).congr fun s _ ↦ by
        dsimp only [Function.comp_apply]; rw [G.subdivideEdgeFun_edgeMap_inl e₀ t₀ ht₀ ⟨e, he⟩ s]
  · exact (hS.2 r).congr fun s _ ↦ by
      dsimp only [Function.comp_apply]; rw [G.subdivideEdgeFun_rayMap e₀ t₀ ht₀ r s]
  · rcases e with ⟨e', he'⟩ | (false | true)
    · exact (hG.1 e').congr fun s _ ↦ by
        dsimp only [Function.comp_apply]; rw [G.subdivideEdgeFun_edgeMap_inl e₀ t₀ ht₀ ⟨e', he'⟩ s]
    · exact ((hG.1 e₀).mono le_rfl ht₀.2.le).congr fun s hs ↦ by
        dsimp only [Function.comp_apply]; rw [G.subdivideEdgeFun_edgeMap_left e₀ t₀ ht₀ hs]
    · have hR' := (isPiecewiseAffineOnIcc_comp_add_right (d := t₀)).mpr
        ((hG.1 e₀).mono ht₀.1.le le_rfl)
      rw [sub_self] at hR'
      exact hR'.congr fun s hs ↦ by
        dsimp only [Function.comp_apply]
        rw [G.subdivideEdgeFun_edgeMap_right e₀ t₀ ht₀ hs, add_comm]
  · exact (hG.2 r).congr fun s _ ↦ by
      dsimp only [Function.comp_apply]; rw [G.subdivideEdgeFun_rayMap e₀ t₀ ht₀ r s]

/-- Subdivision invariance of `IsPiecewiseAffine` via `subdivideEdgeIsometryEquiv`. -/
theorem isPiecewiseAffine_comp_subdivideEdgeIsometryEquiv [Fact G.IsPreconnected]
    (e₀ : BEdge) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo 0 (G.edgeLen e₀)) (F : G.Point → ℝ) :
    (G.subdivideEdge e₀ t₀ ht₀).IsPiecewiseAffine (F ∘ G.subdivideEdgeIsometryEquiv e₀ t₀ ht₀) ↔
      G.IsPiecewiseAffine F := by
  have hfun : (G.subdivideEdgeIsometryEquiv e₀ t₀ ht₀ : _ → _) = G.subdivideEdgeFun e₀ t₀ ht₀ :=
    funext (G.subdivideEdgeIsometryEquiv_def e₀ t₀ ht₀)
  rw [hfun, isPiecewiseAffine_comp_subdivideEdgeFun]

end PAClosure

end MetricGraphPiecewiseAffine

/-! ### 3. Non-Vacuity Witnesses on `segmentGraph` -/

section SegmentGraphWitnesses

/-- The arc-length coordinate `segmentCoord L hL` is piecewise affine on `segmentGraph L hL`. -/
theorem isPiecewiseAffine_segmentCoord (L : ℝ) (hL : 0 < L) :
    (segmentGraph L hL).IsPiecewiseAffine (segmentCoord L hL) :=
  ⟨fun _ ↦ (isPiecewiseAffineOnIcc_affine 0 L 1 0).congr fun t ht ↦ by
      simp [segmentCoord_edgeMap L hL ht],
    fun r ↦ r.elim⟩

/-- Positive witness: `segmentCoord L hL` is piecewise integral-affine on `segmentGraph L hL`
with constant slope `1`. -/
theorem isPiecewiseIntegralAffine_segmentCoord (L : ℝ) (hL : 0 < L) :
    (segmentGraph L hL).IsPiecewiseIntegralAffine (segmentCoord L hL) := by
  refine ⟨isPiecewiseAffine_segmentCoord L hL, fun e t ht ↦ ⟨1, ?_⟩, fun r ↦ r.elim⟩
  cases e
  have h1 : rightSlopeOnIcc 0 L (fun s ↦ segmentCoord L hL ((segmentGraph L hL).edgeMap () s)) t =
      1 := rightSlopeOnIcc_eq_of_eq_mul_add (c := 0) le_rfl le_rfl ht.1 ht.2
    (fun s hs ↦ by rw [segmentCoord_edgeMap L hL hs]; ring)
  simpa using h1.symm

/-- Negative witness for `IsPiecewiseAffine`: `(segmentCoord L hL) ^ 2` is continuous on
`segmentGraph L hL` yet fails to be piecewise affine. -/
theorem not_isPiecewiseAffine_segmentCoord_sq (L : ℝ) (hL : 0 < L) :
    ¬ (segmentGraph L hL).IsPiecewiseAffine (fun x ↦ (segmentCoord L hL x) ^ 2) := by
  intro hPA
  obtain ⟨_, S, _, hS⟩ := hPA.1 ()
  obtain ⟨v, hv0, hvL, hdisj⟩ := exists_right_avoiding S hL
  obtain ⟨m, c, hmc⟩ := hS 0 v le_rfl hv0 hvL hdisj
  have h0 := hmc 0 ⟨le_rfl, hv0.le⟩
  have hv := hmc v ⟨hv0.le, le_rfl⟩
  have hm := hmc (v / 2) ⟨by linarith, by linarith⟩
  dsimp only at h0 hv hm
  rw [segmentCoord_edgeMap L hL ⟨le_rfl, hL.le⟩] at h0
  rw [segmentCoord_edgeMap L hL ⟨hv0.le, hvL⟩] at hv
  rw [segmentCoord_edgeMap L hL ⟨by linarith, by linarith⟩] at hm
  have hvsq : v ^ 2 = 0 := by nlinarith
  exact hv0.ne' (sq_eq_zero_iff.mp hvsq)

/-- Negative witness for `IsPiecewiseIntegralAffine`: `(1 / 2) * segmentCoord L hL` is piecewise
affine on `segmentGraph L hL` yet fails to be piecewise integral-affine. -/
theorem not_isPiecewiseIntegralAffine_half_segmentCoord (L : ℝ) (hL : 0 < L) :
    ¬ (segmentGraph L hL).IsPiecewiseIntegralAffine
      (fun x ↦ (1 / 2 : ℝ) * segmentCoord L hL x) := by
  intro hPIA
  obtain ⟨k, hk⟩ := hPIA.2.1 () 0 ⟨le_rfl, hL⟩
  have hslope : rightSlopeOnIcc 0 L
      (fun s ↦ (1 / 2 : ℝ) * segmentCoord L hL ((segmentGraph L hL).edgeMap () s)) 0 = 1 / 2 :=
    rightSlopeOnIcc_eq_of_eq_mul_add (c := 0) le_rfl le_rfl le_rfl hL
      (fun s hs ↦ by rw [segmentCoord_edgeMap L hL hs]; ring)
  rw [segmentGraph_edgeLen, hslope] at hk
  have h2k : ((2 * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
  have h2kZ : (2 * k : ℤ) = 1 := Int.cast_injective h2k
  omega

end SegmentGraphWitnesses

end MetricGraph
