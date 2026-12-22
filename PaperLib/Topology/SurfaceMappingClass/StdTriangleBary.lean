module

public import PaperLib.Topology.SurfaceMappingClass.CellularSurface
public import PaperLib.Topology.SurfaceMappingClass.TriangulationToDisk

/-!
# Barycentric Coordinates and Unoriented Side-Gluing on the Standard Triangle

Provides the barycentric coordinate API on `stdTriangle = regularPolygon 3`, its conjugation
symmetry (`stdTriFlipSide`), and the elementary unoriented triangulation side-gluing relation
`unorientedTriRel` shared by `SurfaceOrientation.lean` and `SurfaceClassification.lean`.

## Main definitions

* `TopologicalSpace.stdTriBary`: barycentric coordinates on `ℂ` relative to the vertices of
  `stdTriangle = regularPolygon 3`.
* `TopologicalSpace.stdTriFlipSide`: side-index involution (`0 ↔ 2`, `1 ↔ 1`) induced by complex
  conjugation on `stdTriangle`.
* `TopologicalSpace.unorientedTriRel`: elementary unoriented side-gluing relation on
  `F × stdTriangle` allowing arbitrary orientation flags `sign : (F × Fin 3) → Bool`.
-/

public section

noncomputable section

open Complex Real Set Topology unitInterval

namespace TopologicalSpace

section StandardTriangle

private lemma regularPolyVertex_def' (n : ℕ) (k : Fin n) :
    regularPolyVertex n k = Complex.exp (2 * Real.pi * Complex.I * (k.val : ℝ) / n) := rfl

private lemma regularPolygon_def' (n : ℕ) :
    regularPolygon n = convexHull ℝ (Set.range (regularPolyVertex n)) := rfl

private lemma regularPolyParam_def' (n : ℕ) [NeZero n] (i : Fin n) (t : I) :
    regularPolyParam n i t =
      (1 - (t : ℝ)) • regularPolyVertex n i + (t : ℝ) • regularPolyVertex n (i + 1) := rfl

private lemma v3_zero : regularPolyVertex 3 0 = 1 := by
  rw [regularPolyVertex_def']
  simp

private lemma v3_one :
    regularPolyVertex 3 1 =
      ((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  have harg : (2 * (Real.pi : ℂ) * Complex.I * ((1 : Fin 3).val : ℝ) / (3 : ℕ)) =
      (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
    simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat]
    push_cast
    ring
  rw [regularPolyVertex_def', harg, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring

private lemma v3_two :
    regularPolyVertex 3 2 =
      ((-1 / 2 : ℝ) : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  have harg : (2 * (Real.pi : ℂ) * Complex.I * ((2 : Fin 3).val : ℝ) / (3 : ℕ)) =
      (((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
    simp only [Fin.val_two, Nat.cast_ofNat]
    push_cast
    ring
  rw [regularPolyVertex_def', harg, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
    Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring

/-- Real and imaginary parts of the three vertices of `stdTriangle = regularPolygon 3`. -/
theorem regularPolyVertex_three_re_im :
    (regularPolyVertex 3 0).re = 1 ∧ (regularPolyVertex 3 0).im = 0 ∧
    (regularPolyVertex 3 1).re = -1 / 2 ∧ (regularPolyVertex 3 1).im = Real.sqrt 3 / 2 ∧
    (regularPolyVertex 3 2).re = -1 / 2 ∧ (regularPolyVertex 3 2).im = -(Real.sqrt 3 / 2) := by
  rw [v3_zero, v3_one, v3_two]
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_⟩ <;> simp

/-- Barycentric coordinate `j : Fin 3` of `z : ℂ` with respect to the vertices of
`stdTriangle = regularPolygon 3`. -/
@[expose] def stdTriBary (j : Fin 3) (z : ℂ) : ℝ :=
  match j with
  | 0 => (1 + 2 * z.re) / 3
  | 1 => (1 - z.re + Real.sqrt 3 * z.im) / 3
  | 2 => (1 - z.re - Real.sqrt 3 * z.im) / 3

/-- Formula for the `0`-th barycentric coordinate on `stdTriangle`. -/
@[simp] theorem stdTriBary_zero (z : ℂ) :
    stdTriBary 0 z = (1 + 2 * z.re) / 3 := rfl

/-- Formula for the `1`-st barycentric coordinate on `stdTriangle`. -/
@[simp] theorem stdTriBary_one (z : ℂ) :
    stdTriBary 1 z = (1 - z.re + Real.sqrt 3 * z.im) / 3 := rfl

/-- Formula for the `2`-nd barycentric coordinate on `stdTriangle`. -/
@[simp] theorem stdTriBary_two (z : ℂ) :
    stdTriBary 2 z = (1 - z.re - Real.sqrt 3 * z.im) / 3 := rfl

/-- Each barycentric coordinate on `stdTriangle` is continuous on `ℂ`. -/
theorem continuous_stdTriBary (j : Fin 3) : Continuous (stdTriBary j) := by
  rcases j with ⟨j, hj⟩
  interval_cases j
  · change Continuous fun z : ℂ ↦ (1 + 2 * z.re) / 3; fun_prop
  · change Continuous fun z : ℂ ↦ (1 - z.re + Real.sqrt 3 * z.im) / 3; fun_prop
  · change Continuous fun z : ℂ ↦ (1 - z.re - Real.sqrt 3 * z.im) / 3; fun_prop

/-- The three barycentric coordinates on `stdTriangle` sum to `1`. -/
theorem stdTriBary_sum (z : ℂ) :
    stdTriBary 0 z + stdTriBary 1 z + stdTriBary 2 z = 1 := by
  simp only [stdTriBary_zero, stdTriBary_one, stdTriBary_two]
  ring

/-- Reconstructs any `z : ℂ` as the barycentric combination of the three triangle vertices. -/
theorem stdTriBary_reconstruct (z : ℂ) :
    stdTriBary 0 z • regularPolyVertex 3 0 + stdTriBary 1 z • regularPolyVertex 3 1 +
      stdTriBary 2 z • regularPolyVertex 3 2 = z := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨r0, i0, r1, i1, r2, i2⟩ := regularPolyVertex_three_re_im
  apply Complex.ext
  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, r0, i0, r1, i1, r2, i2, stdTriBary_zero, stdTriBary_one, stdTriBary_two]
    ring
  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, r0, i0, r1, i1, r2, i2, stdTriBary_zero, stdTriBary_one, stdTriBary_two,
      mul_zero, zero_mul, add_zero, zero_add]
    calc _ = (Real.sqrt 3 * Real.sqrt 3) * z.im / 3 := by ring
      _ = z.im := by rw [hsq]; ring

private lemma stdTriBary_comb_zero {a b c : ℝ} (habc : a + b + c = 1) :
    let w := a • regularPolyVertex 3 0 + b • regularPolyVertex 3 1 + c • regularPolyVertex 3 2
    stdTriBary 0 w = a ∧ stdTriBary 1 w = b ∧ stdTriBary 2 w = c := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨r0, i0, r1, i1, r2, i2⟩ := regularPolyVertex_three_re_im
  have hre : (a • regularPolyVertex 3 0 + b • regularPolyVertex 3 1 +
      c • regularPolyVertex 3 2).re = a - (b + c) / 2 := by
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, r0, i0, r1, i1, r2, i2]
    ring
  have him : (a • regularPolyVertex 3 0 + b • regularPolyVertex 3 1 +
      c • regularPolyVertex 3 2).im = (b - c) * (Real.sqrt 3 / 2) := by
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, r0, i0, r1, i1, r2, i2]
    ring
  have h1 : Real.sqrt 3 * ((b - c) * (Real.sqrt 3 / 2)) =
      (Real.sqrt 3 * Real.sqrt 3) * (b - c) / 2 := by ring
  exact ⟨by simp only [stdTriBary_zero, hre]; linarith,
    by simp only [stdTriBary_one, hre, him]; rw [h1, hsq]; linarith,
    by simp only [stdTriBary_two, hre, him]; rw [h1, hsq]; linarith⟩

/-- Evaluates the barycentric coordinates of an affine combination of the cyclic vertices
`k, k + 1, k + 2` of `stdTriangle`. -/
theorem stdTriBary_comb (k : Fin 3) {a b c : ℝ} (habc : a + b + c = 1) :
    let w := a • regularPolyVertex 3 k + b • regularPolyVertex 3 (k + 1) +
      c • regularPolyVertex 3 (k + 2)
    stdTriBary k w = a ∧ stdTriBary (k + 1) w = b ∧ stdTriBary (k + 2) w = c := by
  rcases k with ⟨k, hk⟩
  interval_cases k
  · exact stdTriBary_comb_zero habc
  · have h := stdTriBary_comb_zero (a := c) (b := a) (c := b) (by linarith)
    set w := a • regularPolyVertex 3 1 + b • regularPolyVertex 3 2 + c • regularPolyVertex 3 0
    have hw : w = c • regularPolyVertex 3 0 + a • regularPolyVertex 3 1 +
        b • regularPolyVertex 3 2 := by
      dsimp only [w]
      simp only [Complex.real_smul]
      ring
    change stdTriBary 1 w = a ∧ stdTriBary 2 w = b ∧ stdTriBary 0 w = c
    rw [hw]
    exact ⟨h.2.1, h.2.2, h.1⟩
  · have h := stdTriBary_comb_zero (a := b) (b := c) (c := a) (by linarith)
    set w := a • regularPolyVertex 3 2 + b • regularPolyVertex 3 0 + c • regularPolyVertex 3 1
    have hw : w = b • regularPolyVertex 3 0 + c • regularPolyVertex 3 1 +
        a • regularPolyVertex 3 2 := by
      dsimp only [w]
      simp only [Complex.real_smul]
      ring
    change stdTriBary 2 w = a ∧ stdTriBary 0 w = b ∧ stdTriBary 1 w = c
    rw [hw]
    exact ⟨h.2.2, h.1, h.2.1⟩

/-- Barycentric coordinates along side `k` of `stdTriangle`. -/
theorem stdTriBary_regularPolyParam_three (k : Fin 3) (s : I) :
    stdTriBary k (regularPolyParam 3 k s) = 1 - (s : ℝ) ∧
    stdTriBary (k + 1) (regularPolyParam 3 k s) = (s : ℝ) ∧
    stdTriBary (k + 2) (regularPolyParam 3 k s) = 0 := by
  have h := stdTriBary_comb k (a := 1 - (s : ℝ)) (b := (s : ℝ)) (c := 0) (by ring)
  simpa only [zero_smul, add_zero, regularPolyParam_def'] using h

private lemma stdTriBary_convex_nonneg (j : Fin 3) :
    Convex ℝ {z : ℂ | 0 ≤ stdTriBary j z} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rcases j with ⟨j, hj⟩
  interval_cases j
  · change 0 ≤ stdTriBary 0 _ at hx hy ⊢
    simp only [stdTriBary_zero, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im] at hx hy ⊢
    nlinarith
  · change 0 ≤ stdTriBary 1 _ at hx hy ⊢
    simp only [stdTriBary_one, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hx hy ⊢
    nlinarith
  · change 0 ≤ stdTriBary 2 _ at hx hy ⊢
    simp only [stdTriBary_two, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hx hy ⊢
    nlinarith

/-- Characterization of `stdTriangle` as the locus of nonnegative barycentric coordinates. -/
theorem mem_stdTriangle_iff (z : ℂ) :
    z ∈ stdTriangle ↔ ∀ j : Fin 3, 0 ≤ stdTriBary j z := by
  rw [stdTriangle_eq, regularPolygon_def']
  constructor
  · intro hz j
    have hsub : Set.range (regularPolyVertex 3) ⊆ {w : ℂ | 0 ≤ stdTriBary j w} := by
      rintro _ ⟨k, rfl⟩
      simp only [Set.mem_ofPred_eq]
      have h := stdTriBary_comb k (a := 1) (b := 0) (c := 0) (by ring)
      simp only [one_smul, zero_smul, add_zero] at h
      have hjk : j = k ∨ j = k + 1 ∨ j = k + 2 := by fin_cases j <;> fin_cases k <;> decide
      rcases hjk with rfl | rfl | rfl <;> linarith [h.1, h.2.1, h.2.2]
    exact convexHull_min hsub (stdTriBary_convex_nonneg j) hz
  · intro h
    have hconv : Convex ℝ (convexHull ℝ (Set.range (regularPolyVertex 3))) :=
      convex_convexHull ℝ _
    have hv : ∀ k : Fin 3, regularPolyVertex 3 k ∈
        convexHull ℝ (Set.range (regularPolyVertex 3)) :=
      fun k ↦ subset_convexHull ℝ _ ⟨k, rfl⟩
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have hsum := stdTriBary_sum z
    rw [← stdTriBary_reconstruct z]
    by_cases h12 : stdTriBary 1 z + stdTriBary 2 z = 0
    · rw [show stdTriBary 1 z = 0 by linarith, show stdTriBary 2 z = 0 by linarith,
        show stdTriBary 0 z = 1 by linarith, one_smul, zero_smul, zero_smul, add_zero, add_zero]
      exact hv 0
    · have h12pos : 0 < stdTriBary 1 z + stdTriBary 2 z :=
        lt_of_le_of_ne (by linarith) (Ne.symm h12)
      let p : ℂ :=
        (stdTriBary 1 z / (stdTriBary 1 z + stdTriBary 2 z)) • regularPolyVertex 3 1 +
        (stdTriBary 2 z / (stdTriBary 1 z + stdTriBary 2 z)) • regularPolyVertex 3 2
      have hp : p ∈ convexHull ℝ (Set.range (regularPolyVertex 3)) :=
        hconv (hv 1) (hv 2) (div_nonneg h1 h12pos.le) (div_nonneg h2 h12pos.le)
          (by field_simp [h12])
      have hcomb : stdTriBary 0 z • regularPolyVertex 3 0 +
          stdTriBary 1 z • regularPolyVertex 3 1 + stdTriBary 2 z • regularPolyVertex 3 2 =
          stdTriBary 0 z • regularPolyVertex 3 0 + (stdTriBary 1 z + stdTriBary 2 z) • p := by
        dsimp only [p]
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12, mul_div_cancel₀ _ h12,
          add_assoc]
      rw [hcomb]
      exact hconv (hv 0) hp h0 h12pos.le (by linarith)

/-- Characterization of `interior stdTriangle` as the locus of strictly positive barycentric
coordinates. -/
theorem mem_interior_stdTriangle_iff (z : ℂ) :
    z ∈ interior stdTriangle ↔ ∀ j : Fin 3, 0 < stdTriBary j z := by
  constructor
  · intro hz j
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
    have hnn := (mem_stdTriangle_iff _).mp (hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (by linarith), norm_regularPolyVertex, mul_one]
      linarith :
      z - (ε / 2 : ℝ) • regularPolyVertex 3 j ∈ Metric.ball z ε)) j
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    obtain ⟨r0, i0, r1, i1, r2, i2⟩ := regularPolyVertex_three_re_im
    have hdec : stdTriBary j (z - (ε / 2 : ℝ) • regularPolyVertex 3 j) =
        stdTriBary j z - ε / 3 := by
      rcases j with ⟨j, hj⟩
      interval_cases j
      · simp only [show (⟨0, hj⟩ : Fin 3) = 0 from rfl, stdTriBary_zero, Complex.sub_re,
          Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, r0, i0]
        ring
      · simp only [show (⟨1, hj⟩ : Fin 3) = 1 from rfl, stdTriBary_one, Complex.sub_re,
          Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, r1, i1, zero_mul, add_zero, sub_zero]
        rw [show Real.sqrt 3 * (z.im - ε / 2 * (Real.sqrt 3 / 2)) =
          Real.sqrt 3 * z.im - (Real.sqrt 3 * Real.sqrt 3) * ε / 4 by ring, hsq]
        ring
      · simp only [show (⟨2, hj⟩ : Fin 3) = 2 from rfl, stdTriBary_two, Complex.sub_re,
          Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, r2, i2, zero_mul, add_zero, sub_zero]
        rw [show Real.sqrt 3 * (z.im - ε / 2 * -(Real.sqrt 3 / 2)) =
          Real.sqrt 3 * z.im + (Real.sqrt 3 * Real.sqrt 3) * ε / 4 by ring, hsq]
        ring
    linarith
  · intro h
    refine interior_maximal (t := {w | 0 < stdTriBary 0 w} ∩ {w | 0 < stdTriBary 1 w} ∩
      {w | 0 < stdTriBary 2 w}) (fun w hw ↦ (mem_stdTriangle_iff w).mpr fun j ↦ by
        rcases j with ⟨j, hj⟩
        interval_cases j
        · exact hw.1.1.le
        · exact hw.1.2.le
        · exact hw.2.le)
      (((isOpen_lt continuous_const (continuous_stdTriBary 0)).inter
        (isOpen_lt continuous_const (continuous_stdTriBary 1))).inter
        (isOpen_lt continuous_const (continuous_stdTriBary 2))) ⟨⟨h 0, h 1⟩, h 2⟩

/-- The origin lies in the interior of `stdTriangle`. -/
theorem zero_mem_interior_stdTriangle : (0 : ℂ) ∈ interior stdTriangle := by
  rw [mem_interior_stdTriangle_iff]
  intro j
  rcases j with ⟨j, hj⟩
  interval_cases j <;> simp

/-- The interior of `stdTriangle` is convex. -/
theorem convex_interior_stdTriangle : Convex ℝ (interior stdTriangle) := by
  rw [stdTriangle_eq, regularPolygon_def']
  exact (convex_convexHull ℝ _).interior

/-- No boundary point `regularPolyParam 3 j s` lies in `interior stdTriangle`. -/
theorem regularPolyParam_three_notMem_interior (j : Fin 3) (s : I) :
    regularPolyParam 3 j s ∉ interior stdTriangle := fun h ↦ by
  linarith [(mem_interior_stdTriangle_iff _).mp h (j + 2),
    (stdTriBary_regularPolyParam_three j s).2.2]

/-- An open-edge point `regularPolyParam 3 j s` (`0 < s < 1`) uniquely determines `(j, s)`. -/
theorem regularPolyParam_three_eq_of_open {j k : Fin 3} {s t : I}
    (hs0 : 0 < (s : ℝ)) (hs1 : (s : ℝ) < 1)
    (heq : regularPolyParam 3 j s = regularPolyParam 3 k t) : j = k ∧ s = t := by
  have hj := stdTriBary_regularPolyParam_three j s
  have hk := stdTriBary_regularPolyParam_three k t
  rw [heq] at hj
  have hjk : j = k := by
    by_contra hne
    have hmem : k + 2 = j ∨ k + 2 = j + 1 := by
      revert hne
      fin_cases j <;> fin_cases k <;> decide
    rcases hmem with h1 | h1
    · rw [h1] at hk; linarith [hj.1, hk.2.2]
    · rw [h1] at hk; linarith [hj.2.1, hk.2.2]
  subst hjk
  exact ⟨rfl, Subtype.ext (by linarith [hj.2.1, hk.2.1])⟩

/-- Side-index involution (`0 ↔ 2`, `1 ↔ 1`) induced by complex conjugation on `stdTriangle`. -/
@[expose] def stdTriFlipSide : Equiv.Perm (Fin 3) where
  toFun j := match j with | 0 => 2 | 1 => 1 | 2 => 0
  invFun j := match j with | 0 => 2 | 1 => 1 | 2 => 0
  left_inv j := by fin_cases j <;> rfl
  right_inv j := by fin_cases j <;> rfl

/-- `stdTriFlipSide` is an involution on `Fin 3`. -/
theorem stdTriFlipSide_invol : Function.Involutive stdTriFlipSide :=
  fun j ↦ stdTriFlipSide.left_inv j

private lemma stdTriBary_conj (j : Fin 3) (z : ℂ) :
    stdTriBary j (starRingEnd ℂ z) = stdTriBary (match j with | 0 => 0 | 1 => 2 | 2 => 1) z := by
  rcases j with ⟨j, hj⟩
  interval_cases j
  · simp [show (⟨0, hj⟩ : Fin 3) = 0 from rfl]
  · simp [show (⟨1, hj⟩ : Fin 3) = 1 from rfl, sub_eq_add_neg]
  · simp [show (⟨2, hj⟩ : Fin 3) = 2 from rfl, sub_eq_add_neg]

/-- Complex conjugation preserves `stdTriangle`. -/
theorem conj_mem_stdTriangle {z : ℂ} (hz : z ∈ stdTriangle) :
    starRingEnd ℂ z ∈ stdTriangle := by
  rw [mem_stdTriangle_iff] at hz ⊢
  intro j
  rw [stdTriBary_conj]
  exact hz _

/-- Complex conjugation preserves `interior stdTriangle`. -/
theorem conj_mem_interior_stdTriangle {z : ℂ} (hz : z ∈ interior stdTriangle) :
    starRingEnd ℂ z ∈ interior stdTriangle := by
  rw [mem_interior_stdTriangle_iff] at hz ⊢
  intro j
  rw [stdTriBary_conj]
  exact hz _

/-- Action of complex conjugation on the parameterized sides of `stdTriangle`. -/
theorem conj_regularPolyParam_three (j : Fin 3) (s : I) :
    starRingEnd ℂ (regularPolyParam 3 j s) =
      regularPolyParam 3 (stdTriFlipSide j) (unitInterval.symm s) := by
  have hc0 : starRingEnd ℂ (regularPolyVertex 3 0) = regularPolyVertex 3 0 := by
    rw [v3_zero]; simp
  have hc1 : starRingEnd ℂ (regularPolyVertex 3 1) = regularPolyVertex 3 2 := by
    rw [v3_one, v3_two]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg, mul_neg]
  have hc2 : starRingEnd ℂ (regularPolyVertex 3 2) = regularPolyVertex 3 1 := by
    rw [← hc1, starRingEnd_self_apply]
  rcases j with ⟨j, hj⟩
  interval_cases j
  · change starRingEnd ℂ (regularPolyParam 3 0 s) = regularPolyParam 3 2 (unitInterval.symm s)
    simp only [regularPolyParam_def', map_add, Complex.real_smul, map_mul, Complex.conj_ofReal,
      show (0 : Fin 3) + 1 = 1 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, hc0, hc1,
      unitInterval.coe_symm_eq, sub_sub_cancel]
    ring
  · change starRingEnd ℂ (regularPolyParam 3 1 s) = regularPolyParam 3 1 (unitInterval.symm s)
    simp only [regularPolyParam_def', map_add, Complex.real_smul, map_mul, Complex.conj_ofReal,
      show (1 : Fin 3) + 1 = 2 from rfl, hc1, hc2, unitInterval.coe_symm_eq, sub_sub_cancel]
    ring
  · change starRingEnd ℂ (regularPolyParam 3 2 s) = regularPolyParam 3 0 (unitInterval.symm s)
    simp only [regularPolyParam_def', map_add, Complex.real_smul, map_mul, Complex.conj_ofReal,
      show (2 : Fin 3) + 1 = 0 from rfl, show (0 : Fin 3) + 1 = 1 from rfl, hc2, hc0,
      unitInterval.coe_symm_eq, sub_sub_cancel]
    ring

/-- Elementary unoriented side-gluing relation on `F × stdTriangle`. -/
def unorientedTriRel {F : Type} (opp : Equiv.Perm (F × Fin 3))
    (sign : (F × Fin 3) → Bool) (x y : F × stdTriangle) : Prop :=
  ∃ (t : F) (i : Fin 3) (s : I), x.1 = t ∧ x.2.val = regularPolyParam 3 i s ∧
    y.1 = (opp (t, i)).1 ∧
    y.2.val = regularPolyParam 3 (opp (t, i)).2 (orientParam (sign (t, i)) s)

/-- Unfolding characterization of `unorientedTriRel`. -/
theorem unorientedTriRel_iff {F : Type} (opp : Equiv.Perm (F × Fin 3))
    (sign : (F × Fin 3) → Bool) (x y : F × stdTriangle) :
    unorientedTriRel opp sign x y ↔ ∃ (t : F) (i : Fin 3) (s : I), x.1 = t ∧
      x.2.val = regularPolyParam 3 i s ∧ y.1 = (opp (t, i)).1 ∧
      y.2.val = regularPolyParam 3 (opp (t, i)).2 (orientParam (sign (t, i)) s) := Iff.rfl

/-- Symmetry of `unorientedTriRel` when `opp` is involutive and `sign` is `opp`-invariant. -/
theorem unorientedTriRel_symm {F : Type} {opp : Equiv.Perm (F × Fin 3)}
    {sign : (F × Fin 3) → Bool} (hopp : Function.Involutive opp)
    (hsign : ∀ e, sign (opp e) = sign e) {x y : F × stdTriangle}
    (h : unorientedTriRel opp sign x y) : unorientedTriRel opp sign y x := by
  rcases h with ⟨t, i, s, hx1, hx2, hy1, hy2⟩
  refine ⟨(opp (t, i)).1, (opp (t, i)).2, orientParam (sign (t, i)) s, hy1, hy2, ?_, ?_⟩
  · simpa only [Prod.mk.eta, hopp (t, i)] using hx1
  · simp only [Prod.mk.eta, hopp (t, i), hsign (t, i), orientParam_orientParam]
    exact hx2

end StandardTriangle

end TopologicalSpace
