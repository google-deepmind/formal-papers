module

public import PaperLib.Geometry.Hyperbolic.KleinBall

/-!
# Horospheres, Signed Distances, and Ideal Triangle Horocycle Arcs on the Hyperboloid

Coordinate-free Lorentzian geometry of the positive light cone, horospheres, horoballs, signed
hyperbolic distances (point–horosphere, point–hyperplane, hyperplane–horosphere, and
horosphere–horosphere), explicit closest-point projections, and decorated ideal and semi-ideal
triangle horocycle-arc lengths on `TauCeti.hyperboloid E` over any real inner product space `E`,
together with the canonical isometric embedding `embedH2ToH3` of `ℝ × EuclideanSpace ℝ (Fin 2)`
into `ℝ × EuclideanSpace ℝ (Fin 3)`.

## Main declarations

- `TauCeti.Hyperboloid.positiveLightCone`, `TauCeti.Hyperboloid.AreNonConcentric`,
  `TauCeti.Hyperboloid.horosphere`, `TauCeti.Hyperboloid.horoball`,
  `TauCeti.Hyperboloid.openHoroball`: positive light cone, non-concentric directions, horospheres,
  and closed/open horoballs.
- `TauCeti.Hyperboloid.sdistPointHorosphere`, `TauCeti.Hyperboloid.horosphereProj`,
  `TauCeti.Hyperboloid.sdistPointPlane`, `TauCeti.Hyperboloid.sdistPlaneHorosphere`,
  `TauCeti.Hyperboloid.planeHorosphereProj`, `TauCeti.Hyperboloid.sdistHorosphere`,
  `TauCeti.Hyperboloid.horospherePerpPt`: signed hyperbolic distances, explicit projections,
  minimization, and horoball/horosphere intersection criteria.
- `TauCeti.Hyperboloid.idealTriangleHorocycleArcSq`, `TauCeti.Hyperboloid.semiIdealRayLightVec`,
  `TauCeti.Hyperboloid.idealTriangleHorocycleArcSq_eq_exp`,
  `TauCeti.Hyperboloid.semiIdealTriangle_horocycleArcSq_eq`: squared horocycle arc lengths in
  decorated ideal and semi-ideal hyperbolic triangles.
- `TauCeti.Hyperboloid.embedH2ToH3`, `TauCeti.Hyperboloid.embedHyperboloidH2ToH3`,
  `TauCeti.Hyperboloid.unitNormalH2`: canonical totally geodesic embedding of the hyperbolic plane
  into hyperbolic `3`-space and non-vacuity witnesses.

## References

* Isabella Lewis, Ian Short, *A unified approach to Penner, Ptolemy, and Casey's theorems in
  several dimensions*, arXiv:2605.23430 (2026) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped InnerProductSpace

namespace TauCeti.Hyperboloid
open PaperLib.Geometry.Hyperbolic.Hyperboloid
open PaperLib.Geometry.Hyperbolic

/-! ### Positive light cone, non-concentric directions, and horospheres -/

section LightCone
variable (E : Type*) [NormedAddCommGroup E]
/-- The **positive light cone** `{l ∈ ℝ × E | 0 < l.1 ∧ minkowskiNormSq l = 0}` parametrizing ideal
directions and polar duals of horospheres on `TauCeti.hyperboloid E`. -/
def positiveLightCone : Set (ℝ × E) := {l | 0 < l.1 ∧ minkowskiNormSq l = 0}

lemma positiveLightCone_def : positiveLightCone E = {l | 0 < l.1 ∧ minkowskiNormSq l = 0} := by rfl
variable {E}
@[simp, grind =] theorem mem_positiveLightCone {l : ℝ × E} :
    l ∈ positiveLightCone E ↔ 0 < l.1 ∧ minkowskiNormSq l = 0 := by rfl

/-- Every vector in `positiveLightCone E` has strictly positive time coordinate. -/
theorem time_pos_of_mem_positiveLightCone {l : ℝ × E} (hl : l ∈ positiveLightCone E) :
    0 < l.1 := (mem_positiveLightCone.mp hl).1

/-- Every vector in `positiveLightCone E` has spatial norm equal to its time coordinate. -/
theorem norm_snd_eq_fst_of_mem_positiveLightCone {l : ℝ × E} (hl : l ∈ positiveLightCone E) :
    ‖l.2‖ = l.1 := by
  obtain ⟨hpos, hnull⟩ := mem_positiveLightCone.mp hl
  rw [minkowskiNormSq_def, sub_eq_zero] at hnull
  exact (sq_eq_sq₀ (norm_nonneg l.2) hpos.le).mp hnull.symm

/-- Every vector in `positiveLightCone E` is nonzero. -/
theorem ne_zero_of_mem_positiveLightCone {l : ℝ × E} (hl : l ∈ positiveLightCone E) : l ≠ 0 :=
  fun h ↦ lt_irrefl (0 : ℝ) (by simpa [h] using time_pos_of_mem_positiveLightCone hl)
end LightCone

section LightConeScaling
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Positive scalar multiples preserve `positiveLightCone E`. -/
theorem smul_mem_positiveLightCone {c : ℝ} (hc : 0 < c) {l : ℝ × E}
    (hl : l ∈ positiveLightCone E) : c • l ∈ positiveLightCone E := by
  obtain ⟨hpos, hnull⟩ := mem_positiveLightCone.mp hl
  rw [mem_positiveLightCone, Prod.smul_fst, smul_eq_mul, minkowskiNormSq_smul, hnull, mul_zero]
  exact ⟨mul_pos hc hpos, rfl⟩

/-- Positive scaling invariance of `positiveLightCone E`. -/
theorem smul_mem_positiveLightCone_iff {c : ℝ} (hc : 0 < c) {l : ℝ × E} :
    c • l ∈ positiveLightCone E ↔ l ∈ positiveLightCone E :=
  ⟨fun h ↦ by simpa [smul_smul, hc.ne'] using smul_mem_positiveLightCone (inv_pos.mpr hc) h,
    smul_mem_positiveLightCone hc⟩
end LightConeScaling

section NonConcentric
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]
/-- Vectors `l₁, l₂ : ℝ × E` are **non-concentric** if `l₁` is not a real multiple of `l₂`. -/
def AreNonConcentric (l₁ l₂ : ℝ × E) : Prop := ∀ c : ℝ, l₁ ≠ c • l₂

lemma areNonConcentric_def (l₁ l₂ : ℝ × E) : AreNonConcentric l₁ l₂ = ∀ c : ℝ, l₁ ≠ c • l₂ := by rfl

@[simp, grind =] theorem areNonConcentric_iff {l₁ l₂ : ℝ × E} :
    AreNonConcentric l₁ l₂ ↔ ∀ c : ℝ, l₁ ≠ c • l₂ := by rfl

/-- Symmetry of `AreNonConcentric` when `l₂ ≠ 0`. -/
theorem AreNonConcentric.symm {l₁ l₂ : ℝ × E} (h : AreNonConcentric l₁ l₂) (hl₂ : l₂ ≠ 0) :
    AreNonConcentric l₂ l₁ := by
  intro c hc; by_cases hc0 : c = 0
  · subst hc0; simp only [zero_smul] at hc; exact hl₂ hc
  · exact h c⁻¹ (by rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul])

/-- Symmetry equivalence of `AreNonConcentric` for nonzero vectors. -/
theorem areNonConcentric_comm {l₁ l₂ : ℝ × E} (hl₁ : l₁ ≠ 0) (hl₂ : l₂ ≠ 0) :
    AreNonConcentric l₁ l₂ ↔ AreNonConcentric l₂ l₁ :=
  ⟨fun h ↦ h.symm hl₂, fun h ↦ h.symm hl₁⟩
end NonConcentric

section HorosphereBasic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private lemma lorentzForm_add_left (u v w : ℝ × E) :
    lorentzForm (u + v) w = lorentzForm u w + lorentzForm v w := by simp [lorentzForm_apply]

private lemma lorentzForm_sub_left (u v w : ℝ × E) :
    lorentzForm (u - v) w = lorentzForm u w - lorentzForm v w := by simp [lorentzForm_apply]

private lemma lorentzForm_neg_left (u v : ℝ × E) :
    lorentzForm (-u) v = -lorentzForm u v := by simp [lorentzForm_apply]

private lemma lorentzForm_smul_left (c : ℝ) (u v : ℝ × E) :
    lorentzForm (c • u) v = c * lorentzForm u v := by simp [lorentzForm_apply]

private lemma lorentzForm_add_right (u v w : ℝ × E) :
    lorentzForm u (v + w) = lorentzForm u v + lorentzForm u w := map_add (lorentzForm u) v w

private lemma lorentzForm_sub_right (u v w : ℝ × E) :
    lorentzForm u (v - w) = lorentzForm u v - lorentzForm u w := map_sub (lorentzForm u) v w

private lemma lorentzForm_smul_right (c : ℝ) (u v : ℝ × E) :
    lorentzForm u (c • v) = c * lorentzForm u v := by simp [lorentzForm_apply]

/-- Every vector in `positiveLightCone E` is Lorentz-null (`lorentzForm l l = 0`). -/
theorem lorentzForm_self_eq_zero_of_mem_positiveLightCone {l : ℝ × E}
    (hl : l ∈ positiveLightCone E) : lorentzForm l l = 0 := by
  rw [lorentzForm_self, (mem_positiveLightCone.mp hl).2, neg_zero]

/-- Two vectors in `positiveLightCone E` have nonpositive Lorentz pairing. -/
theorem lorentzForm_le_zero_of_mem_positiveLightCone {l₁ l₂ : ℝ × E}
    (h₁ : l₁ ∈ positiveLightCone E) (h₂ : l₂ ∈ positiveLightCone E) : lorentzForm l₁ l₂ ≤ 0 := by
  have hcs := real_inner_le_norm l₁.2 l₂.2
  rw [norm_snd_eq_fst_of_mem_positiveLightCone h₁,
    norm_snd_eq_fst_of_mem_positiveLightCone h₂] at hcs
  rw [lorentzForm_apply]; linarith

/-- Two vectors in `positiveLightCone E` have zero Lorentz pairing iff one is a positive scalar
multiple of the other. -/
theorem lorentzForm_eq_zero_iff_exists_pos_smul {l₁ l₂ : ℝ × E}
    (h₁ : l₁ ∈ positiveLightCone E) (h₂ : l₂ ∈ positiveLightCone E) :
    lorentzForm l₁ l₂ = 0 ↔ ∃ c : ℝ, 0 < c ∧ l₁ = c • l₂ := by
  refine ⟨fun h0 ↦ ?_, fun ⟨c, _, hc⟩ ↦ by
    rw [hc, lorentzForm_smul_left, lorentzForm_self_eq_zero_of_mem_positiveLightCone h₂, mul_zero]⟩
  have ht₁ := time_pos_of_mem_positiveLightCone h₁
  have ht₂ := time_pos_of_mem_positiveLightCone h₂
  have hinner : ⟪l₁.2, l₂.2⟫_ℝ = l₁.1 * l₂.1 := by rwa [lorentzForm_apply, sub_eq_zero] at h0
  refine ⟨l₁.1 / l₂.1, div_pos ht₁ ht₂, Prod.ext (by simp [div_mul_cancel₀ _ ht₂.ne']) ?_⟩
  apply sub_eq_zero.mp; apply norm_eq_zero.mp; apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real, Prod.smul_snd, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos ht₁ ht₂), norm_snd_eq_fst_of_mem_positiveLightCone h₁,
    norm_snd_eq_fst_of_mem_positiveLightCone h₂, hinner]
  field_simp [ht₂.ne']; ring

/-- Two non-concentric vectors in `positiveLightCone E` have strictly negative Lorentz pairing. -/
theorem lorentzForm_lt_zero_of_areNonConcentric {l₁ l₂ : ℝ × E}
    (h₁ : l₁ ∈ positiveLightCone E) (h₂ : l₂ ∈ positiveLightCone E)
    (hnc : AreNonConcentric l₁ l₂) : lorentzForm l₁ l₂ < 0 :=
  lt_of_le_of_ne (lorentzForm_le_zero_of_mem_positiveLightCone h₁ h₂) fun h0 ↦
    let ⟨c, _, hc⟩ := (lorentzForm_eq_zero_iff_exists_pos_smul h₁ h₂).mp h0; hnc c hc

/-- For `l₁, l₂ ∈ positiveLightCone E`, `lorentzForm l₁ l₂ < 0` iff `AreNonConcentric l₁ l₂`. -/
theorem lorentzForm_lt_zero_iff_areNonConcentric {l₁ l₂ : ℝ × E}
    (h₁ : l₁ ∈ positiveLightCone E) (h₂ : l₂ ∈ positiveLightCone E) :
    lorentzForm l₁ l₂ < 0 ↔ AreNonConcentric l₁ l₂ :=
  ⟨fun hlt c hc ↦ by simp [hc, lorentzForm_self_eq_zero_of_mem_positiveLightCone h₂] at hlt,
    lorentzForm_lt_zero_of_areNonConcentric h₁ h₂⟩

/-- The **horosphere** `{x ∈ hyperboloid E | lorentzForm x l = -1}` polar dual to `l : ℝ × E`. -/
def horosphere (l : ℝ × E) : Set (hyperboloid E) := {x | lorentzForm (x : ℝ × E) l = -1}

lemma horosphere_def (l : ℝ × E) :
    horosphere l = {x : hyperboloid E | lorentzForm (x : ℝ × E) l = -1} := by rfl

@[simp, grind =] theorem mem_horosphere {l : ℝ × E} {x : hyperboloid E} :
    x ∈ horosphere l ↔ lorentzForm (x : ℝ × E) l = -1 := by rfl

/-- The **closed horoball** `{x ∈ hyperboloid E | -1 ≤ lorentzForm x l ∧ lorentzForm x l < 0}`. -/
def horoball (l : ℝ × E) : Set (hyperboloid E) :=
  {x | -1 ≤ lorentzForm (x : ℝ × E) l ∧ lorentzForm (x : ℝ × E) l < 0}

lemma horoball_def (l : ℝ × E) : horoball l =
    {x : hyperboloid E | -1 ≤ lorentzForm (x : ℝ × E) l ∧ lorentzForm (x : ℝ × E) l < 0} := by rfl

@[simp, grind =] theorem mem_horoball {l : ℝ × E} {x : hyperboloid E} :
    x ∈ horoball l ↔ -1 ≤ lorentzForm (x : ℝ × E) l ∧ lorentzForm (x : ℝ × E) l < 0 := by rfl

/-- The **open horoball** `{x ∈ hyperboloid E | -1 < lorentzForm x l ∧ lorentzForm x l < 0}`. -/
def openHoroball (l : ℝ × E) : Set (hyperboloid E) :=
  {x | -1 < lorentzForm (x : ℝ × E) l ∧ lorentzForm (x : ℝ × E) l < 0}

lemma openHoroball_def (l : ℝ × E) : openHoroball l =
    {x : hyperboloid E | -1 < lorentzForm (x : ℝ × E) l ∧ lorentzForm (x : ℝ × E) l < 0} := by rfl

@[simp, grind =] theorem mem_openHoroball {l : ℝ × E} {x : hyperboloid E} :
    x ∈ openHoroball l ↔ -1 < lorentzForm (x : ℝ × E) l ∧ lorentzForm (x : ℝ × E) l < 0 := by rfl

/-- Every horosphere is contained in its closed horoball. -/
theorem horosphere_subset_horoball (l : ℝ × E) : horosphere l ⊆ horoball l :=
  fun _ hx ↦ ⟨(mem_horosphere.mp hx).ge, by linarith [mem_horosphere.mp hx]⟩

/-- Every open horoball is contained in its closed horoball. -/
theorem openHoroball_subset_horoball (l : ℝ × E) : openHoroball l ⊆ horoball l :=
  fun _ hx ↦ ⟨hx.1.le, hx.2⟩
end HorosphereBasic

/-! ### Signed distances and orthogonal projections -/

section SignedDistances
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private theorem mem_hyperboloid_of_lorentzForm_neg {y l : ℝ × E}
    (hl : l ∈ positiveLightCone E) (hyy : lorentzForm y y = -1) (hyl : lorentzForm y l < 0) :
    y ∈ hyperboloid E := by
  have hmink : minkowskiNormSq y = 1 := by linarith [lorentzForm_self y]
  refine mem_hyperboloid.mpr ⟨?_, hmink⟩
  by_contra hle; push Not at hle
  have hy_sq : (-y.1) ^ 2 = 1 + ‖y.2‖ ^ 2 := by rw [minkowskiNormSq_def] at hmink; linarith
  have hlt : ‖y.2‖ < -y.1 := (sq_lt_sq₀ (norm_nonneg y.2) (by linarith)).mp (by linarith)
  have habs : |⟪y.2, l.2⟫_ℝ| ≤ ‖y.2‖ * l.1 := by
    simpa [norm_snd_eq_fst_of_mem_positiveLightCone hl] using abs_real_inner_le_norm y.2 l.2
  have hmul := mul_lt_mul_of_pos_right hlt (time_pos_of_mem_positiveLightCone hl)
  rw [lorentzForm_apply] at hyl; linarith [neg_abs_le ⟪y.2, l.2⟫_ℝ]

private theorem mem_positiveLightCone_of_lorentzForm_neg {l : ℝ × E} {x : hyperboloid E}
    (hll : lorentzForm l l = 0) (hlx : lorentzForm l (x : ℝ × E) < 0) :
    l ∈ positiveLightCone E := by
  have hmink : minkowskiNormSq l = 0 := by linarith [lorentzForm_self l]
  refine mem_positiveLightCone.mpr ⟨?_, hmink⟩
  by_contra hle; push Not at hle
  have hnorm : ‖l.2‖ = -l.1 := by
    rw [minkowskiNormSq_def, sub_eq_zero] at hmink
    exact (sq_eq_sq₀ (norm_nonneg l.2) (by linarith)).mp (by linarith)
  have habs : |⟪l.2, (x : ℝ × E).2⟫_ℝ| ≤ (-l.1) * ‖(x : ℝ × E).2‖ := by
    simpa [hnorm] using abs_real_inner_le_norm l.2 (x : ℝ × E).2
  have hxfc := (TauCeti.mem_futureCone.mp (hyperboloid_subset_futureCone x.property)).le
  have hmul := mul_le_mul_of_nonneg_left hxfc (show 0 ≤ -l.1 by linarith)
  rw [lorentzForm_apply] at hlx; linarith [neg_abs_le ⟪l.2, (x : ℝ × E).2⟫_ℝ]

private theorem exists_unit_tangent_orthogonal (hdim : 2 ≤ Module.rank ℝ E)
    (p : hyperboloid E) (u : ℝ × E) :
    ∃ w : ℝ × E, IsSpacelikeUnit w ∧ lorentzForm (p : ℝ × E) w = 0 ∧ lorentzForm w u = 0 := by
  obtain ⟨e, he⟩ := (Module.le_rank_iff (R := ℝ) (M := E) (n := 2)).mp (by simpa using hdim)
  let φ : E →ₗ[ℝ] ℝ := (lorentzForm u).toLinearMap.comp (tangentLift p).toLinearMap
  have ⟨y, hy_ne, hy_ker⟩ : ∃ y : E, y ≠ 0 ∧ φ y = 0 := by
    by_cases h0 : φ (e 0) = 0
    · exact ⟨e 0, he.ne_zero 0, h0⟩
    · refine ⟨φ (e 1) • e 0 - φ (e 0) • e 1, fun hsub ↦ h0 ?_,
        by rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]⟩
      have hcomb : ∑ i : Fin 2, (![φ (e 1), -φ (e 0)] i) • e i = 0 := by
        rw [Fin.sum_univ_two]; simpa [sub_eq_add_neg, neg_smul] using hsub
      simpa using Fintype.linearIndependent_iff.mp he ![φ (e 1), -φ (e 0)] hcomb 1
  let v : tangent p := ⟨tangentLift p y, tangentLift_mem p y⟩
  have hv_pos : 0 < lorentzForm (v : ℝ × E) v := lorentzForm_self_pos p v
    fun hv0 ↦ hy_ne (by simpa [v] using congrArg (tangentEquiv p) hv0)
  refine ⟨(Real.sqrt (lorentzForm (v : ℝ × E) v))⁻¹ • (v : ℝ × E), ?_, ?_, ?_⟩
  · rw [isSpacelikeUnit_iff, lorentzForm_smul_left, lorentzForm_smul_right, ← mul_assoc,
      ← mul_inv, ← sq, Real.sq_sqrt hv_pos.le, inv_mul_cancel₀ hv_pos.ne']
  · rw [lorentzForm_smul_right, lorentzForm_eq_zero_of_mem_tangent p v.property, mul_zero]
  · have huv : lorentzForm u (v : ℝ × E) = 0 := hy_ker
    rw [lorentzForm_smul_left, lorentzForm_comm (v : ℝ × E) u, huv, mul_zero]

private lemma cosh_log_eq_half_add_inv {s : ℝ} (hs : 0 < s) :
    Real.cosh (Real.log s) = (s + s⁻¹) / 2 := by
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hs]

/-- Points of `hyperboloid E` have strictly negative Lorentz pairing with `positiveLightCone E`. -/
theorem lorentzForm_lt_zero_of_mem_positiveLightCone (x : hyperboloid E) {l : ℝ × E}
    (hl : l ∈ positiveLightCone E) : lorentzForm (x : ℝ × E) l < 0 := by
  have hcs := real_inner_le_norm (x : ℝ × E).2 l.2
  have hxfc := TauCeti.mem_futureCone.mp (hyperboloid_subset_futureCone x.property)
  have hlpos := time_pos_of_mem_positiveLightCone hl
  rw [norm_snd_eq_fst_of_mem_positiveLightCone hl] at hcs
  rw [lorentzForm_apply]; nlinarith

/-- The **signed point–horosphere distance** `log (-lorentzForm x l)` from `x` to `horosphere l`. -/
noncomputable def sdistPointHorosphere (x : hyperboloid E) (l : ℝ × E) : ℝ :=
  Real.log (-lorentzForm (x : ℝ × E) l)

lemma sdistPointHorosphere_def (x : hyperboloid E) (l : ℝ × E) :
    sdistPointHorosphere x l = Real.log (-lorentzForm (x : ℝ × E) l) := by rfl

/-- Exponential formula `lorentzForm x l = -exp (sdistPointHorosphere x l)` for light-cone `l`. -/
theorem lorentzForm_eq_neg_exp_sdistPointHorosphere (x : hyperboloid E) {l : ℝ × E}
    (hl : l ∈ positiveLightCone E) :
    lorentzForm (x : ℝ × E) l = -Real.exp (sdistPointHorosphere x l) := by
  rw [sdistPointHorosphere_def,
    Real.exp_log (neg_pos.mpr (lorentzForm_lt_zero_of_mem_positiveLightCone x hl)), neg_neg]

/-- `0 < sdistPointHorosphere x l` characterizes points strictly outside `horoball l`. -/
theorem sdistPointHorosphere_pos_iff_notMem_horoball (x : hyperboloid E) {l : ℝ × E}
    (hl : l ∈ positiveLightCone E) : 0 < sdistPointHorosphere x l ↔ x ∉ horoball l := by
  have hneg := lorentzForm_lt_zero_of_mem_positiveLightCone x hl
  rw [sdistPointHorosphere_def, Real.log_pos_iff (neg_pos.mpr hneg).le, mem_horoball]
  exact ⟨fun h hmem ↦ by linarith [hmem.1], fun h ↦ by by_contra hle; exact h ⟨by linarith, hneg⟩⟩

/-- `sdistPointHorosphere x l = 0` characterizes membership in `horosphere l`. -/
theorem sdistPointHorosphere_eq_zero_iff_mem_horosphere (x : hyperboloid E) {l : ℝ × E}
    (hl : l ∈ positiveLightCone E) : sdistPointHorosphere x l = 0 ↔ x ∈ horosphere l := by
  have hpos := neg_pos.mpr (lorentzForm_lt_zero_of_mem_positiveLightCone x hl)
  rw [sdistPointHorosphere_def, Real.log_eq_zero, mem_horosphere]
  exact ⟨fun h ↦ by rcases h with h | h | h <;> linarith, fun h ↦ Or.inr (Or.inl (by linarith))⟩

/-- `sdistPointHorosphere x l < 0` characterizes membership in `openHoroball l`. -/
theorem sdistPointHorosphere_neg_iff_mem_openHoroball (x : hyperboloid E) {l : ℝ × E}
    (hl : l ∈ positiveLightCone E) : sdistPointHorosphere x l < 0 ↔ x ∈ openHoroball l := by
  have hneg := lorentzForm_lt_zero_of_mem_positiveLightCone x hl
  rw [sdistPointHorosphere_def, Real.log_neg_iff (neg_pos.mpr hneg), mem_openHoroball]
  exact ⟨fun h ↦ ⟨by linarith, hneg⟩, fun h ↦ by linarith [h.1]⟩

/-- `sdistPointHorosphere x l ≤ 0` characterizes membership in `horoball l`. -/
theorem sdistPointHorosphere_nonpos_iff_mem_horoball (x : hyperboloid E) {l : ℝ × E}
    (hl : l ∈ positiveLightCone E) : sdistPointHorosphere x l ≤ 0 ↔ x ∈ horoball l := by
  have hneg := lorentzForm_lt_zero_of_mem_positiveLightCone x hl
  rw [sdistPointHorosphere_def, Real.log_nonpos_iff (neg_pos.mpr hneg).le, mem_horoball]
  exact ⟨fun h ↦ ⟨by linarith, hneg⟩, fun h ↦ by linarith [h.1]⟩

/-- Horosphere scaling law: multiplying `l` by `exp t` adds `t` to `sdistPointHorosphere x l`. -/
theorem sdistPointHorosphere_smul (x : hyperboloid E) {l : ℝ × E}
    (hl : l ∈ positiveLightCone E) (t : ℝ) :
    sdistPointHorosphere x (Real.exp t • l) = sdistPointHorosphere x l + t := by
  have hs := neg_pos.mpr (lorentzForm_lt_zero_of_mem_positiveLightCone x hl)
  rw [sdistPointHorosphere_def, sdistPointHorosphere_def, lorentzForm_smul_right, ← mul_neg,
    Real.log_mul (Real.exp_pos t).ne' hs.ne', Real.log_exp, add_comm]

private lemma horosphereProj_mem_hyperboloid (x : hyperboloid E) {l : ℝ × E}
    (hl : l ∈ positiveLightCone E) :
    (-lorentzForm (x : ℝ × E) l)⁻¹ • (x : ℝ × E) +
      ((1 - (-lorentzForm (x : ℝ × E) l)⁻¹ ^ 2) / 2) • l ∈ hyperboloid E := by
  set s : ℝ := -lorentzForm (x : ℝ × E) l
  have hs : 0 < s := neg_pos.mpr (lorentzForm_lt_zero_of_mem_positiveLightCone x hl)
  have hxl : lorentzForm (x : ℝ × E) l = -s := by simp [s]
  have hlx : lorentzForm l (x : ℝ × E) = -s := by rw [lorentzForm_comm, hxl]
  have hll := lorentzForm_self_eq_zero_of_mem_positiveLightCone hl
  refine mem_hyperboloid_of_lorentzForm_neg hl ?_ ?_
  · simp only [lorentzForm_add_left, lorentzForm_add_right, lorentzForm_smul_left,
      lorentzForm_smul_right, lorentzForm_self_eq_neg_one, hxl, hlx, hll]; field_simp; ring
  · have hyl : lorentzForm (s⁻¹ • (x : ℝ × E) + ((1 - s⁻¹ ^ 2) / 2) • l) l = -1 := by
      simp only [lorentzForm_add_left, lorentzForm_smul_left, hxl, hll]; field_simp; ring
    linarith

/-- The **orthogonal geodesic projection** of `x : hyperboloid E` onto `horosphere l`. -/
noncomputable def horosphereProj (x : hyperboloid E) {l : ℝ × E}
    (hl : l ∈ positiveLightCone E) : hyperboloid E :=
  ⟨(-lorentzForm (x : ℝ × E) l)⁻¹ • (x : ℝ × E) +
      ((1 - (-lorentzForm (x : ℝ × E) l)⁻¹ ^ 2) / 2) • l, horosphereProj_mem_hyperboloid x hl⟩

@[simp, grind =] theorem coe_horosphereProj (x : hyperboloid E) {l : ℝ × E}
    (hl : l ∈ positiveLightCone E) :
    (horosphereProj x hl : ℝ × E) = (-lorentzForm (x : ℝ × E) l)⁻¹ • (x : ℝ × E) +
      ((1 - (-lorentzForm (x : ℝ × E) l)⁻¹ ^ 2) / 2) • l := by rfl

/-- The geodesic projection `horosphereProj x hl` lies on `horosphere l`. -/
theorem horosphereProj_mem_horosphere (x : hyperboloid E) {l : ℝ × E}
    (hl : l ∈ positiveLightCone E) : horosphereProj x hl ∈ horosphere l := by
  have ha := (lorentzForm_lt_zero_of_mem_positiveLightCone x hl).ne
  rw [mem_horosphere, coe_horosphereProj, lorentzForm_add_left, lorentzForm_smul_left,
    lorentzForm_smul_left, lorentzForm_self_eq_zero_of_mem_positiveLightCone hl, mul_zero, add_zero]
  field_simp

/-- Lorentz pairing of `x` with `horosphereProj x hl` equals `-cosh (sdistPointHorosphere x l)`. -/
theorem lorentzForm_self_horosphereProj (x : hyperboloid E) {l : ℝ × E}
    (hl : l ∈ positiveLightCone E) :
    lorentzForm (x : ℝ × E) (horosphereProj x hl) = -Real.cosh (sdistPointHorosphere x l) := by
  have hneg := lorentzForm_lt_zero_of_mem_positiveLightCone x hl
  have ha := hneg.ne
  rw [coe_horosphereProj, sdistPointHorosphere_def, cosh_log_eq_half_add_inv (neg_pos.mpr hneg),
    lorentzForm_add_right, lorentzForm_smul_right, lorentzForm_smul_right,
    lorentzForm_self_eq_neg_one]
  field_simp; ring

/-- Hyperbolic distance from `x` to `horosphereProj x hl` equals `|sdistPointHorosphere x l|`. -/
@[simp, grind =] theorem hyperboloidDist_horosphereProj (x : hyperboloid E) {l : ℝ × E}
    (hl : l ∈ positiveLightCone E) :
    hyperboloidDist x (horosphereProj x hl) = |sdistPointHorosphere x l| := by
  rw [hyperboloidDist_def, lorentzForm_self_horosphereProj, neg_neg, ← Real.cosh_abs,
    Real.arcosh_cosh (abs_nonneg _)]

/-- **Horosphere distance minimization**: every `z ∈ horosphere l` satisfies
`|sdistPointHorosphere x l| ≤ hyperboloidDist x z`. -/
theorem le_hyperboloidDist_of_mem_horosphere (x : hyperboloid E) {l : ℝ × E}
    (hl : l ∈ positiveLightCone E) {z : hyperboloid E} (hz : z ∈ horosphere l) :
    |sdistPointHorosphere x l| ≤ hyperboloidDist x z := by
  set s : ℝ := -lorentzForm (x : ℝ × E) l
  have hs : 0 < s := neg_pos.mpr (lorentzForm_lt_zero_of_mem_positiveLightCone x hl)
  have hcs := lorentzForm_tangent_sq_le z (tangentProjection z x) (tangentProjection z l)
  rw [lorentzForm_tangentProjection_apply, lorentzForm_tangentProjection_self,
    lorentzForm_tangentProjection_self, lorentzForm_self_eq_neg_one,
    lorentzForm_self_eq_zero_of_mem_positiveLightCone hl, mem_horosphere.mp hz,
    lorentzForm_comm (z : ℝ × E) (x : ℝ × E)] at hcs
  have hcosh_le : Real.cosh |sdistPointHorosphere x l| ≤ Real.cosh (hyperboloidDist x z) := by
    rw [Real.cosh_abs, sdistPointHorosphere_def, cosh_log_eq_half_add_inv hs, cosh_hyperboloidDist,
      div_le_iff₀ two_pos]
    refine le_of_mul_le_mul_right ?_ hs
    have h1 : (s + s⁻¹) * s = lorentzForm (x : ℝ × E) l ^ 2 + 1 := by
      have hs0 : s ≠ 0 := hs.ne'
      have hdef : lorentzForm (x : ℝ × E) l = -s := by simp [s]
      rw [hdef]; field_simp
    nlinarith
  rw [← Real.arcosh_cosh (abs_nonneg _), ← Real.arcosh_cosh (hyperboloidDist_nonneg x z)]
  exact (Real.arcosh_le_arcosh (Real.cosh_pos _) (Real.cosh_pos _)).mpr hcosh_le

/-- **Unique closest point on a horosphere**: for `z ∈ horosphere l`,
`hyperboloidDist x z = |sdistPointHorosphere x l| ↔ z = horosphereProj x hl`. -/
theorem hyperboloidDist_eq_abs_sdistPointHorosphere_iff (x : hyperboloid E) {l : ℝ × E}
    (hl : l ∈ positiveLightCone E) {z : hyperboloid E} (hz : z ∈ horosphere l) :
    hyperboloidDist x z = |sdistPointHorosphere x l| ↔ z = horosphereProj x hl := by
  refine ⟨fun h ↦ (lorentzForm_eq_neg_one_iff z (horosphereProj x hl)).mp ?_,
    fun h ↦ by rw [h, hyperboloidDist_horosphereProj]⟩
  have hneg := lorentzForm_lt_zero_of_mem_positiveLightCone x hl
  have ha := hneg.ne
  have hcosh := congrArg Real.cosh h
  rw [cosh_hyperboloidDist, Real.cosh_abs, sdistPointHorosphere_def,
    cosh_log_eq_half_add_inv (neg_pos.mpr hneg)] at hcosh
  have hzx : lorentzForm (z : ℝ × E) x =
      -((-lorentzForm (x : ℝ × E) l + (-lorentzForm (x : ℝ × E) l)⁻¹) / 2) := by
    rw [lorentzForm_comm]; linarith
  rw [coe_horosphereProj, lorentzForm_add_right, lorentzForm_smul_right, lorentzForm_smul_right,
    hzx, mem_horosphere.mp hz]
  field_simp; ring

/-- **Signed point–hyperplane distance** `arsinh (-lorentzForm x m)` to `hyperboloidGeodesic m`. -/
noncomputable def sdistPointPlane (x : hyperboloid E) (m : ℝ × E) : ℝ :=
  Real.arsinh (-lorentzForm (x : ℝ × E) m)

lemma sdistPointPlane_def (x : hyperboloid E) (m : ℝ × E) :
    sdistPointPlane x m = Real.arsinh (-lorentzForm (x : ℝ × E) m) := by rfl

/-- Hyperbolic sine identity `lorentzForm x m = -sinh (sdistPointPlane x m)`. -/
theorem lorentzForm_eq_neg_sinh_sdistPointPlane (x : hyperboloid E) (m : ℝ × E) :
    lorentzForm (x : ℝ × E) m = -Real.sinh (sdistPointPlane x m) := by
  rw [sdistPointPlane_def, Real.sinh_arsinh, neg_neg]

/-- `sdistPointPlane x m = 0` characterizes membership in `hyperboloidGeodesic m`. -/
theorem sdistPointPlane_eq_zero_iff_mem_hyperboloidGeodesic (x : hyperboloid E) (m : ℝ × E) :
    sdistPointPlane x m = 0 ↔ x ∈ hyperboloidGeodesic m := by
  rw [sdistPointPlane_def, mem_hyperboloidGeodesic]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, neg_zero, Real.arsinh_zero]⟩
  have hs := congrArg Real.sinh h; rw [Real.sinh_arsinh, Real.sinh_zero] at hs; linarith

/-- `0 ≤ sdistPointPlane x m` characterizes membership in `hyperboloidHalfSpace m`. -/
theorem sdistPointPlane_nonneg_iff_mem_hyperboloidHalfSpace (x : hyperboloid E) (m : ℝ × E) :
    0 ≤ sdistPointPlane x m ↔ x ∈ hyperboloidHalfSpace m := by
  rw [sdistPointPlane_def, Real.arsinh_nonneg_iff, neg_nonneg, mem_hyperboloidHalfSpace]

/-- `|sdistPointPlane x m|` equals the hyperbolic distance from `x` to `geodesicProj hm x`. -/
theorem abs_sdistPointPlane_eq_hyperboloidDist_geodesicProj (x : hyperboloid E) {m : ℝ × E}
    (hm : IsSpacelikeUnit m) :
    |sdistPointPlane x m| = hyperboloidDist x (geodesicProj hm x) := by
  rw [sdistPointPlane_def, hyperboloidDist_geodesicProj]
  rcases le_total 0 (lorentzForm (x : ℝ × E) m) with h | h
  · rw [abs_of_nonneg h, abs_of_nonpos (Real.arsinh_nonpos_iff.mpr (by linarith)),
      ← Real.arsinh_neg, neg_neg]
  · rw [abs_of_nonpos h, abs_of_nonneg (Real.arsinh_nonneg_iff.mpr (by linarith))]

/-- The **signed hyperplane–horosphere distance** `log |lorentzForm m l|` between
`hyperboloidGeodesic m` and `horosphere l`. -/
noncomputable def sdistPlaneHorosphere (m l : ℝ × E) : ℝ := Real.log |lorentzForm m l|

lemma sdistPlaneHorosphere_def (m l : ℝ × E) :
    sdistPlaneHorosphere m l = Real.log |lorentzForm m l| := by rfl

/-- Exponential formula `|lorentzForm m l| = exp (sdistPlaneHorosphere m l)` when nonzero. -/
theorem abs_lorentzForm_eq_exp_sdistPlaneHorosphere {m l : ℝ × E} (hml : lorentzForm m l ≠ 0) :
    |lorentzForm m l| = Real.exp (sdistPlaneHorosphere m l) := by
  rw [sdistPlaneHorosphere_def, Real.exp_log (abs_pos.mpr hml)]

/-- Signed exponential formula `lorentzForm m l = ± exp (sdistPlaneHorosphere m l)` when nonzero. -/
theorem lorentzForm_eq_sign_mul_exp_sdistPlaneHorosphere {m l : ℝ × E}
    (hml : lorentzForm m l ≠ 0) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ lorentzForm m l = ε * Real.exp (sdistPlaneHorosphere m l) := by
  have hexp := abs_lorentzForm_eq_exp_sdistPlaneHorosphere hml
  rcases lt_or_gt_of_ne hml with hneg | hpos
  · rw [abs_of_neg hneg] at hexp; exact ⟨-1, Or.inr rfl, by linarith⟩
  · rw [abs_of_pos hpos] at hexp; exact ⟨1, Or.inl rfl, by linarith⟩

/-- Horosphere scaling law for `sdistPlaneHorosphere`: multiplying `l` by `exp t` adds `t`. -/
theorem sdistPlaneHorosphere_smul {m l : ℝ × E} (hml : lorentzForm m l ≠ 0) (t : ℝ) :
    sdistPlaneHorosphere m (Real.exp t • l) = sdistPlaneHorosphere m l + t := by
  rw [sdistPlaneHorosphere_def, sdistPlaneHorosphere_def, lorentzForm_smul_right, abs_mul,
    abs_of_pos (Real.exp_pos t), Real.log_mul (Real.exp_pos t).ne' (abs_pos.mpr hml).ne',
    Real.log_exp, add_comm]

private lemma planeHorosphereProj_mem_hyperboloid {m l : ℝ × E}
    (hm : IsSpacelikeUnit m) (hl : l ∈ positiveLightCone E) (hml : lorentzForm m l ≠ 0) :
    |lorentzForm m l|⁻¹ • (l - lorentzForm m l • m) ∈ hyperboloid E := by
  have hc : 0 < |lorentzForm m l| := abs_pos.mpr hml
  have hlm : lorentzForm l m = lorentzForm m l := lorentzForm_comm l m
  have hmm := isSpacelikeUnit_iff.mp hm
  have hll := lorentzForm_self_eq_zero_of_mem_positiveLightCone hl
  have hsq : lorentzForm m l ^ 2 = |lorentzForm m l| ^ 2 := (sq_abs _).symm
  refine mem_hyperboloid_of_lorentzForm_neg hl ?_ ?_
  · simp only [lorentzForm_smul_left, lorentzForm_smul_right, lorentzForm_sub_left,
      lorentzForm_sub_right, hll, hlm, hmm]; field_simp; linarith
  · have hvl : lorentzForm (|lorentzForm m l|⁻¹ • (l - lorentzForm m l • m)) l =
        -|lorentzForm m l| := by
      simp only [lorentzForm_smul_left, lorentzForm_sub_left, hll]; field_simp; linarith
    linarith

/-- The **closest point** on `hyperboloidGeodesic m` to `horosphere l`. -/
noncomputable def planeHorosphereProj {m l : ℝ × E}
    (hm : IsSpacelikeUnit m) (hl : l ∈ positiveLightCone E) (hml : lorentzForm m l ≠ 0) :
    hyperboloid E :=
  ⟨|lorentzForm m l|⁻¹ • (l - lorentzForm m l • m), planeHorosphereProj_mem_hyperboloid hm hl hml⟩

@[simp, grind =] theorem coe_planeHorosphereProj {m l : ℝ × E}
    (hm : IsSpacelikeUnit m) (hl : l ∈ positiveLightCone E) (hml : lorentzForm m l ≠ 0) :
    (planeHorosphereProj hm hl hml : ℝ × E) =
      |lorentzForm m l|⁻¹ • (l - lorentzForm m l • m) := by rfl

/-- `planeHorosphereProj hm hl hml` lies on `hyperboloidGeodesic m`. -/
theorem planeHorosphereProj_mem_hyperboloidGeodesic {m l : ℝ × E}
    (hm : IsSpacelikeUnit m) (hl : l ∈ positiveLightCone E) (hml : lorentzForm m l ≠ 0) :
    planeHorosphereProj hm hl hml ∈ hyperboloidGeodesic m := by
  rw [mem_hyperboloidGeodesic, coe_planeHorosphereProj, lorentzForm_smul_left,
    lorentzForm_sub_left, lorentzForm_smul_left, lorentzForm_comm l m, isSpacelikeUnit_iff.mp hm,
    mul_one, sub_self, mul_zero]

/-- Lorentz pairing between `planeHorosphereProj hm hl hml` and `l` equals `-|lorentzForm m l|`. -/
theorem lorentzForm_planeHorosphereProj_light {m l : ℝ × E}
    (hm : IsSpacelikeUnit m) (hl : l ∈ positiveLightCone E) (hml : lorentzForm m l ≠ 0) :
    lorentzForm (planeHorosphereProj hm hl hml : ℝ × E) l = -|lorentzForm m l| := by
  have hc : 0 < |lorentzForm m l| := abs_pos.mpr hml
  have hsq : lorentzForm m l ^ 2 = |lorentzForm m l| ^ 2 := (sq_abs _).symm
  rw [coe_planeHorosphereProj, lorentzForm_smul_left, lorentzForm_sub_left,
    lorentzForm_smul_left, lorentzForm_self_eq_zero_of_mem_positiveLightCone hl]
  field_simp; linarith

/-- Point–horosphere signed distance at `planeHorosphereProj` equals `sdistPlaneHorosphere m l`. -/
@[simp, grind =] theorem sdistPointHorosphere_planeHorosphereProj {m l : ℝ × E}
    (hm : IsSpacelikeUnit m) (hl : l ∈ positiveLightCone E) (hml : lorentzForm m l ≠ 0) :
    sdistPointHorosphere (planeHorosphereProj hm hl hml) l = sdistPlaneHorosphere m l := by
  rw [sdistPointHorosphere_def, lorentzForm_planeHorosphereProj_light, neg_neg,
    sdistPlaneHorosphere_def]

private lemma sdistPlaneHorosphere_le_of_mem_geodesic {m l : ℝ × E}
    (hm : IsSpacelikeUnit m) (hl : l ∈ positiveLightCone E) (hml : lorentzForm m l ≠ 0)
    {z : hyperboloid E} (hz : z ∈ hyperboloidGeodesic m) :
    sdistPlaneHorosphere m l ≤ sdistPointHorosphere z l := by
  have hm_t : m ∈ tangent z := by
    rw [mem_tangent]; have h := mem_hyperboloidGeodesic.mp hz; rw [lorentzForm_apply] at h; linarith
  have hcs := lorentzForm_tangent_sq_le z (tangentProjection z l) ⟨m, hm_t⟩
  rw [lorentzForm_tangentProjection, lorentzForm_tangentProjection_self,
    lorentzForm_self_eq_zero_of_mem_positiveLightCone hl, isSpacelikeUnit_iff.mp hm,
    zero_add, mul_one, lorentzForm_comm l m] at hcs
  have hpos := neg_pos.mpr (lorentzForm_lt_zero_of_mem_positiveLightCone z hl)
  have habs : |lorentzForm m l| ≤ -lorentzForm (z : ℝ × E) l :=
    (sq_le_sq.mp (by linarith [neg_sq (lorentzForm (z : ℝ × E) l)])).trans_eq (abs_of_pos hpos)
  exact Real.log_le_log (abs_pos.mpr hml) habs

/-- **Hyperplane–horoball intersection**: `sdistPlaneHorosphere m l ≤ 0` iff
`hyperboloidGeodesic m` meets `horoball l`. -/
theorem sdistPlaneHorosphere_le_zero_iff_nonempty_inter_horoball {m l : ℝ × E}
    (hm : IsSpacelikeUnit m) (hl : l ∈ positiveLightCone E) (hml : lorentzForm m l ≠ 0) :
    sdistPlaneHorosphere m l ≤ 0 ↔ (hyperboloidGeodesic m ∩ horoball l).Nonempty := by
  refine ⟨fun hle ↦ ⟨planeHorosphereProj hm hl hml,
    planeHorosphereProj_mem_hyperboloidGeodesic hm hl hml,
    (sdistPointHorosphere_nonpos_iff_mem_horoball _ hl).mp ?_⟩, fun ⟨z, hzm, hzl⟩ ↦
      (sdistPlaneHorosphere_le_of_mem_geodesic hm hl hml hzm).trans
        ((sdistPointHorosphere_nonpos_iff_mem_horoball z hl).mpr hzl)⟩
  rwa [sdistPointHorosphere_planeHorosphereProj]

/-- **Hyperplane–horosphere intersection** (for `2 ≤ Module.rank ℝ E`):
`sdistPlaneHorosphere m l ≤ 0` iff `hyperboloidGeodesic m` meets `horosphere l`. -/
theorem sdistPlaneHorosphere_le_zero_iff_nonempty_inter_horosphere
    (hdim : 2 ≤ Module.rank ℝ E) {m l : ℝ × E}
    (hm : IsSpacelikeUnit m) (hl : l ∈ positiveLightCone E) (hml : lorentzForm m l ≠ 0) :
    sdistPlaneHorosphere m l ≤ 0 ↔ (hyperboloidGeodesic m ∩ horosphere l).Nonempty := by
  refine ⟨fun hle ↦ ?_, fun ⟨z, hzm, hzl⟩ ↦
    (sdistPlaneHorosphere_le_of_mem_geodesic hm hl hml hzm).trans_eq
      ((sdistPointHorosphere_eq_zero_iff_mem_horosphere z hl).mpr hzl)⟩
  have hc_pos : 0 < |lorentzForm m l| := abs_pos.mpr hml
  have hc_le : |lorentzForm m l| ≤ 1 := by
    rwa [sdistPlaneHorosphere_def, Real.log_nonpos_iff hc_pos.le] at hle
  let p : hyperboloid E := planeHorosphereProj hm hl hml
  obtain ⟨w, hwu, hpw, hwm⟩ := exists_unit_tangent_orthogonal hdim p m
  have hwl : lorentzForm w l = 0 := by
    have hl_eq : l = |lorentzForm m l| • (p : ℝ × E) + lorentzForm m l • m := by
      simp only [p, coe_planeHorosphereProj, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul,
        sub_add_cancel]
    rw [hl_eq, lorentzForm_add_right, lorentzForm_smul_right, lorentzForm_smul_right,
      lorentzForm_comm w p, hpw, hwm, mul_zero, mul_zero, add_zero]
  have ha_ge : 1 ≤ |lorentzForm m l|⁻¹ := (one_le_inv₀ hc_pos).mpr hc_le
  let a : ℝ := |lorentzForm m l|⁻¹
  let b : ℝ := Real.sqrt (a ^ 2 - 1)
  have hwp : lorentzForm w (p : ℝ × E) = 0 := by rw [lorentzForm_comm, hpw]
  have hpm := mem_hyperboloidGeodesic.mp (planeHorosphereProj_mem_hyperboloidGeodesic hm hl hml)
  have hpl := lorentzForm_planeHorosphereProj_light hm hl hml
  let qv : ℝ × E := a • (p : ℝ × E) + b • w
  have hqq : lorentzForm qv qv = -1 := by
    simp only [qv, lorentzForm_add_left, lorentzForm_add_right, lorentzForm_smul_left,
      lorentzForm_smul_right, lorentzForm_self_eq_neg_one, hpw, hwp, isSpacelikeUnit_iff.mp hwu]
    have hb2 : b * b = a ^ 2 - 1 := by rw [← sq, Real.sq_sqrt (by nlinarith)]
    linarith
  have hql : lorentzForm qv l = -1 := by
    simp only [qv, lorentzForm_add_left, lorentzForm_smul_left, p, hpl, hwl, mul_zero, add_zero]
    dsimp only [a]; field_simp
  have hqm : lorentzForm qv m = 0 := by
    simp only [qv, lorentzForm_add_left, lorentzForm_smul_left, p, hpm, hwm, mul_zero, add_zero]
  exact ⟨⟨qv, mem_hyperboloid_of_lorentzForm_neg hl hqq (by linarith)⟩,
    mem_hyperboloidGeodesic.mpr hqm, mem_horosphere.mpr hql⟩

/-- The **signed horosphere–horosphere distance** `log (-lorentzForm l₁ l₂ / 2)`. -/
noncomputable def sdistHorosphere (l₁ l₂ : ℝ × E) : ℝ := Real.log (-lorentzForm l₁ l₂ / 2)

lemma sdistHorosphere_def (l₁ l₂ : ℝ × E) :
    sdistHorosphere l₁ l₂ = Real.log (-lorentzForm l₁ l₂ / 2) := by rfl

/-- Symmetry of `sdistHorosphere`. -/
theorem sdistHorosphere_comm (l₁ l₂ : ℝ × E) :
    sdistHorosphere l₁ l₂ = sdistHorosphere l₂ l₁ := by
  rw [sdistHorosphere_def, sdistHorosphere_def, lorentzForm_comm]

/-- Exponential formula `lorentzForm l₁ l₂ = -2 * exp (sdistHorosphere l₁ l₂)`. -/
theorem lorentzForm_eq_neg_two_mul_exp_sdistHorosphere {l₁ l₂ : ℝ × E}
    (h₁ : l₁ ∈ positiveLightCone E) (h₂ : l₂ ∈ positiveLightCone E)
    (hnc : AreNonConcentric l₁ l₂) :
    lorentzForm l₁ l₂ = -2 * Real.exp (sdistHorosphere l₁ l₂) := by
  have hpos := div_pos (neg_pos.mpr (lorentzForm_lt_zero_of_areNonConcentric h₁ h₂ hnc)) two_pos
  rw [sdistHorosphere_def, Real.exp_log hpos]; ring

/-- Left scaling law for `sdistHorosphere`: multiplying `l₁` by `exp t` adds `t`. -/
theorem sdistHorosphere_smul_left {l₁ l₂ : ℝ × E}
    (h₁ : l₁ ∈ positiveLightCone E) (h₂ : l₂ ∈ positiveLightCone E)
    (hnc : AreNonConcentric l₁ l₂) (t : ℝ) :
    sdistHorosphere (Real.exp t • l₁) l₂ = sdistHorosphere l₁ l₂ + t := by
  have hpos := div_pos (neg_pos.mpr (lorentzForm_lt_zero_of_areNonConcentric h₁ h₂ hnc)) two_pos
  rw [sdistHorosphere_def, sdistHorosphere_def, lorentzForm_smul_left,
    show -(Real.exp t * lorentzForm l₁ l₂) / 2 = Real.exp t * (-lorentzForm l₁ l₂ / 2) by ring,
    Real.log_mul (Real.exp_pos t).ne' hpos.ne', Real.log_exp, add_comm]

/-- Right scaling law for `sdistHorosphere`: multiplying `l₂` by `exp t` adds `t`. -/
theorem sdistHorosphere_smul_right {l₁ l₂ : ℝ × E}
    (h₁ : l₁ ∈ positiveLightCone E) (h₂ : l₂ ∈ positiveLightCone E)
    (hnc : AreNonConcentric l₁ l₂) (t : ℝ) :
    sdistHorosphere l₁ (Real.exp t • l₂) = sdistHorosphere l₁ l₂ + t := by
  rw [sdistHorosphere_comm,
    sdistHorosphere_smul_left h₂ h₁ (hnc.symm (ne_zero_of_mem_positiveLightCone h₂)),
    sdistHorosphere_comm]

private lemma sdistHorosphere_le_add_sdistPointHorosphere {l₁ l₂ : ℝ × E}
    (h₁ : l₁ ∈ positiveLightCone E) (h₂ : l₂ ∈ positiveLightCone E)
    (hnc : AreNonConcentric l₁ l₂) (x : hyperboloid E) :
    sdistHorosphere l₁ l₂ ≤ sdistPointHorosphere x l₁ + sdistPointHorosphere x l₂ := by
  have ha := neg_pos.mpr (lorentzForm_lt_zero_of_mem_positiveLightCone x h₁)
  have hb := neg_pos.mpr (lorentzForm_lt_zero_of_mem_positiveLightCone x h₂)
  have hs := neg_pos.mpr (lorentzForm_lt_zero_of_areNonConcentric h₁ h₂ hnc)
  have hcs := lorentzForm_tangent_sq_le x (tangentProjection x l₁) (tangentProjection x l₂)
  rw [lorentzForm_tangentProjection_apply, lorentzForm_tangentProjection_self,
    lorentzForm_tangentProjection_self, lorentzForm_self_eq_zero_of_mem_positiveLightCone h₁,
    lorentzForm_self_eq_zero_of_mem_positiveLightCone h₂, zero_add, zero_add] at hcs
  rw [sdistHorosphere_def, sdistPointHorosphere_def, sdistPointHorosphere_def,
    ← Real.log_mul ha.ne' hb.ne']
  exact Real.log_le_log (div_pos hs two_pos) (by nlinarith)

private lemma horospherePerpPt_mem_hyperboloid {l₁ l₂ : ℝ × E}
    (h₁ : l₁ ∈ positiveLightCone E) (h₂ : l₂ ∈ positiveLightCone E)
    (hnc : AreNonConcentric l₁ l₂) :
    (-lorentzForm l₁ l₂)⁻¹ • l₂ + (1 / 2 : ℝ) • l₁ ∈ hyperboloid E := by
  set s : ℝ := -lorentzForm l₁ l₂
  have hs : 0 < s := neg_pos.mpr (lorentzForm_lt_zero_of_areNonConcentric h₁ h₂ hnc)
  have h12 : lorentzForm l₁ l₂ = -s := by simp [s]
  have h21 : lorentzForm l₂ l₁ = -s := by rw [lorentzForm_comm, h12]
  have h11 := lorentzForm_self_eq_zero_of_mem_positiveLightCone h₁
  have h22 := lorentzForm_self_eq_zero_of_mem_positiveLightCone h₂
  refine mem_hyperboloid_of_lorentzForm_neg h₁ ?_ ?_
  · simp only [lorentzForm_add_left, lorentzForm_add_right, lorentzForm_smul_left,
      lorentzForm_smul_right, h11, h22, h12, h21]; field_simp; ring
  · have hy1 : lorentzForm (s⁻¹ • l₂ + (1 / 2 : ℝ) • l₁) l₁ = -1 := by
      simp only [lorentzForm_add_left, lorentzForm_smul_left, h11, h21]; field_simp; ring
    linarith

/-- **Common-perpendicular point** on `horosphere l₁` along the geodesic between `l₁` and `l₂`. -/
noncomputable def horospherePerpPt {l₁ l₂ : ℝ × E}
    (h₁ : l₁ ∈ positiveLightCone E) (h₂ : l₂ ∈ positiveLightCone E)
    (hnc : AreNonConcentric l₁ l₂) : hyperboloid E :=
  ⟨(-lorentzForm l₁ l₂)⁻¹ • l₂ + (1 / 2 : ℝ) • l₁, horospherePerpPt_mem_hyperboloid h₁ h₂ hnc⟩

@[simp, grind =] theorem coe_horospherePerpPt {l₁ l₂ : ℝ × E}
    (h₁ : l₁ ∈ positiveLightCone E) (h₂ : l₂ ∈ positiveLightCone E)
    (hnc : AreNonConcentric l₁ l₂) :
    (horospherePerpPt h₁ h₂ hnc : ℝ × E) = (-lorentzForm l₁ l₂)⁻¹ • l₂ + (1 / 2 : ℝ) • l₁ := by rfl

/-- `horospherePerpPt h₁ h₂ hnc` lies on `horosphere l₁`. -/
theorem horospherePerpPt_mem_horosphere {l₁ l₂ : ℝ × E}
    (h₁ : l₁ ∈ positiveLightCone E) (h₂ : l₂ ∈ positiveLightCone E)
    (hnc : AreNonConcentric l₁ l₂) : horospherePerpPt h₁ h₂ hnc ∈ horosphere l₁ := by
  have ha := (lorentzForm_lt_zero_of_areNonConcentric h₁ h₂ hnc).ne
  rw [mem_horosphere, coe_horospherePerpPt, lorentzForm_add_left, lorentzForm_smul_left,
    lorentzForm_smul_left, lorentzForm_self_eq_zero_of_mem_positiveLightCone h₁,
    lorentzForm_comm l₂ l₁, mul_zero, add_zero]
  field_simp

/-- Signed distance from `horospherePerpPt h₁ h₂ hnc` to `horosphere l₂` equals
`sdistHorosphere l₁ l₂`. -/
@[simp, grind =] theorem sdistPointHorosphere_horospherePerpPt {l₁ l₂ : ℝ × E}
    (h₁ : l₁ ∈ positiveLightCone E) (h₂ : l₂ ∈ positiveLightCone E)
    (hnc : AreNonConcentric l₁ l₂) :
    sdistPointHorosphere (horospherePerpPt h₁ h₂ hnc) l₂ = sdistHorosphere l₁ l₂ := by
  rw [sdistPointHorosphere_def, sdistHorosphere_def, coe_horospherePerpPt, lorentzForm_add_left,
    lorentzForm_smul_left, lorentzForm_smul_left,
    lorentzForm_self_eq_zero_of_mem_positiveLightCone h₂]
  congr 1; ring

/-- Distance between opposite common-perpendicular points equals `|sdistHorosphere l₁ l₂|`. -/
theorem hyperboloidDist_horospherePerpPt {l₁ l₂ : ℝ × E}
    (h₁ : l₁ ∈ positiveLightCone E) (h₂ : l₂ ∈ positiveLightCone E)
    (hnc : AreNonConcentric l₁ l₂) :
    hyperboloidDist (horospherePerpPt h₁ h₂ hnc)
        (horospherePerpPt h₂ h₁ (hnc.symm (ne_zero_of_mem_positiveLightCone h₂))) =
      |sdistHorosphere l₁ l₂| := by
  set s : ℝ := -lorentzForm l₁ l₂
  have hs : 0 < s := neg_pos.mpr (lorentzForm_lt_zero_of_areNonConcentric h₁ h₂ hnc)
  have hs0 : s ≠ 0 := hs.ne'
  have h12 : lorentzForm l₁ l₂ = -s := by simp [s]
  have h21 : lorentzForm l₂ l₁ = -s := by rw [lorentzForm_comm, h12]
  have hpair : -lorentzForm (horospherePerpPt h₁ h₂ hnc : ℝ × E)
      (horospherePerpPt h₂ h₁ (hnc.symm (ne_zero_of_mem_positiveLightCone h₂))) =
      Real.cosh |sdistHorosphere l₁ l₂| := by
    rw [Real.cosh_abs, sdistHorosphere_def, cosh_log_eq_half_add_inv (div_pos hs two_pos),
      coe_horospherePerpPt, coe_horospherePerpPt]
    simp only [lorentzForm_add_left, lorentzForm_add_right, lorentzForm_smul_left,
      lorentzForm_smul_right, lorentzForm_self_eq_zero_of_mem_positiveLightCone h₁,
      lorentzForm_self_eq_zero_of_mem_positiveLightCone h₂, h12, h21]
    field_simp; ring
  rw [hyperboloidDist_def, hpair, Real.arcosh_cosh (abs_nonneg _)]

/-- **Horoball intersection**: `sdistHorosphere l₁ l₂ ≤ 0` iff `horoball l₁` meets `horoball l₂`. -/
theorem sdistHorosphere_le_zero_iff_nonempty_inter_horoball {l₁ l₂ : ℝ × E}
    (h₁ : l₁ ∈ positiveLightCone E) (h₂ : l₂ ∈ positiveLightCone E)
    (hnc : AreNonConcentric l₁ l₂) :
    sdistHorosphere l₁ l₂ ≤ 0 ↔ (horoball l₁ ∩ horoball l₂).Nonempty := by
  refine ⟨fun hle ↦ ⟨horospherePerpPt h₁ h₂ hnc,
    horosphere_subset_horoball l₁ (horospherePerpPt_mem_horosphere h₁ h₂ hnc),
    (sdistPointHorosphere_nonpos_iff_mem_horoball _ h₂).mp ?_⟩, fun ⟨x, hx₁, hx₂⟩ ↦ ?_⟩
  · rwa [sdistPointHorosphere_horospherePerpPt]
  · linarith [(sdistPointHorosphere_nonpos_iff_mem_horoball x h₁).mpr hx₁,
      (sdistPointHorosphere_nonpos_iff_mem_horoball x h₂).mpr hx₂,
      sdistHorosphere_le_add_sdistPointHorosphere h₁ h₂ hnc x]

/-- **Horosphere intersection** (for `2 ≤ Module.rank ℝ E`):
`sdistHorosphere l₁ l₂ ≤ 0` iff `horosphere l₁` and `horosphere l₂` intersect. -/
theorem sdistHorosphere_le_zero_iff_nonempty_inter_horosphere
    (hdim : 2 ≤ Module.rank ℝ E) {l₁ l₂ : ℝ × E}
    (h₁ : l₁ ∈ positiveLightCone E) (h₂ : l₂ ∈ positiveLightCone E)
    (hnc : AreNonConcentric l₁ l₂) :
    sdistHorosphere l₁ l₂ ≤ 0 ↔ (horosphere l₁ ∩ horosphere l₂).Nonempty := by
  refine ⟨fun hle ↦ ?_, fun ⟨x, hx₁, hx₂⟩ ↦
    (sdistHorosphere_le_zero_iff_nonempty_inter_horoball h₁ h₂ hnc).mpr
      ⟨x, horosphere_subset_horoball l₁ hx₁, horosphere_subset_horoball l₂ hx₂⟩⟩
  set s : ℝ := -lorentzForm l₁ l₂
  have hs_pos : 0 < s := neg_pos.mpr (lorentzForm_lt_zero_of_areNonConcentric h₁ h₂ hnc)
  have hs_le : s ≤ 2 := by
    have hdiv : s / 2 ≤ 1 := by
      rwa [sdistHorosphere_def, Real.log_nonpos_iff (div_pos hs_pos two_pos).le] at hle
    linarith
  let p : hyperboloid E := horospherePerpPt h₁ h₂ hnc
  obtain ⟨w, hwu, hpw, hw1⟩ := exists_unit_tangent_orthogonal hdim p l₁
  have hw2 : lorentzForm w l₂ = 0 := by
    have hl2 : l₂ = s • ((p : ℝ × E) - (1 / 2 : ℝ) • l₁) := by
      simp only [p, coe_horospherePerpPt, s, add_sub_cancel_right, smul_smul,
        mul_inv_cancel₀ hs_pos.ne', one_smul]
    rw [hl2, lorentzForm_smul_right, lorentzForm_sub_right, lorentzForm_smul_right,
      lorentzForm_comm w p, hpw, hw1, mul_zero, sub_self, mul_zero]
  have h12 : lorentzForm l₁ l₂ = -s := by simp [s]
  have h21 : lorentzForm l₂ l₁ = -s := by rw [lorentzForm_comm, h12]
  have h11 := lorentzForm_self_eq_zero_of_mem_positiveLightCone h₁
  have h22 := lorentzForm_self_eq_zero_of_mem_positiveLightCone h₂
  have h1w : lorentzForm l₁ w = 0 := by rw [lorentzForm_comm, hw1]
  have h2w : lorentzForm l₂ w = 0 := by rw [lorentzForm_comm, hw2]
  have hrad : 0 ≤ 2 * s⁻¹ - 1 := by linarith [(inv_le_inv₀ two_pos hs_pos).mpr hs_le]
  let γ : ℝ := Real.sqrt (2 * s⁻¹ - 1)
  let qv : ℝ × E := s⁻¹ • l₁ + s⁻¹ • l₂ + γ • w
  have hqq : lorentzForm qv qv = -1 := by
    simp only [qv, lorentzForm_add_left, lorentzForm_add_right, lorentzForm_smul_left,
      lorentzForm_smul_right, h11, h22, h12, h21, hw1, hw2, h1w, h2w, isSpacelikeUnit_iff.mp hwu]
    have hγ2 : γ * γ = 2 * s⁻¹ - 1 := by rw [← sq, Real.sq_sqrt hrad]
    have hterm : s⁻¹ * (s⁻¹ * -s) = -s⁻¹ := by field_simp
    linarith
  have hq1 : lorentzForm qv l₁ = -1 := by
    simp only [qv, lorentzForm_add_left, lorentzForm_smul_left, h11, h21, hw1, mul_zero,
      zero_add, add_zero]; field_simp
  have hq2 : lorentzForm qv l₂ = -1 := by
    simp only [qv, lorentzForm_add_left, lorentzForm_smul_left, h22, h12, hw2, mul_zero,
      add_zero]; field_simp
  exact ⟨⟨qv, mem_hyperboloid_of_lorentzForm_neg h₁ hqq (by linarith)⟩,
    mem_horosphere.mpr hq1, mem_horosphere.mpr hq2⟩
end SignedDistances

/-! ### Decorated ideal and semi-ideal triangle horocycle arcs -/

section HorocycleArcs
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- The **squared horocycle arc length** at ideal vertex `lA` in the decorated ideal triangle
`(lA, lB, lC)`, defined intrinsically as the Lorentz squared chord length on `horosphere lA`. -/
noncomputable def idealTriangleHorocycleArcSq (lA lB lC : ℝ × E) : ℝ :=
  let pB := (-lorentzForm lA lB)⁻¹ • lB + (1 / 2 : ℝ) • lA
  let pC := (-lorentzForm lA lC)⁻¹ • lC + (1 / 2 : ℝ) • lA
  lorentzForm (pB - pC) (pB - pC)

lemma idealTriangleHorocycleArcSq_def (lA lB lC : ℝ × E) :
    idealTriangleHorocycleArcSq lA lB lC = lorentzForm
      (((-lorentzForm lA lB)⁻¹ • lB + (1 / 2 : ℝ) • lA) -
        ((-lorentzForm lA lC)⁻¹ • lC + (1 / 2 : ℝ) • lA))
      (((-lorentzForm lA lB)⁻¹ • lB + (1 / 2 : ℝ) • lA) -
        ((-lorentzForm lA lC)⁻¹ • lC + (1 / 2 : ℝ) • lA)) := by rfl

/-- Symmetry of `idealTriangleHorocycleArcSq` in the two opposite ideal vertices. -/
theorem idealTriangleHorocycleArcSq_comm_right (lA lB lC : ℝ × E) :
    idealTriangleHorocycleArcSq lA lB lC = idealTriangleHorocycleArcSq lA lC lB := by
  rw [idealTriangleHorocycleArcSq_def, idealTriangleHorocycleArcSq_def,
    ← neg_sub ((-lorentzForm lA lC)⁻¹ • lC + (1 / 2 : ℝ) • lA),
    lorentzForm_neg_left, map_neg, neg_neg]

/-- `idealTriangleHorocycleArcSq` equals the Lorentz square norm between `horospherePerpPt`s. -/
theorem idealTriangleHorocycleArcSq_eq_perpPt {lA lB lC : ℝ × E}
    (hA : lA ∈ positiveLightCone E) (hB : lB ∈ positiveLightCone E)
    (hC : lC ∈ positiveLightCone E) (hAB : AreNonConcentric lA lB)
    (hAC : AreNonConcentric lA lC) :
    idealTriangleHorocycleArcSq lA lB lC =
      lorentzForm ((horospherePerpPt hA hB hAB : ℝ × E) - (horospherePerpPt hA hC hAC : ℝ × E))
        ((horospherePerpPt hA hB hAB : ℝ × E) - (horospherePerpPt hA hC hAC : ℝ × E)) := by
  rw [idealTriangleHorocycleArcSq_def, coe_horospherePerpPt, coe_horospherePerpPt]

/-- Lorentz-form ratio formula for the squared horocycle arc length of an ideal triangle. -/
theorem idealTriangleHorocycleArcSq_eq_lorentzForm_div (lA : ℝ × E) {lB lC : ℝ × E}
    (hB : lB ∈ positiveLightCone E) (hC : lC ∈ positiveLightCone E) :
    idealTriangleHorocycleArcSq lA lB lC =
      -2 * lorentzForm lB lC / (lorentzForm lA lB * lorentzForm lA lC) := by
  rw [idealTriangleHorocycleArcSq_def, add_sub_add_right_eq_sub]
  simp only [lorentzForm_sub_left, lorentzForm_sub_right, lorentzForm_smul_left,
    lorentzForm_smul_right, lorentzForm_self_eq_zero_of_mem_positiveLightCone hB,
    lorentzForm_self_eq_zero_of_mem_positiveLightCone hC, lorentzForm_comm lC lB]
  rw [div_eq_mul_inv, mul_inv, inv_neg, inv_neg]; ring

/-- **Decorated ideal triangle horocycle-arc formula**:
`idealTriangleHorocycleArcSq lA lB lC = exp (sdist lB lC - sdist lA lC - sdist lA lB)`. -/
theorem idealTriangleHorocycleArcSq_eq_exp {lA lB lC : ℝ × E}
    (hA : lA ∈ positiveLightCone E) (hB : lB ∈ positiveLightCone E)
    (hC : lC ∈ positiveLightCone E) (hAB : AreNonConcentric lA lB)
    (hAC : AreNonConcentric lA lC) (hBC : AreNonConcentric lB lC) :
    idealTriangleHorocycleArcSq lA lB lC =
      Real.exp (sdistHorosphere lB lC - sdistHorosphere lA lC - sdistHorosphere lA lB) := by
  rw [idealTriangleHorocycleArcSq_eq_lorentzForm_div lA hB hC,
    lorentzForm_eq_neg_two_mul_exp_sdistHorosphere hB hC hBC,
    lorentzForm_eq_neg_two_mul_exp_sdistHorosphere hA hB hAB,
    lorentzForm_eq_neg_two_mul_exp_sdistHorosphere hA hC hAC, Real.exp_sub, Real.exp_sub]
  field_simp

/-- Positivity of `idealTriangleHorocycleArcSq` for pairwise non-concentric ideal vertices. -/
theorem idealTriangleHorocycleArcSq_pos {lA lB lC : ℝ × E}
    (hA : lA ∈ positiveLightCone E) (hB : lB ∈ positiveLightCone E)
    (hC : lC ∈ positiveLightCone E) (hAB : AreNonConcentric lA lB)
    (hAC : AreNonConcentric lA lC) (hBC : AreNonConcentric lB lC) :
    0 < idealTriangleHorocycleArcSq lA lB lC := by
  rw [idealTriangleHorocycleArcSq_eq_exp hA hB hC hAB hAC hBC]; exact Real.exp_pos _

/-- The **semi-ideal ray light-cone vector** `2 • xC - exp (-sdistPointHorosphere xC lA) • lA`,
polar dual to the horosphere through `xC` centered at the ideal endpoint of the ray `lA → xC`. -/
noncomputable def semiIdealRayLightVec (xC : hyperboloid E) (lA : ℝ × E) : ℝ × E :=
  (2 : ℝ) • (xC : ℝ × E) - Real.exp (-sdistPointHorosphere xC lA) • lA

lemma semiIdealRayLightVec_def (xC : hyperboloid E) (lA : ℝ × E) :
    semiIdealRayLightVec xC lA =
      (2 : ℝ) • (xC : ℝ × E) - Real.exp (-sdistPointHorosphere xC lA) • lA := by rfl

/-- The horosphere polar dual to `semiIdealRayLightVec xC lA` passes through `xC`. -/
theorem lorentzForm_semiIdealRayLightVec_point (xC : hyperboloid E) {lA : ℝ × E}
    (hA : lA ∈ positiveLightCone E) :
    lorentzForm (semiIdealRayLightVec xC lA) (xC : ℝ × E) = -1 := by
  rw [semiIdealRayLightVec_def, lorentzForm_sub_left, lorentzForm_smul_left, lorentzForm_smul_left,
    lorentzForm_self_eq_neg_one, lorentzForm_comm lA xC,
    lorentzForm_eq_neg_exp_sdistPointHorosphere xC hA, Real.exp_neg]
  field_simp; ring

/-- Lorentz pairing of `semiIdealRayLightVec xC lA` with `lA` equals
`-2 * exp (sdistPointHorosphere xC lA)`. -/
theorem lorentzForm_semiIdealRayLightVec_left (xC : hyperboloid E) {lA : ℝ × E}
    (hA : lA ∈ positiveLightCone E) :
    lorentzForm (semiIdealRayLightVec xC lA) lA = -2 * Real.exp (sdistPointHorosphere xC lA) := by
  rw [semiIdealRayLightVec_def, lorentzForm_sub_left, lorentzForm_smul_left, lorentzForm_smul_left,
    lorentzForm_eq_neg_exp_sdistPointHorosphere xC hA,
    lorentzForm_self_eq_zero_of_mem_positiveLightCone hA]; ring

/-- `semiIdealRayLightVec xC lA` lies in `positiveLightCone E`. -/
theorem semiIdealRayLightVec_mem_positiveLightCone (xC : hyperboloid E) {lA : ℝ × E}
    (hA : lA ∈ positiveLightCone E) : semiIdealRayLightVec xC lA ∈ positiveLightCone E := by
  have hll : lorentzForm (semiIdealRayLightVec xC lA) (semiIdealRayLightVec xC lA) = 0 := by
    rw [semiIdealRayLightVec_def]
    simp only [lorentzForm_sub_left, lorentzForm_sub_right, lorentzForm_smul_left,
      lorentzForm_smul_right, lorentzForm_self_eq_neg_one,
      lorentzForm_self_eq_zero_of_mem_positiveLightCone hA, lorentzForm_comm lA xC,
      lorentzForm_eq_neg_exp_sdistPointHorosphere xC hA, Real.exp_neg]
    field_simp; ring
  exact mem_positiveLightCone_of_lorentzForm_neg hll
    (by linarith [lorentzForm_semiIdealRayLightVec_point xC hA])

/-- `lA` and `semiIdealRayLightVec xC lA` are non-concentric. -/
theorem areNonConcentric_left_semiIdealRayLightVec (xC : hyperboloid E) {lA : ℝ × E}
    (hA : lA ∈ positiveLightCone E) : AreNonConcentric lA (semiIdealRayLightVec xC lA) := by
  refine (lorentzForm_lt_zero_iff_areNonConcentric hA
    (semiIdealRayLightVec_mem_positiveLightCone xC hA)).mp ?_
  rw [lorentzForm_comm, lorentzForm_semiIdealRayLightVec_left xC hA]
  linarith [Real.exp_pos (sdistPointHorosphere xC lA)]

/-- Lorentz pairing of `semiIdealRayLightVec xC lA` with a second non-concentric vertex `lB`. -/
theorem lorentzForm_semiIdealRayLightVec_right (xC : hyperboloid E) {lA lB : ℝ × E}
    (hA : lA ∈ positiveLightCone E) (hB : lB ∈ positiveLightCone E)
    (hAB : AreNonConcentric lA lB) :
    lorentzForm (semiIdealRayLightVec xC lA) lB =
      -2 * (Real.exp (sdistPointHorosphere xC lB) -
        Real.exp (sdistHorosphere lA lB - sdistPointHorosphere xC lA)) := by
  rw [semiIdealRayLightVec_def, lorentzForm_sub_left, lorentzForm_smul_left, lorentzForm_smul_left,
    lorentzForm_eq_neg_exp_sdistPointHorosphere xC hB,
    lorentzForm_eq_neg_two_mul_exp_sdistHorosphere hA hB hAB, Real.exp_sub, Real.exp_neg]; ring

/-- **Semi-ideal triangle horocycle-arc formula**: for ideal vertices `lA, lB` and finite vertex
`xC`, the squared horocycle arc length at `lA` equals
`exp (sdistPointHorosphere xC lB - sdistPointHorosphere xC lA - sdistHorosphere lA lB) -
  exp (-2 * sdistPointHorosphere xC lA)`. -/
theorem semiIdealTriangle_horocycleArcSq_eq (xC : hyperboloid E) {lA lB : ℝ × E}
    (hA : lA ∈ positiveLightCone E) (hB : lB ∈ positiveLightCone E)
    (hAB : AreNonConcentric lA lB) :
    idealTriangleHorocycleArcSq lA lB (semiIdealRayLightVec xC lA) =
      Real.exp (sdistPointHorosphere xC lB - sdistPointHorosphere xC lA - sdistHorosphere lA lB) -
        Real.exp (-2 * sdistPointHorosphere xC lA) := by
  rw [idealTriangleHorocycleArcSq_eq_lorentzForm_div lA hB
      (semiIdealRayLightVec_mem_positiveLightCone xC hA),
    lorentzForm_comm lB (semiIdealRayLightVec xC lA),
    lorentzForm_comm lA (semiIdealRayLightVec xC lA),
    lorentzForm_semiIdealRayLightVec_right xC hA hB hAB,
    lorentzForm_eq_neg_two_mul_exp_sdistHorosphere hA hB hAB,
    lorentzForm_semiIdealRayLightVec_left xC hA,
    show -2 * sdistPointHorosphere xC lA = -(sdistPointHorosphere xC lA +
      sdistPointHorosphere xC lA) by ring,
    Real.exp_sub, Real.exp_sub, Real.exp_sub, Real.exp_neg, Real.exp_add]
  field_simp
end HorocycleArcs

/-! ### Canonical embedding `ℍ² ↪ ℍ³` and concrete witnesses -/

section EmbedH2ToH3
private lemma lorentzForm_fin2 (u v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    lorentzForm u v = u.2 0 * v.2 0 + u.2 1 * v.2 1 - u.1 * v.1 := by
  rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma lorentzForm_fin3 (u v : ℝ × EuclideanSpace ℝ (Fin 3)) :
    lorentzForm u v = u.2 0 * v.2 0 + u.2 1 * v.2 1 + u.2 2 * v.2 2 - u.1 * v.1 := by
  rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

/-- Canonical linear embedding `(ℝ × ℝ²) →ₗ[ℝ] (ℝ × ℝ³)` inserting `0` at coordinate `2`. -/
def embedH2ToH3 : (ℝ × EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin 3)) where
  toFun v := (v.1, WithLp.toLp 2 ![v.2 0, v.2 1, 0])
  map_add' _ _ := Prod.ext rfl (by ext i; fin_cases i <;> simp)
  map_smul' _ _ := Prod.ext rfl (by ext i; fin_cases i <;> simp)

lemma embedH2ToH3_def (v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    embedH2ToH3 v = (v.1, WithLp.toLp 2 ![v.2 0, v.2 1, 0]) := by rfl

@[simp, grind =] theorem embedH2ToH3_fst (v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    (embedH2ToH3 v).1 = v.1 := by rfl

@[simp, grind =] theorem embedH2ToH3_snd_zero (v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    (embedH2ToH3 v).2 0 = v.2 0 := by rfl

@[simp, grind =] theorem embedH2ToH3_snd_one (v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    (embedH2ToH3 v).2 1 = v.2 1 := by rfl

@[simp, grind =] theorem embedH2ToH3_snd_two (v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    (embedH2ToH3 v).2 2 = 0 := by rfl

/-- Injectivity of `embedH2ToH3`. -/
theorem embedH2ToH3_injective : Function.Injective embedH2ToH3 := fun _ _ huv ↦
  Prod.ext (congrArg (fun w : ℝ × EuclideanSpace ℝ (Fin 3) ↦ w.1) huv) (by
    ext i; fin_cases i
    · exact congrArg (fun w : ℝ × EuclideanSpace ℝ (Fin 3) ↦ w.2 0) huv
    · exact congrArg (fun w : ℝ × EuclideanSpace ℝ (Fin 3) ↦ w.2 1) huv)

/-- `embedH2ToH3` preserves `TauCeti.lorentzForm`. -/
@[grind =] theorem lorentzForm_embedH2ToH3 (u v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    lorentzForm (embedH2ToH3 u) (embedH2ToH3 v) = lorentzForm u v := by
  rw [lorentzForm_fin3, lorentzForm_fin2]; simp

/-- `embedH2ToH3` preserves `TauCeti.minkowskiNormSq`. -/
@[simp, grind =] theorem minkowskiNormSq_embedH2ToH3 (v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    minkowskiNormSq (embedH2ToH3 v) = minkowskiNormSq v := by
  have h1 := lorentzForm_self (embedH2ToH3 v)
  rw [lorentzForm_embedH2ToH3] at h1; linarith [lorentzForm_self v]

/-- `embedH2ToH3` reflects and preserves membership in `TauCeti.hyperboloid`. -/
theorem embedH2ToH3_mem_hyperboloid_iff {v : ℝ × EuclideanSpace ℝ (Fin 2)} :
    embedH2ToH3 v ∈ hyperboloid (EuclideanSpace ℝ (Fin 3)) ↔
      v ∈ hyperboloid (EuclideanSpace ℝ (Fin 2)) := by
  rw [mem_hyperboloid, mem_hyperboloid, embedH2ToH3_fst, minkowskiNormSq_embedH2ToH3]

/-- Canonical totally geodesic embedding of the hyperbolic plane into hyperbolic `3`-space. -/
def embedHyperboloidH2ToH3 (x : hyperboloid (EuclideanSpace ℝ (Fin 2))) :
    hyperboloid (EuclideanSpace ℝ (Fin 3)) :=
  ⟨embedH2ToH3 x, embedH2ToH3_mem_hyperboloid_iff.mpr x.property⟩

@[simp, grind =] theorem coe_embedHyperboloidH2ToH3 (x : hyperboloid (EuclideanSpace ℝ (Fin 2))) :
    (embedHyperboloidH2ToH3 x : ℝ × EuclideanSpace ℝ (Fin 3)) = embedH2ToH3 x := by rfl

/-- `embedHyperboloidH2ToH3` preserves `hyperboloidDist`. -/
@[simp, grind =] theorem hyperboloidDist_embedHyperboloidH2ToH3
    (x y : hyperboloid (EuclideanSpace ℝ (Fin 2))) :
    hyperboloidDist (embedHyperboloidH2ToH3 x) (embedHyperboloidH2ToH3 y) =
      hyperboloidDist x y := by
  rw [hyperboloidDist_def, hyperboloidDist_def, coe_embedHyperboloidH2ToH3,
    coe_embedHyperboloidH2ToH3, lorentzForm_embedH2ToH3]

/-- `embedH2ToH3` reflects and preserves membership in `positiveLightCone`. -/
theorem embedH2ToH3_mem_positiveLightCone_iff {v : ℝ × EuclideanSpace ℝ (Fin 2)} :
    embedH2ToH3 v ∈ positiveLightCone (EuclideanSpace ℝ (Fin 3)) ↔
      v ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2)) := by
  rw [mem_positiveLightCone, mem_positiveLightCone, embedH2ToH3_fst, minkowskiNormSq_embedH2ToH3]

/-- `embedH2ToH3` reflects and preserves `IsSpacelikeUnit`. -/
theorem isSpacelikeUnit_embedH2ToH3_iff {v : ℝ × EuclideanSpace ℝ (Fin 2)} :
    IsSpacelikeUnit (embedH2ToH3 v) ↔ IsSpacelikeUnit v := by
  rw [isSpacelikeUnit_iff, isSpacelikeUnit_iff, lorentzForm_embedH2ToH3]

/-- `embedH2ToH3` reflects and preserves `AreNonConcentric`. -/
theorem areNonConcentric_embedH2ToH3_iff {u v : ℝ × EuclideanSpace ℝ (Fin 2)} :
    AreNonConcentric (embedH2ToH3 u) (embedH2ToH3 v) ↔ AreNonConcentric u v :=
  ⟨fun h c hc ↦ h c (by rw [hc, map_smul]),
    fun h c hc ↦ h c (embedH2ToH3_injective (by rwa [map_smul]))⟩

/-- `embedH2ToH3` preserves `sdistPointHorosphere`. -/
@[simp, grind =] theorem sdistPointHorosphere_embedH2ToH3
    (x : hyperboloid (EuclideanSpace ℝ (Fin 2))) (l : ℝ × EuclideanSpace ℝ (Fin 2)) :
    sdistPointHorosphere (embedHyperboloidH2ToH3 x) (embedH2ToH3 l) =
      sdistPointHorosphere x l := by
  rw [sdistPointHorosphere_def, sdistPointHorosphere_def, coe_embedHyperboloidH2ToH3,
    lorentzForm_embedH2ToH3]

/-- `embedH2ToH3` preserves `sdistPointPlane`. -/
@[simp, grind =] theorem sdistPointPlane_embedH2ToH3
    (x : hyperboloid (EuclideanSpace ℝ (Fin 2))) (m : ℝ × EuclideanSpace ℝ (Fin 2)) :
    sdistPointPlane (embedHyperboloidH2ToH3 x) (embedH2ToH3 m) = sdistPointPlane x m := by
  rw [sdistPointPlane_def, sdistPointPlane_def, coe_embedHyperboloidH2ToH3,
    lorentzForm_embedH2ToH3]

/-- `embedH2ToH3` preserves `sdistPlaneHorosphere`. -/
@[simp, grind =] theorem sdistPlaneHorosphere_embedH2ToH3
    (m l : ℝ × EuclideanSpace ℝ (Fin 2)) :
    sdistPlaneHorosphere (embedH2ToH3 m) (embedH2ToH3 l) = sdistPlaneHorosphere m l := by
  rw [sdistPlaneHorosphere_def, sdistPlaneHorosphere_def, lorentzForm_embedH2ToH3]

/-- `embedH2ToH3` preserves `sdistHorosphere`. -/
@[simp, grind =] theorem sdistHorosphere_embedH2ToH3
    (l₁ l₂ : ℝ × EuclideanSpace ℝ (Fin 2)) :
    sdistHorosphere (embedH2ToH3 l₁) (embedH2ToH3 l₂) = sdistHorosphere l₁ l₂ := by
  rw [sdistHorosphere_def, sdistHorosphere_def, lorentzForm_embedH2ToH3]

/-- `embedH2ToH3` preserves `idealTriangleHorocycleArcSq`. -/
@[simp, grind =] theorem idealTriangleHorocycleArcSq_embedH2ToH3
    (lA lB lC : ℝ × EuclideanSpace ℝ (Fin 2)) :
    idealTriangleHorocycleArcSq (embedH2ToH3 lA) (embedH2ToH3 lB) (embedH2ToH3 lC) =
      idealTriangleHorocycleArcSq lA lB lC := by
  simp only [idealTriangleHorocycleArcSq_def, lorentzForm_embedH2ToH3, ← map_smul, ← map_add,
    ← map_sub]

/-- The **unit spacelike normal** `(0, (0, 0, 1))` to `embedH2ToH3` in `ℝ × ℝ³`. -/
def unitNormalH2 : ℝ × EuclideanSpace ℝ (Fin 3) := (0, WithLp.toLp 2 ![0, 0, 1])

lemma unitNormalH2_def : unitNormalH2 = (0, WithLp.toLp 2 ![0, 0, 1]) := by rfl

@[simp, grind =] theorem unitNormalH2_fst : unitNormalH2.1 = 0 := by rfl

@[simp, grind =] theorem unitNormalH2_snd_zero : unitNormalH2.2 0 = 0 := by rfl

@[simp, grind =] theorem unitNormalH2_snd_one : unitNormalH2.2 1 = 0 := by rfl

@[simp, grind =] theorem unitNormalH2_snd_two : unitNormalH2.2 2 = 1 := by rfl

/-- `unitNormalH2` is a unit spacelike normal. -/
theorem isSpacelikeUnit_unitNormalH2 : IsSpacelikeUnit unitNormalH2 := by
  rw [isSpacelikeUnit_iff, lorentzForm_fin3]; simp

/-- Every vector in the image of `embedH2ToH3` is Lorentz-orthogonal to `unitNormalH2`. -/
@[grind =] theorem lorentzForm_embedH2ToH3_unitNormalH2
    (v : ℝ × EuclideanSpace ℝ (Fin 2)) : lorentzForm (embedH2ToH3 v) unitNormalH2 = 0 := by
  rw [lorentzForm_fin3]; simp

/-- Every point of `embedHyperboloidH2ToH3` lies in `hyperboloidGeodesic unitNormalH2`. -/
theorem embedHyperboloidH2ToH3_mem_hyperboloidGeodesic_unitNormalH2
    (x : hyperboloid (EuclideanSpace ℝ (Fin 2))) :
    embedHyperboloidH2ToH3 x ∈ hyperboloidGeodesic unitNormalH2 := by
  rw [mem_hyperboloidGeodesic, coe_embedHyperboloidH2ToH3, lorentzForm_embedH2ToH3_unitNormalH2]

private lemma mem_positiveLightCone_fin2 {t x y : ℝ} (ht : 0 < t) (hsq : t ^ 2 = x ^ 2 + y ^ 2) :
    (t, WithLp.toLp 2 ![x, y]) ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2)) := by
  refine mem_positiveLightCone.mpr ⟨ht, ?_⟩
  have h := lorentzForm_self (t, WithLp.toLp 2 ![x, y])
  rw [lorentzForm_fin2] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  linarith [sq x, sq y, sq t]

private lemma mem_hyperboloid_fin2 {t x y : ℝ} (ht : 0 < t) (hsq : t ^ 2 - (x ^ 2 + y ^ 2) = 1) :
    (t, WithLp.toLp 2 ![x, y]) ∈ hyperboloid (EuclideanSpace ℝ (Fin 2)) := by
  refine mem_hyperboloid.mpr ⟨ht, ?_⟩
  have h := lorentzForm_self (t, WithLp.toLp 2 ![x, y])
  rw [lorentzForm_fin2] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  linarith [sq x, sq y, sq t]

/-- Positive non-vacuity witness for `positiveLightCone` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_mem_positiveLightCone_fin2 :
    ∃ l : ℝ × EuclideanSpace ℝ (Fin 2), l ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2)) :=
  ⟨(1, WithLp.toLp 2 ![1, 0]), mem_positiveLightCone_fin2 one_pos (by norm_num)⟩

/-- Negative non-tautology witness for `positiveLightCone` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_notMem_positiveLightCone_fin2 :
    ∃ l : ℝ × EuclideanSpace ℝ (Fin 2), l ∉ positiveLightCone (EuclideanSpace ℝ (Fin 2)) :=
  ⟨(1, WithLp.toLp 2 ![0, 0]), fun h ↦ by
    have h0 := lorentzForm_self_eq_zero_of_mem_positiveLightCone h
    rw [lorentzForm_fin2] at h0; norm_num at h0⟩

/-- Positive non-vacuity witness for `positiveLightCone` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem exists_mem_positiveLightCone_fin3 :
    ∃ l : ℝ × EuclideanSpace ℝ (Fin 3), l ∈ positiveLightCone (EuclideanSpace ℝ (Fin 3)) :=
  let ⟨l, hl⟩ := exists_mem_positiveLightCone_fin2
  ⟨embedH2ToH3 l, embedH2ToH3_mem_positiveLightCone_iff.mpr hl⟩

/-- Positive non-vacuity witness for `AreNonConcentric` on `positiveLightCone` in dimension `2`. -/
theorem exists_areNonConcentric_fin2 :
    ∃ l₁ l₂ : ℝ × EuclideanSpace ℝ (Fin 2),
      l₁ ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2)) ∧
      l₂ ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2)) ∧ AreNonConcentric l₁ l₂ := by
  have h₁ := mem_positiveLightCone_fin2 (x := 1) (y := 0) one_pos (by norm_num)
  have h₂ := mem_positiveLightCone_fin2 (x := -1) (y := 0) one_pos (by norm_num)
  refine ⟨_, _, h₁, h₂, (lorentzForm_lt_zero_iff_areNonConcentric h₁ h₂).mp ?_⟩
  rw [lorentzForm_fin2]; norm_num

/-- Negative non-tautology witness for `AreNonConcentric` on distinct light-cone vectors. -/
theorem exists_not_areNonConcentric_fin2 :
    ∃ l₁ l₂ : ℝ × EuclideanSpace ℝ (Fin 2),
      l₁ ≠ l₂ ∧ l₁ ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2)) ∧
      l₂ ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2)) ∧ ¬ AreNonConcentric l₁ l₂ := by
  let l : ℝ × EuclideanSpace ℝ (Fin 2) := (1, WithLp.toLp 2 ![1, 0])
  have hl := mem_positiveLightCone_fin2 (x := 1) (y := 0) one_pos (by norm_num)
  refine ⟨(2 : ℝ) • l, l, fun h ↦ ?_, smul_mem_positiveLightCone two_pos hl, hl,
    fun hnc ↦ hnc 2 rfl⟩
  have h1 := congrArg Prod.fst h; norm_num [l] at h1

/-- Witness for pairwise `AreNonConcentric` and `0 < idealTriangleHorocycleArcSq` in `ℍ³`. -/
theorem exists_idealTriangleHorocycleArcSq_pos_fin3 :
    ∃ lA lB lC : ℝ × EuclideanSpace ℝ (Fin 3),
      lA ∈ positiveLightCone (EuclideanSpace ℝ (Fin 3)) ∧
      lB ∈ positiveLightCone (EuclideanSpace ℝ (Fin 3)) ∧
      lC ∈ positiveLightCone (EuclideanSpace ℝ (Fin 3)) ∧
      AreNonConcentric lA lB ∧ AreNonConcentric lA lC ∧ AreNonConcentric lB lC ∧
      0 < idealTriangleHorocycleArcSq lA lB lC := by
  have hA := embedH2ToH3_mem_positiveLightCone_iff.mpr
    (mem_positiveLightCone_fin2 (x := 1) (y := 0) one_pos (by norm_num))
  have hB := embedH2ToH3_mem_positiveLightCone_iff.mpr
    (mem_positiveLightCone_fin2 (x := -1) (y := 0) one_pos (by norm_num))
  have hC := embedH2ToH3_mem_positiveLightCone_iff.mpr
    (mem_positiveLightCone_fin2 (x := 0) (y := 1) one_pos (by norm_num))
  have hAB : AreNonConcentric _ _ := (lorentzForm_lt_zero_iff_areNonConcentric hA hB).mp
    (by rw [lorentzForm_embedH2ToH3, lorentzForm_fin2]; norm_num)
  have hAC : AreNonConcentric _ _ := (lorentzForm_lt_zero_iff_areNonConcentric hA hC).mp
    (by rw [lorentzForm_embedH2ToH3, lorentzForm_fin2]; norm_num)
  have hBC : AreNonConcentric _ _ := (lorentzForm_lt_zero_iff_areNonConcentric hB hC).mp
    (by rw [lorentzForm_embedH2ToH3, lorentzForm_fin2]; norm_num)
  exact ⟨_, _, _, hA, hB, hC, hAB, hAC, hBC, idealTriangleHorocycleArcSq_pos hA hB hC hAB hAC hBC⟩

/-- Concrete witnesses on `hyperboloid (EuclideanSpace ℝ (Fin 2))` showing `horosphere`,
`openHoroball`, and the complement of `horoball` are all simultaneously nonempty. -/
theorem exists_horosphere_openHoroball_and_exterior_fin2 :
    ∃ (l : ℝ × EuclideanSpace ℝ (Fin 2))
      (xOn xIn xOut : hyperboloid (EuclideanSpace ℝ (Fin 2))),
      l ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2)) ∧
      xOn ∈ horosphere l ∧ xIn ∈ openHoroball l ∧ xOut ∉ horoball l := by
  have hl := mem_positiveLightCone_fin2 (x := 1) (y := 0) one_pos (by norm_num)
  refine ⟨_, ⟨(1, WithLp.toLp 2 ![0, 0]), mem_hyperboloid_fin2 one_pos (by norm_num)⟩,
    ⟨(5 / 3, WithLp.toLp 2 ![4 / 3, 0]), mem_hyperboloid_fin2 (by norm_num) (by norm_num)⟩,
    ⟨(5 / 3, WithLp.toLp 2 ![-4 / 3, 0]), mem_hyperboloid_fin2 (by norm_num) (by norm_num)⟩,
    hl, ?_, ?_, ?_⟩
  · rw [mem_horosphere, lorentzForm_fin2]; simp
  · rw [mem_openHoroball, lorentzForm_fin2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  · rw [mem_horoball, lorentzForm_fin2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
end EmbedH2ToH3

end TauCeti.Hyperboloid
