module

public import PaperLib.Topology.BorsukUlam.KuhnParity
public import PaperLib.Topology.FixedPoint.AcuteAngleZero

/-!
# Borsuk's Antipodal Zero Theorem, Tucker's Cubical Lemma, and the Three-Shell Homotopy

From the general-dimension Borsuk–Ulam theorem (`no_antipodal_map_sphere_succ`), this module
establishes Borsuk's antipodal zero theorem on the unit hypercube $Q_d = [-1, 1]^d$, deduces
Tucker's combinatorial lemma on the cubical integer grid $[-M, M]^d \cap \mathbb{Z}^d$ via
continuous $\ell^\infty$ tent interpolation, and develops the three-shell continuous antipodal
homotopy used in Brouwer's Invariance of Domain Theorem.

## Main declarations

- `clampInt`, `intInfNorm`, `negSignedLabel`: symmetric integer clamping to $[-M, M]$, the integer
  $\ell^\infty$ norm on $\mathbb{Z}^d$, and sign-flipping on signed coordinate labels (over the
  closed unit hypercube `unitCube` from `PaperLib.Topology.FixedPoint.AcuteAngleZero`).
- `symmUnitCubeBoundary`, `exists_pos_le_norm_on_symmUnitCubeBoundary`, `sphereToUnitCube`,
  `unitCubeHemisphereMap`, `exists_zero_of_continuousOn_antipodal_unitCube`: unit-hypercube boundary
  geometry and Borsuk's antipodal zero theorem on $[-1, 1]^d$.
- `cubeGridPt`, `gridCubeFinset`, `gridTentWeight`, `gridTentMap`,
  `exists_complementary_of_antipodal`: cubical grid embedding, continuous tent interpolation, and
  Tucker's combinatorial principle on $[-M, M]^d \cap \mathbb{Z}^d$.
- `shellCoeffPos`, `shellCoeffNeg`, `shellCoeffY`, `shellArgPos`, `shellArgNeg`, `shellHomotopy`,
  `continuousOn_shellHomotopy`, `shellHomotopy_neg_of_mem_symmUnitCubeBoundary`,
  `shellHomotopy_ne_zero`: the three-shell continuous antipodal homotopy on $[-1, 1]^d$.
-/

@[expose] public section

section CubicalPrimitives

/-- Membership in `unitCube d` is equivalent to having supremum norm $\|x\|_\infty \le 1$. -/
lemma mem_symmUnitCube_iff_norm_le_one {d : ℕ} {x : Fin d → ℝ} :
    x ∈ unitCube d ↔ ‖x‖ ≤ 1 := by
  rw [mem_unitCube, pi_norm_le_iff_of_nonneg zero_le_one]
  exact forall_congr' fun i ↦ by rw [Real.norm_eq_abs, abs_le]

private lemma exists_abs_eq_one_iff_norm_eq_one {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ unitCube d) :
    (∃ i : Fin d, |x i| = 1) ↔ ‖x‖ = 1 := by
  constructor
  · rintro ⟨i, hi⟩
    refine le_antisymm (mem_symmUnitCube_iff_norm_le_one.mp hx) ?_
    simpa [Real.norm_eq_abs, hi] using norm_le_pi_norm x i
  · intro hnorm
    have hd : 0 < d := by
      by_contra! hd0; interval_cases d
      have h0 : ‖x‖ = 0 := Subsingleton.elim x 0 ▸ norm_zero
      linarith
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun j : Fin d ↦ ‖x j‖₊
    refine ⟨i, ?_⟩
    have hnn : ‖x‖₊ = ‖x i‖₊ := by
      rw [Pi.nnNorm_def]
      exact (Finset.sup'_eq_sup Finset.univ_nonempty _).symm.trans hi
    have hsup : ‖x‖ = ‖x i‖ := congrArg NNReal.toReal hnn
    simpa [Real.norm_eq_abs] using hsup.symm.trans hnorm

/-- Symmetric clamping of an integer $t \in \mathbb{Z}$ into $[-M, M]$. -/
def clampInt (M : ℕ) (t : ℤ) : ℤ := max (-(M : ℤ)) (min (M : ℤ) t)

lemma clampInt_def (M : ℕ) (t : ℤ) : clampInt M t = max (-(M : ℤ)) (min (M : ℤ) t) := rfl

/-- `clampInt M` is odd: clamping $-t$ negates `clampInt M t`. -/
@[simp, grind =]
lemma clampInt_neg (M : ℕ) (t : ℤ) : clampInt M (-t) = -clampInt M t := by
  dsimp [clampInt]; omega

/-- For every $M \in \mathbb{N}$ and $t \in \mathbb{Z}$, `|clampInt M t| ≤ M`. -/
lemma natAbs_clampInt_le (M : ℕ) (t : ℤ) : (clampInt M t).natAbs ≤ M := by
  dsimp [clampInt]; omega

/-- The integer $\ell^\infty$ norm $\max_{i} |z_i|$ of a grid vector $z \in \mathbb{Z}^d$. -/
def intInfNorm {d : ℕ} (z : Fin d → ℤ) : ℕ := Finset.univ.sup fun i ↦ (z i).natAbs

lemma intInfNorm_def {d : ℕ} (z : Fin d → ℤ) :
    intInfNorm z = Finset.univ.sup fun i ↦ (z i).natAbs := rfl

/-- `intInfNorm z ≤ M` iff every coordinate satisfies `(z i).natAbs ≤ M`. -/
@[simp, grind =]
lemma intInfNorm_le_iff {d M : ℕ} {z : Fin d → ℤ} :
    intInfNorm z ≤ M ↔ ∀ i : Fin d, (z i).natAbs ≤ M :=
  Finset.sup_le_iff.trans ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

/-- Each coordinate magnitude `(z i).natAbs` is bounded above by `intInfNorm z`. -/
lemma natAbs_le_intInfNorm {d : ℕ} (z : Fin d → ℤ) (i : Fin d) :
    (z i).natAbs ≤ intInfNorm z :=
  Finset.le_sup (f := fun j : Fin d ↦ (z j).natAbs) (Finset.mem_univ i)

/-- `intInfNorm` is invariant under negation of grid vectors. -/
@[simp, grind =]
lemma intInfNorm_neg {d : ℕ} (z : Fin d → ℤ) : intInfNorm (-z) = intInfNorm z := by
  simp [intInfNorm]

/-- Negates the Boolean sign component of a signed coordinate label `(b, i) : Bool × Fin d`. -/
def negSignedLabel {d : ℕ} (p : Bool × Fin d) : Bool × Fin d := (!p.1, p.2)

lemma negSignedLabel_def {d : ℕ} (p : Bool × Fin d) : negSignedLabel p = (!p.1, p.2) := rfl

@[simp, grind =]
lemma fst_negSignedLabel {d : ℕ} (p : Bool × Fin d) : (negSignedLabel p).1 = !p.1 := rfl

@[simp, grind =]
lemma snd_negSignedLabel {d : ℕ} (p : Bool × Fin d) : (negSignedLabel p).2 = p.2 := rfl

end CubicalPrimitives

section UnitCubeBoundary

/-- The boundary $\partial Q_d$ of $[-1, 1]^d$, consisting of all $x \in [-1, 1]^d$ with $|x_i| = 1$
for at least one coordinate $i$. -/
def symmUnitCubeBoundary (d : ℕ) : Set (Fin d → ℝ) :=
  {x : Fin d → ℝ | x ∈ unitCube d ∧ ∃ i : Fin d, |x i| = 1}

lemma symmUnitCubeBoundary_def (d : ℕ) :
    symmUnitCubeBoundary d = {x : Fin d → ℝ | x ∈ unitCube d ∧ ∃ i : Fin d, |x i| = 1} := rfl

/-- Membership in `symmUnitCubeBoundary d` holds iff $x \in [-1, 1]^d$ and some $|x_i| = 1$. -/
@[simp, grind =]
lemma mem_symmUnitCubeBoundary {d : ℕ} {x : Fin d → ℝ} :
    x ∈ symmUnitCubeBoundary d ↔ x ∈ unitCube d ∧ ∃ i : Fin d, |x i| = 1 := Iff.rfl

/-- A vector $x \in \mathbb{R}^d$ lies in `symmUnitCubeBoundary d` iff $\|x\|_\infty = 1$. -/
lemma mem_symmUnitCubeBoundary_iff_norm_eq_one {d : ℕ} {x : Fin d → ℝ} :
    x ∈ symmUnitCubeBoundary d ↔ ‖x‖ = 1 := by
  rw [mem_symmUnitCubeBoundary]
  refine ⟨fun ⟨hx, hex⟩ ↦ (exists_abs_eq_one_iff_norm_eq_one hx).mp hex, fun hnorm ↦ ?_⟩
  have hx : x ∈ unitCube d := mem_symmUnitCube_iff_norm_le_one.mpr hnorm.le
  exact ⟨hx, (exists_abs_eq_one_iff_norm_eq_one hx).mpr hnorm⟩

/-- `symmUnitCubeBoundary d` coincides with `Metric.sphere 0 1` in the supremum norm on
$\mathbb{R}^d$. -/
lemma symmUnitCubeBoundary_eq_sphere (d : ℕ) :
    symmUnitCubeBoundary d = Metric.sphere (0 : Fin d → ℝ) 1 := by
  ext x; rw [mem_symmUnitCubeBoundary_iff_norm_eq_one, Metric.mem_sphere, dist_zero_right]

/-- `symmUnitCubeBoundary d` is contained in `unitCube d`. -/
lemma symmUnitCubeBoundary_subset_unitCube (d : ℕ) : symmUnitCubeBoundary d ⊆ unitCube d :=
  fun _ hx ↦ hx.1

/-- `symmUnitCubeBoundary d` is compact in $\mathbb{R}^d$. -/
lemma isCompact_symmUnitCubeBoundary (d : ℕ) : IsCompact (symmUnitCubeBoundary d) := by
  rw [symmUnitCubeBoundary_eq_sphere]; exact isCompact_sphere (0 : Fin d → ℝ) 1

/-- For $d > 0$, `symmUnitCubeBoundary d` is nonempty, witnessed by the constant-$1$ vector. -/
lemma symmUnitCubeBoundary_nonempty {d : ℕ} (hd : 0 < d) : (symmUnitCubeBoundary d).Nonempty :=
  ⟨fun _ ↦ 1, mem_unitCube.mpr fun _ ↦ ⟨by norm_num, le_rfl⟩, ⟨0, hd⟩, by simp⟩

/-- If $d > 0$ and $f : \mathbb{R}^d \to \mathbb{R}^d$ is continuous and injective on $[-1, 1]^d$
with $f(0) = 0$, then there exists $\delta > 0$ such that $\|f(u)\| \ge \delta$ for all
$u \in \partial Q_d$. -/
lemma exists_pos_le_norm_on_symmUnitCubeBoundary {d : ℕ} (hd : 0 < d)
    {f : (Fin d → ℝ) → (Fin d → ℝ)} (hf_cont : ContinuousOn f (unitCube d))
    (hf_inj : Set.InjOn f (unitCube d)) (hf0 : f 0 = 0) :
    ∃ δ > 0, ∀ u ∈ symmUnitCubeBoundary d, δ ≤ ‖f u‖ := by
  have hcont_norm : ContinuousOn (fun u ↦ ‖f u‖) (symmUnitCubeBoundary d) :=
    continuous_norm.comp_continuousOn (hf_cont.mono (symmUnitCubeBoundary_subset_unitCube d))
  obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_symmUnitCubeBoundary d).exists_isMinOn
    (symmUnitCubeBoundary_nonempty hd) hcont_norm
  refine ⟨‖f u₀‖, norm_pos_iff.mpr fun hfu₀ ↦ ?_, fun u hu ↦ hmin hu⟩
  have hu₀_zero : u₀ = 0 := hf_inj hu₀.1 (zero_mem_unitCube d) (hfu₀.trans hf0.symm)
  have hnorm1 : ‖u₀‖ = 1 := mem_symmUnitCubeBoundary_iff_norm_eq_one.mp hu₀
  simp [hu₀_zero] at hnorm1

end UnitCubeBoundary

section BorsukAntipodalUnitCube

/-- Extracts the first $d$ coordinates $(y_0, \dots, y_{d-1}) \in \mathbb{R}^d$ of a point $y$ on
`AntipodalSphere (d + 1)`. -/
def sphereInit {d : ℕ} (y : AntipodalSphere (d + 1)) : Fin d → ℝ := fun i ↦ y.val i.castSucc

lemma sphereInit_def {d : ℕ} (y : AntipodalSphere (d + 1)) :
    sphereInit y = fun i ↦ y.val i.castSucc := rfl

@[simp, grind =]
lemma sphereInit_apply {d : ℕ} (y : AntipodalSphere (d + 1)) (i : Fin d) :
    sphereInit y i = y.val i.castSucc := rfl

/-- The positive radial denominator $\max(|y_d|, \|\pi_{\mathrm{init}}(y)\|_\infty)$ on
`AntipodalSphere (d + 1)` used to project hemispheres onto $[-1, 1]^d$. -/
noncomputable def sphereRadius {d : ℕ} (y : AntipodalSphere (d + 1)) : ℝ :=
  max |y.val (Fin.last d)| ‖sphereInit y‖

lemma sphereRadius_def {d : ℕ} (y : AntipodalSphere (d + 1)) :
    sphereRadius y = max |y.val (Fin.last d)| ‖sphereInit y‖ := rfl

/-- For every $y : \mathrm{AntipodalSphere}\;(d + 1)$, `sphereRadius y` is strictly positive. -/
lemma sphereRadius_pos {d : ℕ} (y : AntipodalSphere (d + 1)) : 0 < sphereRadius y := by
  by_contra! hle
  have hlast : y.val (Fin.last d) = 0 :=
    abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hle) (abs_nonneg _))
  have hinit : sphereInit y = 0 := norm_le_zero_iff.mp ((le_max_right _ _).trans hle)
  have hsum := AntipodalSphere.sum_sq_val y
  rw [Fin.sum_univ_castSucc, hlast, zero_pow two_ne_zero, add_zero] at hsum
  have hzero : ∑ i : Fin d, (y.val i.castSucc) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have hi : y.val i.castSucc = 0 := congrFun hinit i
      simp [hi]
  linarith

/-- Odd radial projection from `AntipodalSphere (d + 1)` onto $[-1, 1]^d$, sending the equator
$y_d = 0$ into `symmUnitCubeBoundary d`. -/
noncomputable def sphereToUnitCube {d : ℕ} (y : AntipodalSphere (d + 1)) : Fin d → ℝ :=
  (sphereRadius y)⁻¹ • sphereInit y

lemma sphereToUnitCube_def {d : ℕ} (y : AntipodalSphere (d + 1)) :
    sphereToUnitCube y = (sphereRadius y)⁻¹ • sphereInit y := rfl

/-- The radial projection `sphereToUnitCube` is continuous. -/
lemma continuous_sphereToUnitCube (d : ℕ) :
    Continuous (sphereToUnitCube : AntipodalSphere (d + 1) → Fin d → ℝ) := by
  have hinit : Continuous (sphereInit : AntipodalSphere (d + 1) → Fin d → ℝ) :=
    continuous_pi fun i ↦ (EuclideanSpace.proj i.castSucc).continuous.comp
      AntipodalSphere.continuous_val
  have hlast : Continuous fun y : AntipodalSphere (d + 1) ↦ |y.val (Fin.last d)| :=
    continuous_abs.comp ((EuclideanSpace.proj (Fin.last d)).continuous.comp
      AntipodalSphere.continuous_val)
  have hrad : Continuous (sphereRadius : AntipodalSphere (d + 1) → ℝ) :=
    hlast.max (continuous_norm.comp hinit)
  exact (hrad.inv₀ fun y ↦ (sphereRadius_pos y).ne').smul hinit

/-- `sphereToUnitCube` intertwines the antipodal generator action with negation. -/
lemma sphereToUnitCube_smul_gen {d : ℕ} (y : AntipodalSphere (d + 1)) :
    sphereToUnitCube (Multiplicative.ofAdd (1 : ZMod 2) • y) = -sphereToUnitCube y := by
  have hinit : sphereInit (Multiplicative.ofAdd (1 : ZMod 2) • y) = -sphereInit y := by
    ext i; simp [sphereInit]
  have hrad : sphereRadius (Multiplicative.ofAdd (1 : ZMod 2) • y) = sphereRadius y := by
    simp [sphereRadius, hinit]
  simp [sphereToUnitCube, hinit, hrad]

/-- Every point $y$ of `AntipodalSphere (d + 1)` maps under `sphereToUnitCube` into `unitCube d`. -/
lemma sphereToUnitCube_mem_unitCube {d : ℕ} (y : AntipodalSphere (d + 1)) :
    sphereToUnitCube y ∈ unitCube d := by
  rw [mem_symmUnitCube_iff_norm_le_one, sphereToUnitCube, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (sphereRadius_pos y), inv_mul_le_iff₀ (sphereRadius_pos y), mul_one]
  exact le_max_right _ _

/-- Along the equator $y_d = 0$, `sphereToUnitCube` lands in `symmUnitCubeBoundary d`. -/
lemma sphereToUnitCube_mem_symmUnitCubeBoundary {d : ℕ} {y : AntipodalSphere (d + 1)}
    (hy : y.val (Fin.last d) = 0) : sphereToUnitCube y ∈ symmUnitCubeBoundary d := by
  rw [mem_symmUnitCubeBoundary_iff_norm_eq_one, sphereToUnitCube, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos (sphereRadius_pos y)]
  have hr : sphereRadius y = ‖sphereInit y‖ := by simp [sphereRadius, hy]
  rw [← hr, inv_mul_cancel₀ (sphereRadius_pos y).ne']

/-- Normalizes a vector $v \in \mathbb{R}^d$ in $L^2$-norm into `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def normalizeToSphere {d : ℕ} (v : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  ‖WithLp.toLp 2 v‖⁻¹ • WithLp.toLp 2 v

lemma normalizeToSphere_def {d : ℕ} (v : Fin d → ℝ) :
    normalizeToSphere v = ‖WithLp.toLp 2 v‖⁻¹ • WithLp.toLp 2 v := rfl

/-- For any nonzero $v \in \mathbb{R}^d$, `normalizeToSphere v` lies on the unit $L^2$-sphere. -/
lemma normalizeToSphere_mem_sphere {d : ℕ} {v : Fin d → ℝ} (hv : v ≠ 0) :
    normalizeToSphere v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  have hlp : WithLp.toLp 2 v ≠ 0 := fun h0 ↦ hv ((WithLp.toLp_eq_zero 2).mp h0)
  rw [Metric.mem_sphere, dist_zero_right, normalizeToSphere, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hlp)]

/-- `normalizeToSphere` commutes with negation on $\mathbb{R}^d$. -/
@[simp, grind =]
lemma normalizeToSphere_neg {d : ℕ} (v : Fin d → ℝ) :
    normalizeToSphere (-v) = -normalizeToSphere v := by ext i; simp [normalizeToSphere]

/-- Northern-hemisphere normalized lift from `AntipodalSphere (d + 1)` to `AntipodalSphere d`
associated with a nowhere-zero map $G$ on `unitCube d`. -/
noncomputable def unitCubeHemisphereNorth {d : ℕ} {G : (Fin d → ℝ) → (Fin d → ℝ)}
    (hG0 : ∀ x ∈ unitCube d, G x ≠ 0) (y : AntipodalSphere (d + 1)) : AntipodalSphere d :=
  ⟨normalizeToSphere (G (sphereToUnitCube y)),
    normalizeToSphere_mem_sphere (hG0 _ (sphereToUnitCube_mem_unitCube y))⟩

@[simp, grind =]
lemma unitCubeHemisphereNorth_apply {d : ℕ} {G : (Fin d → ℝ) → (Fin d → ℝ)}
    (hG0 : ∀ x ∈ unitCube d, G x ≠ 0) (y : AntipodalSphere (d + 1)) (i : Fin d) :
    (unitCubeHemisphereNorth hG0 y).val i = normalizeToSphere (G (sphereToUnitCube y)) i := rfl

/-- Along the equator $y_d = 0$, if $G$ is antipodal on `symmUnitCubeBoundary d`, then
`unitCubeHemisphereNorth` intertwines the antipodal generator action. -/
lemma unitCubeHemisphereNorth_equator_eq {d : ℕ} {G : (Fin d → ℝ) → (Fin d → ℝ)}
    (hG0 : ∀ x ∈ unitCube d, G x ≠ 0)
    (hanti : ∀ x ∈ unitCube d, (∃ i : Fin d, |x i| = 1) → G (-x) = -G x)
    {y : AntipodalSphere (d + 1)} (hy : y.val (Fin.last d) = 0) :
    unitCubeHemisphereNorth hG0 y =
      Multiplicative.ofAdd (1 : ZMod 2) •
        unitCubeHemisphereNorth hG0 (Multiplicative.ofAdd (1 : ZMod 2) • y) := by
  have hbd := sphereToUnitCube_mem_symmUnitCubeBoundary hy
  ext i; simp [sphereToUnitCube_smul_gen, hanti _ hbd.1 hbd.2]

/-- Hemisphere-glued $\mathbb{Z}/2\mathbb{Z}$-equivariant map from `AntipodalSphere (d + 1)` to
`AntipodalSphere d` induced by a nowhere-zero map $G$ on `unitCube d`. -/
noncomputable def unitCubeHemisphereMap {d : ℕ} {G : (Fin d → ℝ) → (Fin d → ℝ)}
    (hG0 : ∀ x ∈ unitCube d, G x ≠ 0) (y : AntipodalSphere (d + 1)) : AntipodalSphere d :=
  if 0 ≤ y.val (Fin.last d) then unitCubeHemisphereNorth hG0 y
  else Multiplicative.ofAdd (1 : ZMod 2) •
    unitCubeHemisphereNorth hG0 (Multiplicative.ofAdd (1 : ZMod 2) • y)

lemma unitCubeHemisphereMap_def {d : ℕ} {G : (Fin d → ℝ) → (Fin d → ℝ)}
    (hG0 : ∀ x ∈ unitCube d, G x ≠ 0) (y : AntipodalSphere (d + 1)) :
    unitCubeHemisphereMap hG0 y =
      if 0 ≤ y.val (Fin.last d) then unitCubeHemisphereNorth hG0 y
      else Multiplicative.ofAdd (1 : ZMod 2) •
        unitCubeHemisphereNorth hG0 (Multiplicative.ofAdd (1 : ZMod 2) • y) := rfl

/-- If $G$ is continuous and nowhere zero on `unitCube d` and antipodal on `symmUnitCubeBoundary d`,
then `unitCubeHemisphereMap` is continuous. -/
lemma continuous_unitCubeHemisphereMap {d : ℕ} {G : (Fin d → ℝ) → (Fin d → ℝ)}
    (hG : ContinuousOn G (unitCube d)) (hG0 : ∀ x ∈ unitCube d, G x ≠ 0)
    (hanti : ∀ x ∈ unitCube d, (∃ i : Fin d, |x i| = 1) → G (-x) = -G x) :
    Continuous (unitCubeHemisphereMap hG0) := by
  have hlp_ne : ∀ y : AntipodalSphere (d + 1), WithLp.toLp 2 (G (sphereToUnitCube y)) ≠ 0 :=
    fun y h0 ↦ hG0 _ (sphereToUnitCube_mem_unitCube y) ((WithLp.toLp_eq_zero 2).mp h0)
  have hnorth_cont : Continuous (unitCubeHemisphereNorth hG0) := by
    refine Continuous.subtype_mk ?_ _
    have hG_comp : Continuous fun y : AntipodalSphere (d + 1) ↦
        WithLp.toLp 2 (G (sphereToUnitCube y)) := by
      rw [← (EuclideanSpace.equiv (Fin d) ℝ).comp_continuous_iff]
      exact hG.comp_continuous (continuous_sphereToUnitCube d) sphereToUnitCube_mem_unitCube
    exact ((continuous_norm.comp hG_comp).inv₀ fun y ↦ norm_ne_zero_iff.mpr (hlp_ne y)).smul
      hG_comp
  refine continuous_if_le continuous_const
    ((EuclideanSpace.proj (Fin.last d)).continuous.comp AntipodalSphere.continuous_val)
    hnorth_cont.continuousOn
    ((continuous_const_smul (Multiplicative.ofAdd (1 : ZMod 2))).comp
      (hnorth_cont.comp (continuous_const_smul (Multiplicative.ofAdd (1 : ZMod 2))))).continuousOn
    fun y hy ↦ unitCubeHemisphereNorth_equator_eq hG0 hanti hy.symm

/-- If $G$ is nowhere zero on `unitCube d` and antipodal on `symmUnitCubeBoundary d`, then
`unitCubeHemisphereMap` is `Multiplicative (ZMod 2)`-equivariant. -/
lemma unitCubeHemisphereMap_smul {d : ℕ} {G : (Fin d → ℝ) → (Fin d → ℝ)}
    (hG0 : ∀ x ∈ unitCube d, G x ≠ 0)
    (hanti : ∀ x ∈ unitCube d, (∃ i : Fin d, |x i| = 1) → G (-x) = -G x)
    (g : Multiplicative (ZMod 2)) (y : AntipodalSphere (d + 1)) :
    unitCubeHemisphereMap hG0 (g • y) = g • unitCubeHemisphereMap hG0 y := by
  by_cases hg : g = 1
  · subst hg; rw [one_smul, one_smul]
  · rcases eq_ofAdd_one_of_ne_one hg with rfl
    have hdouble : ∀ {n : ℕ} (z : AntipodalSphere n),
        Multiplicative.ofAdd (1 : ZMod 2) • (Multiplicative.ofAdd (1 : ZMod 2) • z) = z :=
      fun z ↦ by ext i; simp
    have hlast : (Multiplicative.ofAdd (1 : ZMod 2) • y).val (Fin.last d) =
        -y.val (Fin.last d) := by
      simp
    rcases lt_trichotomy 0 (y.val (Fin.last d)) with hpos | hzero | hneg
    · have h1 : ¬ 0 ≤ (Multiplicative.ofAdd (1 : ZMod 2) • y).val (Fin.last d) := by linarith
      rw [unitCubeHemisphereMap, ite_eq_right h1, unitCubeHemisphereMap, ite_eq_left hpos.le,
        hdouble]
    · have h1 : 0 ≤ (Multiplicative.ofAdd (1 : ZMod 2) • y).val (Fin.last d) := by linarith
      rw [unitCubeHemisphereMap, ite_eq_left h1, unitCubeHemisphereMap, ite_eq_left hzero.le,
        unitCubeHemisphereNorth_equator_eq hG0 hanti hzero.symm, hdouble]
    · have h1 : 0 ≤ (Multiplicative.ofAdd (1 : ZMod 2) • y).val (Fin.last d) := by linarith
      rw [unitCubeHemisphereMap, ite_eq_left h1, unitCubeHemisphereMap,
        ite_eq_right (not_le_of_gt hneg), hdouble]

/-- **Borsuk's antipodal zero principle on the unit hypercube**: every continuous map
$G : \mathbb{R}^d \to \mathbb{R}^d$ on $[-1, 1]^d$ satisfying $G(-x) = -G(x)$ on $\partial Q_d$
vanishes at some point of $[-1, 1]^d$. -/
theorem exists_zero_of_continuousOn_antipodal_unitCube {d : ℕ}
    {G : (Fin d → ℝ) → (Fin d → ℝ)} (hG : ContinuousOn G (unitCube d))
    (hanti : ∀ x ∈ unitCube d, (∃ i : Fin d, |x i| = 1) → G (-x) = -G x) :
    ∃ x ∈ unitCube d, G x = 0 := by
  by_contra! hG0
  exact no_antipodal_map_sphere_succ d (unitCubeHemisphereMap hG0)
    (continuous_unitCubeHemisphereMap hG hG0 hanti) (unitCubeHemisphereMap_smul hG0 hanti)

end BorsukAntipodalUnitCube

section TuckerCubicalGrid

/-- For any integer $t \in \mathbb{Z}$, `|(t : ℝ)|` equals `(t.natAbs : ℝ)`. -/
lemma abs_intCast_eq_natCast_natAbs (t : ℤ) : |(t : ℝ)| = (t.natAbs : ℝ) := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

/-- When `t.natAbs ≤ M`, clamping to `[-M, M]` fixes `t`. -/
lemma clampInt_eq_self_of_natAbs_le {M : ℕ} {t : ℤ} (ht : t.natAbs ≤ M) : clampInt M t = t := by
  rw [clampInt_def]; omega

/-- Clamped grid embedding $g_M : \mathbb{Z}^d \to \mathbb{R}^d$ for $M > 0$, mapping $z_i$ to
$\tau_M(z_i) / M$ via `Units.mk0`. -/
noncomputable def cubeGridPt {d M : ℕ} (hM : 0 < M) (z : Fin d → ℤ) : Fin d → ℝ :=
  fun i ↦ (clampInt M (z i) : ℝ) * ↑(Units.mk0 (M : ℝ) (Nat.cast_ne_zero.mpr hM.ne'))⁻¹

lemma cubeGridPt_def {d M : ℕ} (hM : 0 < M) (z : Fin d → ℤ) :
    cubeGridPt hM z =
      fun i ↦ (clampInt M (z i) : ℝ) * ↑(Units.mk0 (M : ℝ) (Nat.cast_ne_zero.mpr hM.ne'))⁻¹ := rfl

/-- Evaluating coordinate $i$ of `cubeGridPt` for $M > 0$ yields $\tau_M(z_i) / M$. -/
@[simp, grind =]
lemma cubeGridPt_apply {d M : ℕ} (hM : 0 < M) (z : Fin d → ℤ) (i : Fin d) :
    cubeGridPt hM z i = (clampInt M (z i) : ℝ) / (M : ℝ) := by
  simp [cubeGridPt, div_eq_mul_inv]

/-- `cubeGridPt` is odd with respect to grid negation: $g_M(-z) = -g_M(z)$. -/
@[simp, grind =]
lemma cubeGridPt_neg {d M : ℕ} (hM : 0 < M) (z : Fin d → ℤ) :
    cubeGridPt hM (-z) = -cubeGridPt hM z := by
  ext i; simp [neg_div]

/-- When $M > 0$ and `intInfNorm z ≤ M`, coordinate $i$ of `cubeGridPt hM z` equals $z_i / M$. -/
lemma cubeGridPt_apply_of_intInfNorm_le {d M : ℕ} (hM : 0 < M) {z : Fin d → ℤ}
    (hz : intInfNorm z ≤ M) (i : Fin d) : cubeGridPt hM z i = (z i : ℝ) / (M : ℝ) := by
  rw [cubeGridPt_apply, clampInt_eq_self_of_natAbs_le ((natAbs_le_intInfNorm z i).trans hz)]

/-- For every $M > 0$ and $z \in \mathbb{Z}^d$, `cubeGridPt hM z` lies in `unitCube d`. -/
theorem cubeGridPt_mem_unitCube {d M : ℕ} (hM : 0 < M) (z : Fin d → ℤ) :
    cubeGridPt hM z ∈ unitCube d := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [mem_unitCube]; intro i
  rw [← abs_le, cubeGridPt_apply, abs_div, abs_of_pos hM_pos, abs_intCast_eq_natCast_natAbs]
  exact div_le_one_of_le₀ (by exact_mod_cast natAbs_clampInt_le M (z i)) hM_pos.le

/-- If $M > 0$ and `intInfNorm z = M`, then some coordinate of `cubeGridPt hM z` has absolute value
$1$. -/
theorem exists_abs_cubeGridPt_eq_one_of_intInfNorm_eq {d M : ℕ} (hM : 0 < M) {z : Fin d → ℤ}
    (hz : intInfNorm z = M) : ∃ i : Fin d, |cubeGridPt hM z i| = 1 := by
  have hd : 0 < d := by
    by_contra! hd0; interval_cases d
    have hz0 : intInfNorm z = 0 := by simp [intInfNorm]
    omega
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne fun j : Fin d ↦ (z j).natAbs
  have hi_eq : (z i).natAbs = M := by
    rw [← hz, intInfNorm_def, ← Finset.sup'_eq_sup hne]; exact hi.symm
  refine ⟨i, ?_⟩
  have hM_abs : |(M : ℝ)| = (M : ℝ) := abs_of_pos (Nat.cast_pos.mpr hM)
  rw [cubeGridPt_apply_of_intInfNorm_le hM hz.le i, abs_div, hM_abs,
    abs_intCast_eq_natCast_natAbs, hi_eq, div_self (Nat.cast_ne_zero.mpr hM.ne')]

/-- For $M > 0$ and $u, v \in [-M, M]^d \cap \mathbb{Z}^d$ with $\|u - v\|_\infty \le 1$, we have
$\|g_M(u) - g_M(v)\|_\infty \le 1 / M$. -/
theorem norm_cubeGridPt_sub_le {d M : ℕ} (hM : 0 < M) {u v : Fin d → ℤ}
    (hu : intInfNorm u ≤ M) (hv : intInfNorm v ≤ M) (huv : intInfNorm (u - v) ≤ 1) :
    ‖cubeGridPt hM u - cubeGridPt hM v‖ ≤ 1 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [pi_norm_le_iff_of_nonneg (div_nonneg zero_le_one hM_pos.le)]; intro i
  rw [Pi.sub_apply, cubeGridPt_apply_of_intInfNorm_le hM hu i,
    cubeGridPt_apply_of_intInfNorm_le hM hv i, ← sub_div, Real.norm_eq_abs, abs_div,
    abs_of_pos hM_pos, ← Int.cast_sub, abs_intCast_eq_natCast_natAbs]
  have h1 : (u i - v i).natAbs ≤ 1 := (natAbs_le_intInfNorm (u - v) i).trans huv
  exact div_le_div_of_nonneg_right (by exact_mod_cast h1) hM_pos.le

/-- The finite cubical grid $[-M, M]^d \cap \mathbb{Z}^d$ as a `Finset (Fin d → ℤ)`. -/
def gridCubeFinset (d M : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)

lemma gridCubeFinset_def (d M : ℕ) :
    gridCubeFinset d M = Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) (M : ℤ) := rfl

/-- Membership in `gridCubeFinset d M` holds iff `intInfNorm z ≤ M`. -/
@[simp, grind =]
lemma mem_gridCubeFinset_iff {d M : ℕ} {z : Fin d → ℤ} :
    z ∈ gridCubeFinset d M ↔ intInfNorm z ≤ M := by
  rw [gridCubeFinset, Fintype.mem_piFinset, intInfNorm_le_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Finset.mem_Icc, ← abs_le, Int.abs_eq_natAbs]; exact_mod_cast Iff.rfl

/-- Negation preserves membership in `gridCubeFinset d M`. -/
lemma neg_mem_gridCubeFinset_iff {d M : ℕ} {z : Fin d → ℤ} :
    -z ∈ gridCubeFinset d M ↔ z ∈ gridCubeFinset d M := by simp

/-- Continuous $\ell^\infty$ tent weight $\max(0, 1 - M \|x - g_M(z)\|_\infty)$ centered at
`cubeGridPt hM z`. -/
noncomputable def gridTentWeight {d M : ℕ} (hM : 0 < M) (z : Fin d → ℤ) (x : Fin d → ℝ) : ℝ :=
  max 0 (1 - (M : ℝ) * ‖x - cubeGridPt hM z‖)

lemma gridTentWeight_def {d M : ℕ} (hM : 0 < M) (z : Fin d → ℤ) (x : Fin d → ℝ) :
    gridTentWeight hM z x = max 0 (1 - (M : ℝ) * ‖x - cubeGridPt hM z‖) := rfl

/-- For $M > 0$ and $z \in \mathbb{Z}^d$, `gridTentWeight hM z` is continuous on $\mathbb{R}^d$. -/
lemma continuous_gridTentWeight {d M : ℕ} (hM : 0 < M) (z : Fin d → ℤ) :
    Continuous (gridTentWeight hM z) :=
  continuous_const.max
    (continuous_const.sub (continuous_const.mul (continuous_norm.comp (continuous_sub_right _))))

/-- For $M > 0$, `gridTentWeight` is everywhere nonnegative. -/
lemma gridTentWeight_nonneg {d M : ℕ} (hM : 0 < M) (z : Fin d → ℤ) (x : Fin d → ℝ) :
    0 ≤ gridTentWeight hM z x := le_max_left _ _

/-- Simultaneous negation of $z$ and $x$ preserves `gridTentWeight`. -/
lemma gridTentWeight_neg {d M : ℕ} (hM : 0 < M) (z : Fin d → ℤ) (x : Fin d → ℝ) :
    gridTentWeight hM (-z) (-x) = gridTentWeight hM z x := by
  have hnorm : ‖-x - cubeGridPt hM (-z)‖ = ‖x - cubeGridPt hM z‖ := by
    rw [show -x - cubeGridPt hM (-z) = -(x - cubeGridPt hM z) by rw [cubeGridPt_neg]; abel,
      norm_neg]
  rw [gridTentWeight, gridTentWeight, hnorm]

/-- Strict positivity of `gridTentWeight` implies $M \|x - g_M(z)\|_\infty < 1$. -/
lemma mul_norm_sub_lt_one_of_gridTentWeight_pos {d M : ℕ} {hM : 0 < M} {z : Fin d → ℤ}
    {x : Fin d → ℝ} (h : 0 < gridTentWeight hM z x) : (M : ℝ) * ‖x - cubeGridPt hM z‖ < 1 := by
  rw [gridTentWeight, lt_max_iff] at h
  rcases h with h0 | h1 <;> linarith

/-- For $M > 0$ and $x \in [-1, 1]^d$, rounding $M x$ to the nearest integer vector yields a grid
point $z \in \mathrm{gridCubeFinset}\;d\;M$ with `0 < gridTentWeight hM z x`. -/
lemma exists_gridTentWeight_pos {d M : ℕ} (hM : 0 < M) {x : Fin d → ℝ} (hx : x ∈ unitCube d) :
    ∃ z ∈ gridCubeFinset d M, 0 < gridTentWeight hM z x := by
  let z : Fin d → ℤ := fun i ↦ ⌊(M : ℝ) * x i + 1 / 2⌋
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hz_mem : z ∈ gridCubeFinset d M := by
    rw [gridCubeFinset, Fintype.mem_piFinset]; intro i
    have hxi := mem_unitCube.mp hx i
    rw [Finset.mem_Icc]
    have hlow : (-(M : ℤ) - 1 : ℝ) < (z i : ℝ) := by
      have h1 : -(M : ℝ) ≤ (M : ℝ) * x i := by nlinarith [hxi.1]
      have h2 := Int.sub_one_lt_floor ((M : ℝ) * x i + 1 / 2)
      push_cast; linarith
    have hhigh : (z i : ℝ) < ((M : ℤ) + 1 : ℝ) := by
      have h1 : (M : ℝ) * x i ≤ (M : ℝ) := by nlinarith [hxi.2]
      have h2 := Int.floor_le ((M : ℝ) * x i + 1 / 2)
      push_cast; linarith
    have hlow' : -(M : ℤ) - 1 < z i := by exact_mod_cast hlow
    have hhigh' : z i < (M : ℤ) + 1 := by exact_mod_cast hhigh
    omega
  refine ⟨z, hz_mem, lt_max_iff.mpr (Or.inr ?_)⟩
  have hz_norm : intInfNorm z ≤ M := mem_gridCubeFinset_iff.mp hz_mem
  have hnorm : (M : ℝ) * ‖x - cubeGridPt hM z‖ ≤ 1 / 2 := by
    rw [← le_div_iff₀' hM_pos, pi_norm_le_iff_of_nonneg (by positivity)]; intro i
    have hfl1 := Int.floor_le ((M : ℝ) * x i + 1 / 2)
    have hfl2 := Int.sub_one_lt_floor ((M : ℝ) * x i + 1 / 2)
    have heq : (M : ℝ) * (x i - (z i : ℝ) / (M : ℝ)) = (M : ℝ) * x i - (z i : ℝ) := by field_simp
    have habs : (M : ℝ) * |x i - (z i : ℝ) / (M : ℝ)| = |(M : ℝ) * x i - (z i : ℝ)| := by
      rw [← heq, abs_mul, abs_of_pos hM_pos]
    rw [Pi.sub_apply, cubeGridPt_apply_of_intInfNorm_le hM hz_norm i, Real.norm_eq_abs,
      le_div_iff₀' hM_pos, habs, abs_le]
    exact ⟨by linarith, by linarith⟩
  linarith

/-- If $M > 0$, `intInfNorm z ≤ M`, and `0 < gridTentWeight hM z x`, then $|M x_i - z_i| < 1$ for
every coordinate $i$. -/
lemma abs_mul_sub_intCast_lt_one {d M : ℕ} {hM : 0 < M} {z : Fin d → ℤ} {x : Fin d → ℝ}
    (hz : intInfNorm z ≤ M) (hw : 0 < gridTentWeight hM z x) (i : Fin d) :
    |(M : ℝ) * x i - (z i : ℝ)| < 1 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hc : |x i - cubeGridPt hM z i| ≤ ‖x - cubeGridPt hM z‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - cubeGridPt hM z) i
  have hm : (M : ℝ) * |x i - (z i : ℝ) / (M : ℝ)| < 1 := by
    rw [← cubeGridPt_apply_of_intInfNorm_le hM hz i]
    exact (mul_le_mul_of_nonneg_left hc hM_pos.le).trans_lt
      (mul_norm_sub_lt_one_of_gridTentWeight_pos hw)
  have heq : (M : ℝ) * (x i - (z i : ℝ) / (M : ℝ)) = (M : ℝ) * x i - (z i : ℝ) := by field_simp
  rwa [show |(M : ℝ) * x i - (z i : ℝ)| = (M : ℝ) * |x i - (z i : ℝ) / (M : ℝ)| by
    rw [← heq, abs_mul, abs_of_pos hM_pos]]

/-- If $M > 0$, $|x_i| = 1$, and $z \in [-M, M]^d \cap \mathbb{Z}^d$ has positive
`gridTentWeight hM z x`, then `intInfNorm z = M`. -/
lemma intInfNorm_eq_of_mem_boundary_of_gridTentWeight_pos {d M : ℕ} {hM : 0 < M}
    {x : Fin d → ℝ} {i : Fin d} (hxi : |x i| = 1) {z : Fin d → ℤ}
    (hz : intInfNorm z ≤ M) (hw : 0 < gridTentWeight hM z x) : intInfNorm z = M := by
  apply le_antisymm hz
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hdiff := abs_mul_sub_intCast_lt_one hz hw i
  have habs_mx : |(M : ℝ) * x i| = (M : ℝ) := by rw [abs_mul, abs_of_pos hM_pos, hxi, mul_one]
  have htri := abs_sub_abs_le_abs_sub ((M : ℝ) * x i) (z i : ℝ)
  have hgt : ((M - 1 : ℕ) : ℝ) < ((z i).natAbs : ℝ) := by
    rw [Nat.cast_sub hM, Nat.cast_one]
    linarith [abs_intCast_eq_natCast_natAbs (z i)]
  have hgt_nat : M - 1 < (z i).natAbs := by exact_mod_cast hgt
  exact (Nat.le_of_pred_lt hgt_nat).trans (natAbs_le_intInfNorm z i)

/-- If $u, v \in [-M, M]^d \cap \mathbb{Z}^d$ both have positive `gridTentWeight` at $x$, then
`intInfNorm (u - v) ≤ 1`. -/
lemma intInfNorm_sub_le_one_of_gridTentWeight_pos {d M : ℕ} {hM : 0 < M}
    {u v : Fin d → ℤ} {x : Fin d → ℝ} (hu : intInfNorm u ≤ M) (hv : intInfNorm v ≤ M)
    (hwu : 0 < gridTentWeight hM u x) (hwv : 0 < gridTentWeight hM v x) :
    intInfNorm (u - v) ≤ 1 := by
  rw [intInfNorm_le_iff]; intro i
  have hcu := abs_mul_sub_intCast_lt_one hu hwu i
  have hcv := abs_mul_sub_intCast_lt_one hv hwv i
  have htri : |((u i - v i : ℤ) : ℝ)| < 2 := by
    rw [show ((u i - v i : ℤ) : ℝ) =
      ((M : ℝ) * x i - (v i : ℝ)) - ((M : ℝ) * x i - (u i : ℝ)) by push_cast; ring]
    linarith [abs_sub ((M : ℝ) * x i - (v i : ℝ)) ((M : ℝ) * x i - (u i : ℝ))]
  rw [abs_intCast_eq_natCast_natAbs] at htri
  have hlt2 : (u i - v i).natAbs < 2 := by exact_mod_cast htri
  rw [Pi.sub_apply]; omega

/-- Converts a Boolean sign $b \in \{\mathrm{true}, \mathrm{false}\}$ to $\pm 1 \in \mathbb{R}$. -/
def signedLabelReal (b : Bool) : ℝ := if b then 1 else -1

lemma signedLabelReal_def (b : Bool) : signedLabelReal b = if b then 1 else -1 := rfl

/-- Negating a Boolean negates `signedLabelReal`. -/
@[simp, grind =]
lemma signedLabelReal_not (b : Bool) : signedLabelReal (!b) = -signedLabelReal b := by
  cases b <;> simp [signedLabelReal]

/-- Flipping the Boolean sign of a signed coordinate label negates `signedLabelReal`. -/
lemma signedLabelReal_negSignedLabel {d : ℕ} (p : Bool × Fin d) :
    signedLabelReal (negSignedLabel p).1 = -signedLabelReal p.1 := by
  simp

/-- Continuous tent-interpolated vector field $\mathbb{R}^d \to \mathbb{R}^d$ for $M > 0$ associated
with a signed coordinate labeling $L : \mathbb{Z}^d \to \mathrm{Bool} \times \mathrm{Fin}\;d$. -/
noncomputable def gridTentMap {d M : ℕ} (hM : 0 < M) (L : (Fin d → ℤ) → Bool × Fin d)
    (x : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ ∑ z ∈ gridCubeFinset d M,
    if (L z).2 = j then signedLabelReal (L z).1 * gridTentWeight hM z x else 0

lemma gridTentMap_def {d M : ℕ} (hM : 0 < M) (L : (Fin d → ℤ) → Bool × Fin d) (x : Fin d → ℝ) :
    gridTentMap hM L x = fun j ↦ ∑ z ∈ gridCubeFinset d M,
      if (L z).2 = j then signedLabelReal (L z).1 * gridTentWeight hM z x else 0 := rfl

/-- For $M > 0$ and any grid labeling $L$, `gridTentMap hM L` is continuous on $\mathbb{R}^d$. -/
lemma continuous_gridTentMap {d M : ℕ} (hM : 0 < M) (L : (Fin d → ℤ) → Bool × Fin d) :
    Continuous (gridTentMap hM L) := by
  refine continuous_pi fun j ↦ continuous_finsetSum _ fun z _ ↦ ?_
  by_cases h : (L z).2 = j <;> simp only [h, ↓reduceIte]
  · exact continuous_const.mul (continuous_gridTentWeight hM z)
  · exact continuous_const

/-- If $M > 0$ and $L$ is antipodal on the boundary sphere `intInfNorm z = M`, then `gridTentMap` is
antipodal on `symmUnitCubeBoundary d`. -/
lemma gridTentMap_neg_of_mem_symmUnitCubeBoundary {d M : ℕ} (hM : 0 < M)
    {L : (Fin d → ℤ) → Bool × Fin d}
    (h_anti : ∀ z : Fin d → ℤ, intInfNorm z = M → L (-z) = negSignedLabel (L z))
    {x : Fin d → ℝ} (hx : x ∈ symmUnitCubeBoundary d) :
    gridTentMap hM L (-x) = -gridTentMap hM L x := by
  rcases hx with ⟨_, i, hxi⟩
  ext j
  simp only [gridTentMap, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_nbij' (fun z ↦ -z) (fun z ↦ -z)
    (fun z hz ↦ neg_mem_gridCubeFinset_iff.mpr hz) (fun z hz ↦ neg_mem_gridCubeFinset_iff.mpr hz)
    (fun z _ ↦ neg_neg z) (fun z _ ↦ neg_neg z) fun z hz ↦ ?_
  have hw_eq : gridTentWeight hM z (-x) = gridTentWeight hM (-z) x := by
    simpa using gridTentWeight_neg hM (-z) x
  rw [hw_eq]
  by_cases hw : gridTentWeight hM (-z) x = 0
  · simp [hw]
  · have hw_pos : 0 < gridTentWeight hM (-z) x :=
      lt_of_le_of_ne (gridTentWeight_nonneg hM (-z) x) (Ne.symm hw)
    have hnormM : intInfNorm z = M := by
      rw [← intInfNorm_neg]
      exact intInfNorm_eq_of_mem_boundary_of_gridTentWeight_pos hxi
        (mem_gridCubeFinset_iff.mp (neg_mem_gridCubeFinset_iff.mpr hz)) hw_pos
    have hLz := h_anti z hnormM
    have hsnd : (L (-z)).2 = (L z).2 := by rw [hLz]; rfl
    have hfst : signedLabelReal (L (-z)).1 = -signedLabelReal (L z).1 := by
      rw [hLz, signedLabelReal_negSignedLabel]
    by_cases hj : (L z).2 = j <;> simp [hsnd, hj, hfst]

/-- **Tucker's combinatorial principle on the cubical grid**: for any dimension $d \in \mathbb{N}$,
grid radius $M > 0$, and signed coordinate labeling
$L : \mathbb{Z}^d \to \mathrm{Bool} \times \mathrm{Fin}\;d$ antipodal on `intInfNorm z = M`, there
exist $u, v \in [-M, M]^d \cap \mathbb{Z}^d$ with `intInfNorm (u - v) ≤ 1`, `(L u).2 = (L v).2`, and
`(L u).1 ≠ (L v).1`. -/
theorem exists_complementary_of_antipodal {d M : ℕ} (hM : 0 < M)
    (L : (Fin d → ℤ) → Bool × Fin d)
    (h_anti : ∀ z : Fin d → ℤ, intInfNorm z = M → L (-z) = negSignedLabel (L z)) :
    ∃ u v : Fin d → ℤ, intInfNorm u ≤ M ∧ intInfNorm v ≤ M ∧
      intInfNorm (u - v) ≤ 1 ∧ (L u).2 = (L v).2 ∧ (L u).1 ≠ (L v).1 := by
  obtain ⟨x, hx, hx0⟩ := exists_zero_of_continuousOn_antipodal_unitCube
    (continuous_gridTentMap hM L).continuousOn
    fun y hy hex ↦ gridTentMap_neg_of_mem_symmUnitCubeBoundary hM h_anti ⟨hy, hex⟩
  obtain ⟨u, hu_mem, hwu⟩ := exists_gridTentWeight_pos hM hx
  have hu : intInfNorm u ≤ M := mem_gridCubeFinset_iff.mp hu_mem
  set j := (L u).2
  have hxj : gridTentMap hM L x j = 0 := congrFun hx0 j
  by_contra! h_no_comp
  have hsame : ∀ z ∈ gridCubeFinset d M,
      (if (L z).2 = j then signedLabelReal (L z).1 * gridTentWeight hM z x else 0) *
        signedLabelReal (L u).1 =
      if (L z).2 = j then gridTentWeight hM z x else 0 := by
    intro z hz
    by_cases hj : (L z).2 = j
    · simp only [hj, ↓reduceIte]
      by_cases hw : gridTentWeight hM z x = 0
      · simp [hw]
      · have hw_pos : 0 < gridTentWeight hM z x :=
          lt_of_le_of_ne (gridTentWeight_nonneg hM z x) (Ne.symm hw)
        have hv : intInfNorm z ≤ M := mem_gridCubeFinset_iff.mp hz
        have huv := intInfNorm_sub_le_one_of_gridTentWeight_pos hu hv hwu hw_pos
        rw [(h_no_comp u z hu hv huv hj.symm).symm]
        cases (L u).1 <;> simp [signedLabelReal]
    · simp [hj]
  have hsum_pos : 0 < ∑ z ∈ gridCubeFinset d M,
      if (L z).2 = j then gridTentWeight hM z x else 0 := by
    refine Finset.sum_pos' (fun z _ ↦ ?_) ⟨u, hu_mem, by simp [j, hwu]⟩
    by_cases hj : (L z).2 = j <;> simp [hj, gridTentWeight_nonneg]
  have hsum_zero : (∑ z ∈ gridCubeFinset d M,
      if (L z).2 = j then gridTentWeight hM z x else 0) = 0 := by
    calc (∑ z ∈ gridCubeFinset d M, if (L z).2 = j then gridTentWeight hM z x else 0)
        = ∑ z ∈ gridCubeFinset d M,
            (if (L z).2 = j then signedLabelReal (L z).1 * gridTentWeight hM z x else 0) *
              signedLabelReal (L u).1 :=
          Finset.sum_congr rfl fun z hz ↦ (hsame z hz).symm
      _ = gridTentMap hM L x j * signedLabelReal (L u).1 := by rw [← Finset.sum_mul, gridTentMap]
      _ = 0 := by rw [hxj, zero_mul]
  linarith

end TuckerCubicalGrid

section ShellHomotopy

/-- Positive radial scaling coefficient $\frac{4 - 3 \max(2/3, \|x\|)}{2 \max(1/3, \|x\|)}$ in the
three-shell homotopy. -/
noncomputable def shellCoeffPos {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  (4 - 3 * max (2 / 3) ‖x‖) / (2 * max (1 / 3) ‖x‖)

lemma shellCoeffPos_def {d : ℕ} (x : Fin d → ℝ) :
    shellCoeffPos x = (4 - 3 * max (2 / 3) ‖x‖) / (2 * max (1 / 3) ‖x‖) := rfl

/-- Negative radial scaling coefficient $-\frac{3 \max(2/3, \|x\|) - 2}{2 \max(1/3, \|x\|)}$ in the
three-shell homotopy. -/
noncomputable def shellCoeffNeg {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  -(3 * max (2 / 3) ‖x‖ - 2) / (2 * max (1 / 3) ‖x‖)

lemma shellCoeffNeg_def {d : ℕ} (x : Fin d → ℝ) :
    shellCoeffNeg x = -(3 * max (2 / 3) ‖x‖ - 2) / (2 * max (1 / 3) ‖x‖) := rfl

/-- Target translation coefficient $\min(1, \max(0, 2 - 3 \|x\|))$ in the three-shell homotopy. -/
noncomputable def shellCoeffY {d : ℕ} (x : Fin d → ℝ) : ℝ := min 1 (max 0 (2 - 3 * ‖x‖))

lemma shellCoeffY_def {d : ℕ} (x : Fin d → ℝ) :
    shellCoeffY x = min 1 (max 0 (2 - 3 * ‖x‖)) := rfl

/-- First radial vector argument $c_+(x) \cdot x$ of the three-shell homotopy. -/
noncomputable def shellArgPos {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ := shellCoeffPos x • x

lemma shellArgPos_def {d : ℕ} (x : Fin d → ℝ) : shellArgPos x = shellCoeffPos x • x := rfl

/-- Second radial vector argument $c_-(x) \cdot x$ of the three-shell homotopy. -/
noncomputable def shellArgNeg {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ := shellCoeffNeg x • x

lemma shellArgNeg_def {d : ℕ} (x : Fin d → ℝ) : shellArgNeg x = shellCoeffNeg x • x := rfl

/-- The three-shell continuous antipodal homotopy $f(c_+(x) x) - f(c_-(x) x) - c_y(x) y$ on
$[-1, 1]^d$ reducing Brouwer's invariance of domain to Borsuk's antipodal zero principle. -/
noncomputable def shellHomotopy {d : ℕ} (f : (Fin d → ℝ) → (Fin d → ℝ)) (y x : Fin d → ℝ) :
    Fin d → ℝ :=
  f (shellArgPos x) - f (shellArgNeg x) - shellCoeffY x • y

lemma shellHomotopy_def {d : ℕ} (f : (Fin d → ℝ) → (Fin d → ℝ)) (y x : Fin d → ℝ) :
    shellHomotopy f y x = f (shellArgPos x) - f (shellArgNeg x) - shellCoeffY x • y := rfl

/-- The denominator $2 \max(1/3, \|x\|)$ is strictly positive for all $x \in \mathbb{R}^d$. -/
lemma two_mul_max_one_third_norm_pos {d : ℕ} (x : Fin d → ℝ) : 0 < 2 * max (1 / 3 : ℝ) ‖x‖ := by
  linarith [le_max_left (1 / 3 : ℝ) ‖x‖]

/-- `shellCoeffPos` is continuous on $\mathbb{R}^d$. -/
lemma continuous_shellCoeffPos {d : ℕ} : Continuous (shellCoeffPos (d := d)) :=
  (continuous_const.sub (continuous_const.mul (continuous_const.max continuous_norm))).div
    (continuous_const.mul (continuous_const.max continuous_norm))
    fun x ↦ (two_mul_max_one_third_norm_pos x).ne'

/-- `shellArgPos` is continuous on $\mathbb{R}^d$. -/
lemma continuous_shellArgPos {d : ℕ} : Continuous (shellArgPos (d := d)) :=
  continuous_shellCoeffPos.smul continuous_id

/-- `shellCoeffNeg` is continuous on $\mathbb{R}^d$. -/
lemma continuous_shellCoeffNeg {d : ℕ} : Continuous (shellCoeffNeg (d := d)) :=
  (((continuous_const.mul (continuous_const.max continuous_norm)).sub continuous_const).neg).div
    (continuous_const.mul (continuous_const.max continuous_norm))
    fun x ↦ (two_mul_max_one_third_norm_pos x).ne'

/-- `shellArgNeg` is continuous on $\mathbb{R}^d$. -/
lemma continuous_shellArgNeg {d : ℕ} : Continuous (shellArgNeg (d := d)) :=
  continuous_shellCoeffNeg.smul continuous_id

/-- `shellCoeffY` is continuous on $\mathbb{R}^d$. -/
lemma continuous_shellCoeffY {d : ℕ} : Continuous (shellCoeffY (d := d)) :=
  continuous_const.min
    (continuous_const.max (continuous_const.sub (continuous_const.mul continuous_norm)))

/-- Whenever $2 / 3 \le \|x\|$, `shellCoeffY x` vanishes. -/
lemma shellCoeffY_eq_zero_of_le_norm {d : ℕ} {x : Fin d → ℝ} (hx : 2 / 3 ≤ ‖x‖) :
    shellCoeffY x = 0 := by
  dsimp [shellCoeffY]
  rw [max_eq_left (by linarith : 2 - 3 * ‖x‖ ≤ 0), min_eq_right zero_le_one]

/-- For any $x \in [-1, 1]^d$, `shellArgPos x` belongs to `unitCube d`. -/
lemma shellArgPos_mem_unitCube {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ unitCube d) :
    shellArgPos x ∈ unitCube d := by
  have hx_norm : ‖x‖ ≤ 1 := mem_symmUnitCube_iff_norm_le_one.mp hx
  have hden_pos : 0 < 2 * max (1 / 3 : ℝ) ‖x‖ := two_mul_max_one_third_norm_pos x
  have hmax2 : max (2 / 3 : ℝ) ‖x‖ ≤ 1 := max_le (by norm_num) hx_norm
  have hcoef_nonneg : 0 ≤ shellCoeffPos x := div_nonneg (by linarith) hden_pos.le
  rw [mem_symmUnitCube_iff_norm_le_one, shellArgPos, norm_smul, Real.norm_of_nonneg hcoef_nonneg,
    shellCoeffPos, div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  by_cases h1 : ‖x‖ ≤ 1 / 3
  · rw [max_eq_left h1, max_eq_left (by linarith : ‖x‖ ≤ 2 / 3)]; linarith [norm_nonneg x]
  · rw [max_eq_right (le_of_not_ge h1)]; nlinarith [le_max_left (2 / 3 : ℝ) ‖x‖]

/-- For any $x \in [-1, 1]^d$, `shellArgNeg x` belongs to `unitCube d`. -/
lemma shellArgNeg_mem_unitCube {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ unitCube d) :
    shellArgNeg x ∈ unitCube d := by
  have hx_norm : ‖x‖ ≤ 1 := mem_symmUnitCube_iff_norm_le_one.mp hx
  have hden_pos : 0 < 2 * max (1 / 3 : ℝ) ‖x‖ := two_mul_max_one_third_norm_pos x
  have hm2_ge : (2 / 3 : ℝ) ≤ max (2 / 3 : ℝ) ‖x‖ := le_max_left _ _
  have hm2_le : max (2 / 3 : ℝ) ‖x‖ ≤ 1 := max_le (by norm_num) hx_norm
  have hnum_nonneg : 0 ≤ (3 * max (2 / 3 : ℝ) ‖x‖ - 2) / (2 * max (1 / 3 : ℝ) ‖x‖) :=
    div_nonneg (by linarith) hden_pos.le
  rw [mem_symmUnitCube_iff_norm_le_one, shellArgNeg, norm_smul, shellCoeffNeg, neg_div, norm_neg,
    Real.norm_of_nonneg hnum_nonneg, div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  nlinarith [norm_nonneg x, le_max_right (1 / 3 : ℝ) ‖x‖]

/-- `shellHomotopy f y` is continuous on `unitCube d` whenever `f` is continuous on `unitCube d`. -/
lemma continuousOn_shellHomotopy {d : ℕ} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    (hf_cont : ContinuousOn f (unitCube d)) (y : Fin d → ℝ) :
    ContinuousOn (shellHomotopy f y) (unitCube d) :=
  ((hf_cont.comp continuous_shellArgPos.continuousOn fun _ hx ↦ shellArgPos_mem_unitCube hx).sub
    (hf_cont.comp continuous_shellArgNeg.continuousOn fun _ hx ↦ shellArgNeg_mem_unitCube hx)).sub
    (continuous_shellCoeffY.continuousOn.smul continuousOn_const)

/-- On `symmUnitCubeBoundary d`, `shellHomotopy` is antipodal: $H_{f, y}(-x) = -H_{f, y}(x)$. -/
lemma shellHomotopy_neg_of_mem_symmUnitCubeBoundary {d : ℕ} (f : (Fin d → ℝ) → (Fin d → ℝ))
    (y : Fin d → ℝ) {x : Fin d → ℝ} (hx : x ∈ symmUnitCubeBoundary d) :
    shellHomotopy f y (-x) = -shellHomotopy f y x := by
  have hnorm : ‖x‖ = 1 := mem_symmUnitCubeBoundary_iff_norm_eq_one.mp hx
  have hpos_neg : shellCoeffPos (-x) = shellCoeffPos x := by simp [shellCoeffPos]
  have hneg_neg : shellCoeffNeg (-x) = shellCoeffNeg x := by simp [shellCoeffNeg]
  have hy_zero : shellCoeffY x = 0 := shellCoeffY_eq_zero_of_le_norm (by linarith)
  have hy_neg_zero : shellCoeffY (-x) = 0 :=
    shellCoeffY_eq_zero_of_le_norm (by rw [norm_neg]; linarith)
  have hrel : shellCoeffNeg x = -shellCoeffPos x := by
    dsimp [shellCoeffPos, shellCoeffNeg]
    rw [hnorm, max_eq_right (by norm_num : (2 / 3 : ℝ) ≤ 1),
      max_eq_right (by norm_num : (1 / 3 : ℝ) ≤ 1)]
    norm_num
  dsimp [shellHomotopy, shellArgPos, shellArgNeg]
  rw [hpos_neg, hneg_neg, hy_zero, hy_neg_zero, zero_smul, sub_zero, sub_zero, hrel,
    neg_smul, smul_neg, neg_neg, neg_sub, neg_smul]

/-- If $f(0) = 0$, $f$ is injective on `unitCube d`, $\|f(u)\| \ge \delta$ on
`symmUnitCubeBoundary d`, $\|y\| < \delta$, and $y \notin f(Q_d)$, then `shellHomotopy f y x ≠ 0`
for all $x \in Q_d$. -/
lemma shellHomotopy_ne_zero {d : ℕ} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    (hf0 : f 0 = 0) (hf_inj : Set.InjOn f (unitCube d))
    {δ : ℝ} (hδ : ∀ u ∈ symmUnitCubeBoundary d, δ ≤ ‖f u‖)
    {y : Fin d → ℝ} (hy_norm : ‖y‖ < δ) (hy_not_mem : y ∉ f '' unitCube d)
    {x : Fin d → ℝ} (hx : x ∈ unitCube d) :
    shellHomotopy f y x ≠ 0 := by
  by_cases h1 : ‖x‖ ≤ 1 / 3
  · have hpos : shellCoeffPos x = 3 := by
      dsimp [shellCoeffPos]
      rw [max_eq_left (by linarith : ‖x‖ ≤ 2 / 3), max_eq_left h1]; norm_num
    have hneg : shellCoeffNeg x = 0 := by
      dsimp [shellCoeffNeg]; rw [max_eq_left (by linarith : ‖x‖ ≤ 2 / 3)]; norm_num
    have hy : shellCoeffY x = 1 := by
      dsimp [shellCoeffY]
      rw [max_eq_right (by linarith : (0 : ℝ) ≤ 2 - 3 * ‖x‖), min_eq_left (by linarith)]
    have hmem3 : (3 : ℝ) • x ∈ unitCube d := hpos ▸ shellArgPos_mem_unitCube hx
    dsimp [shellHomotopy, shellArgPos, shellArgNeg]
    rw [hpos, hneg, zero_smul, hf0, sub_zero, hy, one_smul]
    exact fun heq ↦ hy_not_mem ⟨(3 : ℝ) • x, hmem3, sub_eq_zero.mp heq⟩
  · by_cases h2 : ‖x‖ ≤ 2 / 3
    · have hx_pos : 0 < ‖x‖ := by linarith
      have hpos : shellCoeffPos x = ‖x‖⁻¹ := by
        dsimp [shellCoeffPos]; rw [max_eq_left h2, max_eq_right (le_of_not_ge h1)]; ring
      have hneg : shellCoeffNeg x = 0 := by dsimp [shellCoeffNeg]; rw [max_eq_left h2]; norm_num
      have hy : shellCoeffY x = 2 - 3 * ‖x‖ := by
        dsimp [shellCoeffY]
        rw [max_eq_right (by linarith : (0 : ℝ) ≤ 2 - 3 * ‖x‖), min_eq_right (by linarith)]
      have hu_bd : ‖x‖⁻¹ • x ∈ symmUnitCubeBoundary d := by
        rw [mem_symmUnitCubeBoundary_iff_norm_eq_one, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']
      have hfu_ge : δ ≤ ‖f (‖x‖⁻¹ • x)‖ := hδ _ hu_bd
      have hrhs_lt : ‖(2 - 3 * ‖x‖) • y‖ < δ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 2 - 3 * ‖x‖)]
        nlinarith [norm_nonneg y]
      dsimp [shellHomotopy, shellArgPos, shellArgNeg]
      rw [hpos, hneg, zero_smul, hf0, sub_zero, hy]
      exact fun heq ↦ by rw [sub_eq_zero.mp heq] at hfu_ge; linarith
    · have hx_low : 2 / 3 ≤ ‖x‖ := le_of_not_ge h2
      have hx_pos : 0 < ‖x‖ := by linarith
      dsimp [shellHomotopy]
      rw [shellCoeffY_eq_zero_of_le_norm hx_low, zero_smul, sub_zero]
      intro heq
      have hsub : (shellCoeffPos x - shellCoeffNeg x) • x = 0 := by
        rw [sub_smul]
        exact sub_eq_zero.mpr (hf_inj (shellArgPos_mem_unitCube hx)
          (shellArgNeg_mem_unitCube hx) (sub_eq_zero.mp heq))
      rcases smul_eq_zero.mp hsub with hcoef | hzero
      · have hdiff : shellCoeffPos x - shellCoeffNeg x = 1 / ‖x‖ := by
          dsimp [shellCoeffPos, shellCoeffNeg]
          rw [max_eq_right hx_low, max_eq_right (by linarith : 1 / 3 ≤ ‖x‖)]
          have : (2 * ‖x‖ : ℝ) ≠ 0 := by linarith
          field_simp; ring
        rw [hdiff, div_eq_zero_iff] at hcoef
        rcases hcoef with h10 | hx0 <;> [norm_num at h10; linarith]
      · exact (norm_pos_iff.mp hx_pos) hzero

end ShellHomotopy
