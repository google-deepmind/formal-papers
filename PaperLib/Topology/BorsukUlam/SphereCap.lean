module

public import PaperLib.Topology.BorsukUlam.AntipodalSphere

/-!
# Antipodal Sphere Poles, Equatorial Inclusions, and the Northern-Cap Contraction

This module develops the geometry of $\mathbb{Z}/2\mathbb{Z}$-equivariant equatorial and polar
inclusions on unit Euclidean spheres $S^{n-1} = \mathrm{AntipodalSphere}\ n$, distinguished north
and south poles, coordinate-extension inclusions, the normalized tail projection, the northern-cap
radial-projection homotopy contracting the equatorial inclusion $S^{n-1} \hookrightarrow S^n$ to
the north pole upon restricting to the trivial subgroup, the $\mathbb{Z}/2\mathbb{Z}$-equivariant
homeomorphism $\mathbb{Z}/2\mathbb{Z} \cong_{\mathbb{Z}/2\mathbb{Z}} S^0$, and the trivial-subgroup
nullhomotopy of iterated equatorial inclusions.

## Main declarations

* `AntipodalSphere.sphereInlFun`, `AntipodalSphere.sphereInrFun`, `AntipodalSphere.northPole`,
  `AntipodalSphere.southPole`, `AntipodalSphere.instNontrivialSucc`, `AntipodalSphere.castLeInl`,
  and `AntipodalSphere.castSuccInl`: equatorial and polar inclusions, distinguished poles,
  nontriviality, and coordinate-extension inclusions on unit spheres.
* `AntipodalSphere.normalizedTail`, `AntipodalSphere.sphereUnjoinParam`,
  `AntipodalSphere.sphereCapPath`, and `AntipodalSphere.sphereCapHomotopy`: normalized tail
  projection, piecewise-linear unjoin parameter, and northern-cap contraction homotopy.
* `AntipodalSphere.sphereInl`, `sphereInr`, `sphereToZMod2`, and
  `zmod2EquivariantHomeomorphSphereOne`: bundled $\mathbb{Z}/2\mathbb{Z}$-equivariant inclusions
  and the equivariant homeomorphism $\mathbb{Z}/2\mathbb{Z} \cong_{\mathbb{Z}/2\mathbb{Z}} S^0$.
* `AntipodalSphere.castLe`, `AntipodalSphere.sphereInlIterated`,
  `AntipodalSphere.sphereInl_restrictSubgroup_bot_homotopic_const`,
  `AntipodalSphere.sphereInlIterated_restrictSubgroup_bot_homotopic_const`, and
  `AntipodalSphere.isConstantClass_restrictSubgroup_bot_postcomp_sphereInlIterated`: bundled
  coordinate-extension and iterated equatorial inclusions and their trivial-subgroup nullhomotopy.
-/

@[expose] public section

section AntipodalSpherePolesInclusionsAndCap

open unitInterval

namespace AntipodalSphere

variable {n : ℕ}

/-- The sphere $S^{-1} = \mathrm{AntipodalSphere}\ 0 \subset \mathbb{R}^0$ is empty. -/
instance instIsEmptyZero : IsEmpty (AntipodalSphere 0) := by
  refine ⟨fun x ↦ ?_⟩
  have h := sum_sq_val x
  simp at h

variable (n) in
/-- `sphereInlFun n` is the equatorial inclusion `AntipodalSphere n → AntipodalSphere (n + 1)`
prepending `0` at the head coordinate (`u ↦ (0, u)`). -/
def sphereInlFun (u : AntipodalSphere n) : AntipodalSphere (n + 1) :=
  ⟨euclideanCons 0 u.val, by
    rw [mem_sphere_iff_sum_sq, sum_sq_euclideanCons, sum_sq_val]
    ring⟩

lemma sphereInlFun_def (u : AntipodalSphere n) : (sphereInlFun n u).val =
    euclideanCons 0 u.val := rfl

/-- The head coordinate of `sphereInlFun n u` is `0`. -/
@[simp, grind =]
lemma sphereInlFun_zero (u : AntipodalSphere n) : (sphereInlFun n u).val 0 = 0 := rfl

/-- The successor coordinate `i.succ` of `sphereInlFun n u` is `u.1 i`. -/
@[simp, grind =]
lemma sphereInlFun_succ (u : AntipodalSphere n) (i : Fin n) :
    (sphereInlFun n u).val i.succ = u.val i := rfl

variable (n) in
/-- `sphereInlFun n` is continuous. -/
lemma continuous_sphereInlFun : Continuous (sphereInlFun n) :=
  (continuous_euclideanCons continuous_const continuous_val).subtype_mk _

/-- `sphereInlFun n` is `Multiplicative (ZMod 2)`-equivariant. -/
lemma sphereInlFun_smul (g : Multiplicative (ZMod 2)) (u : AntipodalSphere n) :
    sphereInlFun n (g • u) = g • sphereInlFun n u := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [sphereInlFun_zero, val_smul_apply, mul_zero]
  · simp only [sphereInlFun_succ, val_smul_apply]

variable (n) in
/-- `sphereInrFun n` is the polar inclusion `Multiplicative (ZMod 2) → AntipodalSphere (n + 1)`
sending `g` to `(zmod2Sign g, 0)`. -/
def sphereInrFun (g : Multiplicative (ZMod 2)) : AntipodalSphere (n + 1) :=
  ⟨euclideanCons (zmod2Sign g) 0, by
    rw [mem_sphere_iff_sum_sq, sum_sq_euclideanCons, zmod2Sign_sq]
    simp⟩

lemma sphereInrFun_def (g : Multiplicative (ZMod 2)) :
    (sphereInrFun n g).val = euclideanCons (zmod2Sign g) 0 := rfl

/-- The head coordinate of `sphereInrFun n g` is `zmod2Sign g`. -/
@[simp, grind =]
lemma sphereInrFun_zero (g : Multiplicative (ZMod 2)) :
    (sphereInrFun n g).val 0 = zmod2Sign g := rfl

/-- The successor coordinate `i.succ` of `sphereInrFun n g` is `0`. -/
@[simp, grind =]
lemma sphereInrFun_succ (g : Multiplicative (ZMod 2)) (i : Fin n) :
    (sphereInrFun n g).val i.succ = 0 := rfl

variable (n) in
/-- `sphereInrFun n` is continuous. -/
lemma continuous_sphereInrFun : Continuous (sphereInrFun n) :=
  continuous_of_discreteTopology

/-- `sphereInrFun n` is `Multiplicative (ZMod 2)`-equivariant. -/
lemma sphereInrFun_smul (h g : Multiplicative (ZMod 2)) :
    sphereInrFun n (h • g) = h • sphereInrFun n g := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [sphereInrFun_zero, val_smul_apply, smul_eq_mul, zmod2Sign_mul]
  · simp only [sphereInrFun_succ, val_smul_apply, mul_zero]

variable (n) in
/-- `northPole n` is the north pole `(1, 0, ..., 0) ∈ AntipodalSphere (n + 1)`. -/
def northPole : AntipodalSphere (n + 1) :=
  sphereInrFun n 1

variable (n) in
lemma northPole_def : northPole n = sphereInrFun n 1 := rfl

variable (n) in
/-- `southPole n` is the south pole `(-1, 0, ..., 0) ∈ AntipodalSphere (n + 1)`. -/
def southPole : AntipodalSphere (n + 1) :=
  sphereInrFun n (Multiplicative.ofAdd (1 : ZMod 2))

variable (n) in
lemma southPole_def : southPole n = sphereInrFun n (Multiplicative.ofAdd (1 : ZMod 2)) := rfl

/-- Every sphere $S^m = \mathrm{AntipodalSphere}\ (m + 1)$ is nonempty, witnessed by
`northPole m`. -/
instance instNonemptySucc (m : ℕ) : Nonempty (AntipodalSphere (m + 1)) :=
  ⟨northPole m⟩

/-- Whenever `0 < n`, the unit Euclidean sphere $S^{n-1} = \mathrm{AntipodalSphere}\ n \subset
\mathbb{R}^n$ is nonempty. -/
lemma nonempty_of_pos (hn : 0 < n) : Nonempty (AntipodalSphere n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  exact instNonemptySucc m

/-- The head coordinate of `northPole n` is `1`. -/
@[simp, grind =]
lemma northPole_zero : (northPole n).val 0 = 1 := zmod2Sign_one

/-- Every successor coordinate of `northPole n` is `0`. -/
@[simp, grind =]
lemma northPole_succ (i : Fin n) : (northPole n).val i.succ = 0 := rfl

/-- The head coordinate of `southPole n` is `-1`. -/
@[simp, grind =]
lemma southPole_zero : (southPole n).val 0 = -1 := zmod2Sign_gen

/-- Every successor coordinate of `southPole n` is `0`. -/
@[simp, grind =]
lemma southPole_succ (i : Fin n) : (southPole n).val i.succ = 0 := rfl

/-- At any nonzero coordinate `i ≠ 0`, `(sphereInrFun n g).1 i = 0`. -/
@[simp, grind =]
lemma sphereInrFun_of_ne_zero (g : Multiplicative (ZMod 2)) {i : Fin (n + 1)} (hi : i ≠ 0) :
    (sphereInrFun n g).val i = 0 := by
  cases i using Fin.cases with
  | zero => exact absurd rfl hi
  | succ j => rfl

/-- At any nonzero coordinate `i ≠ 0`, `(northPole n).1 i = 0`. -/
@[simp, grind =]
lemma northPole_of_ne_zero {i : Fin (n + 1)} (hi : i ≠ 0) : (northPole n).val i = 0 :=
  sphereInrFun_of_ne_zero 1 hi

/-- At any nonzero coordinate `i ≠ 0`, `(southPole n).1 i = 0`. -/
@[simp, grind =]
lemma southPole_of_ne_zero {i : Fin (n + 1)} (hi : i ≠ 0) : (southPole n).val i = 0 :=
  sphereInrFun_of_ne_zero (Multiplicative.ofAdd (1 : ZMod 2)) hi

/-- Acting by `g : Multiplicative (ZMod 2)` on `northPole n` gives `sphereInrFun n g`. -/
lemma zmod2_smul_northPole (g : Multiplicative (ZMod 2)) :
    g • northPole n = sphereInrFun n g := by
  rw [northPole_def, ← sphereInrFun_smul, smul_eq_mul, mul_one]

/-- The generator `Multiplicative.ofAdd 1` sends `northPole n` to `southPole n`. -/
@[simp, grind =]
lemma gen_smul_northPole : Multiplicative.ofAdd (1 : ZMod 2) • northPole n = southPole n :=
  zmod2_smul_northPole (Multiplicative.ofAdd (1 : ZMod 2))

/-- The north and south poles of `AntipodalSphere (n + 1)` are distinct. -/
lemma northPole_ne_southPole : northPole n ≠ southPole n := by
  intro h
  have h0 : (northPole n).val 0 = (southPole n).val 0 :=
    congrArg (fun x : AntipodalSphere (n + 1) ↦ x.val 0) h
  rw [northPole_zero, southPole_zero] at h0
  linarith

/-- Every sphere `AntipodalSphere (n + 1)` is nontrivial, witnessed by its distinct north and south
poles. -/
instance instNontrivialSucc (n : ℕ) : Nontrivial (AntipodalSphere (n + 1)) :=
  ⟨⟨northPole n, southPole n, northPole_ne_southPole⟩⟩

/-- Every point of $S^0 = \mathrm{AntipodalSphere}\ 1$ is either `northPole 0` or `southPole 0`. -/
lemma eq_northPole_or_southPole (x : AntipodalSphere 1) : x = northPole 0 ∨ x = southPole 0 := by
  rcases sq_eq_one_iff.mp (sq_head_sphere_one x) with hx | hx
  · left; ext i; rw [Subsingleton.elim i 0, hx, northPole_zero]
  · right; ext i; rw [Subsingleton.elim i 0, hx, southPole_zero]

/-- `castLeInl h` is the equatorial inclusion `AntipodalSphere k → AntipodalSphere m` for `k ≤ m`
extending coordinates by `0` for indices `i ≥ k`. -/
def castLeInl {k m : ℕ} (h : k ≤ m) (x : AntipodalSphere k) : AntipodalSphere m :=
  ⟨WithLp.toLp 2 (fun i : Fin m ↦ if hi : i.val < k then x.val ⟨i.val, hi⟩ else 0), by
    rw [mem_sphere_iff_sum_sq]
    have hsum : (∑ i : Fin m, (if hi : i.val < k then x.val ⟨i.val, hi⟩ else 0) ^ 2) =
        ∑ j : Fin k, (x.val j) ^ 2 := by
      let f : Fin m → ℝ := fun i ↦ (if hi : i.val < k then x.val ⟨i.val, hi⟩ else 0) ^ 2
      have hsub : (∑ j : Fin k, (x.val j) ^ 2) =
          ∑ j ∈ (Finset.univ : Finset (Fin k)), f (Fin.castLE h j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [f, j.isLt]
      have himg : (∑ i ∈ Finset.image (Fin.castLE h) Finset.univ, f i) =
          ∑ j ∈ (Finset.univ : Finset (Fin k)), f (Fin.castLE h j) :=
        Finset.sum_image (fun j₁ _ j₂ _ hj ↦ Fin.ext (by simpa using congrArg Fin.val hj))
      rw [hsub, ← himg]
      symm
      refine Finset.sum_subset (f := f)
        (Finset.subset_univ (Finset.image (Fin.castLE h) Finset.univ)) fun i _ hi ↦ ?_
      have hge : ¬ (i.val < k) := fun hlt ↦
        hi (Finset.mem_image.mpr ⟨(⟨i.val, hlt⟩ : Fin k), Finset.mem_univ _, Fin.ext rfl⟩)
      simp [f, hge]
    exact hsum.trans (sum_sq_val x)⟩

lemma castLeInl_def {k m : ℕ} (h : k ≤ m) (x : AntipodalSphere k) :
    (castLeInl h x).val =
      WithLp.toLp 2 (fun i : Fin m ↦ if hi : i.val < k then x.val ⟨i.val, hi⟩ else 0) := rfl

/-- Coordinate `i` of `castLeInl h x` equals `x.1 ⟨i.1, hi⟩` when `i.1 < k` and `0` otherwise. -/
@[simp, grind =]
lemma castLeInl_apply {k m : ℕ} (h : k ≤ m) (x : AntipodalSphere k) (i : Fin m) :
    (castLeInl h x).val i = if hi : i.val < k then x.val ⟨i.val, hi⟩ else 0 := rfl

/-- `castLeInl h` is continuous for every `h : k ≤ m`. -/
lemma continuous_castLeInl {k m : ℕ} (h : k ≤ m) : Continuous (castLeInl h) := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  by_cases hi : i.val < k
  · simp only [hi, ↓reduceDIte]
    exact (EuclideanSpace.proj ⟨i.val, hi⟩).continuous.comp continuous_val
  · simp only [hi, ↓reduceDIte]
    exact continuous_const

/-- `castLeInl h` is `Multiplicative (ZMod 2)`-equivariant. -/
lemma castLeInl_smul {k m : ℕ} (h : k ≤ m) (g : Multiplicative (ZMod 2)) (x : AntipodalSphere k) :
    castLeInl h (g • x) = g • castLeInl h x := by
  ext i
  by_cases hi : i.val < k <;> simp [hi]

variable (n) in
/-- `castSuccInl n` is the equatorial inclusion `AntipodalSphere n → AntipodalSphere (n + 1)`
appending `0` at the last coordinate (`Fin.last n`). -/
def castSuccInl (x : AntipodalSphere n) : AntipodalSphere (n + 1) :=
  castLeInl (Nat.le_succ n) x

lemma castSuccInl_def (x : AntipodalSphere n) :
    castSuccInl n x = castLeInl (Nat.le_succ n) x := rfl

/-- Coordinate `i` of `castSuccInl n x` equals `x.1 ⟨i.1, hi⟩` when `i.1 < n` and `0` otherwise. -/
@[simp, grind =]
lemma castSuccInl_apply (x : AntipodalSphere n) (i : Fin (n + 1)) :
    (castSuccInl n x).val i = if hi : i.val < n then x.val ⟨i.val, hi⟩ else 0 := rfl

/-- `castSuccInl n` is `Multiplicative (ZMod 2)`-equivariant. -/
lemma castSuccInl_smul (g : Multiplicative (ZMod 2)) (x : AntipodalSphere n) :
    castSuccInl n (g • x) = g • castSuccInl n x :=
  castLeInl_smul (Nat.le_succ n) g x

/-- The tail of `(sphereInlFun n u).1` is `u.1`. -/
@[simp, grind =]
lemma euclideanTail_sphereInlFun (u : AntipodalSphere n) :
    euclideanTail (sphereInlFun n u).val = u.val := by ext i; simp

/-- The tail of `(sphereInrFun n g).1` is `0`. -/
@[simp, grind =]
lemma euclideanTail_sphereInrFun (g : Multiplicative (ZMod 2)) :
    euclideanTail (sphereInrFun n g).val = 0 := by ext i; simp

/-- The tail of `(northPole n).1` is `0`. -/
@[simp, grind =]
lemma euclideanTail_northPole : euclideanTail (northPole n).val = 0 :=
  euclideanTail_sphereInrFun 1

/-- The tail of `(southPole n).1` is `0`. -/
@[simp, grind =]
lemma euclideanTail_southPole : euclideanTail (southPole n).val = 0 :=
  euclideanTail_sphereInrFun (Multiplicative.ofAdd (1 : ZMod 2))

/-- `normalizedTail y` returns the normalized tail vector
`‖euclideanTail y.1‖⁻¹ • euclideanTail y.1 ∈ AntipodalSphere (n + 1)` for
`y : AntipodalSphere (n + 2)` (defaulting to `northPole n` at the poles where the tail is `0`). -/
noncomputable def normalizedTail (y : AntipodalSphere (n + 2)) : AntipodalSphere (n + 1) :=
  if hw : euclideanTail y.val = 0 then
    northPole n
  else
    ⟨‖euclideanTail y.val‖⁻¹ • euclideanTail y.val, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]⟩

/-- When `euclideanTail y.1 = 0`, `normalizedTail y` defaults to `northPole n`. -/
@[simp, grind =]
lemma normalizedTail_of_eq_zero {y : AntipodalSphere (n + 2)} (hw : euclideanTail y.val = 0) :
    normalizedTail y = northPole n := by
  simp [normalizedTail, hw]

/-- Whenever `|y.1 0| < 1`, `euclideanTail y.1 ≠ 0`. -/
lemma euclideanTail_ne_zero_of_abs_lt_one {y : AntipodalSphere (n + 2)} (hy : |y.val 0| < 1) :
    euclideanTail y.val ≠ 0 := by
  intro h0
  have hsq := head_sq_add_norm_tail_sq y
  rw [h0, norm_zero, ← sq_abs] at hsq
  nlinarith [abs_nonneg (y.val 0)]

/-- Whenever `euclideanTail y.1 ≠ 0`, the ambient vector of `normalizedTail y` is
`‖euclideanTail y.1‖⁻¹ • euclideanTail y.1`. -/
@[simp, grind =]
lemma normalizedTail_val_of_ne_zero {y : AntipodalSphere (n + 2)} (hw : euclideanTail y.val ≠ 0) :
    (normalizedTail y).val = ‖euclideanTail y.val‖⁻¹ • euclideanTail y.val := by
  simp [normalizedTail, hw]

/-- Evaluating `normalizedTail` on the equatorial inclusion `sphereInlFun (n + 1) u` recovers
`u`. -/
@[simp, grind =]
lemma normalizedTail_sphereInlFun (u : AntipodalSphere (n + 1)) :
    normalizedTail (sphereInlFun (n + 1) u) = u := by
  have hu : euclideanTail (sphereInlFun (n + 1) u).val ≠ 0 := by
    rw [euclideanTail_sphereInlFun]
    exact norm_ne_zero_iff.mp (by rw [norm_val]; exact one_ne_zero)
  ext i
  simp only [normalizedTail_val_of_ne_zero hu, euclideanTail_sphereInlFun, PiLp.smul_apply,
    smul_eq_mul, norm_val, inv_one, one_mul]

/-- Whenever `|y.1 0| < 1`, `normalizedTail` is `Multiplicative (ZMod 2)`-equivariant at `y`. -/
lemma normalizedTail_smul_of_abs_lt_one (g : Multiplicative (ZMod 2))
    {y : AntipodalSphere (n + 2)} (hy : |y.val 0| < 1) :
    normalizedTail (g • y) = g • normalizedTail y := by
  have hw : euclideanTail y.val ≠ 0 := euclideanTail_ne_zero_of_abs_lt_one hy
  have hgw : euclideanTail (g • y).val ≠ 0 := by
    rw [val_smul, euclideanTail_smul]
    exact smul_ne_zero (zmod2Sign_ne_zero g) hw
  ext i
  rw [val_smul_apply, normalizedTail_val_of_ne_zero hgw, normalizedTail_val_of_ne_zero hw]
  simp only [val_smul, euclideanTail_smul, norm_smul, Real.norm_eq_abs, abs_zmod2Sign, one_mul,
    PiLp.smul_apply, smul_eq_mul]
  ring

/-- `normalizedTail` is continuous at every `y₀ : AntipodalSphere (n + 2)` with `|y₀.1 0| < 1`. -/
lemma continuousAt_normalizedTail {y₀ : AntipodalSphere (n + 2)} (hy₀ : |y₀.val 0| < 1) :
    ContinuousAt normalizedTail y₀ := by
  have hopen : IsOpen {y : AntipodalSphere (n + 2) | |y.val 0| < 1} :=
    isOpen_lt (continuous_abs.comp ((EuclideanSpace.proj 0).continuous.comp continuous_val))
      continuous_const
  have hw₀ : ‖euclideanTail y₀.val‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (euclideanTail_ne_zero_of_abs_lt_one hy₀)
  have htail : ContinuousAt (fun y : AntipodalSphere (n + 2) ↦ euclideanTail y.val) y₀ :=
    (continuous_euclideanTail.comp continuous_val).continuousAt
  have hsmul : ContinuousAt
      (fun y : AntipodalSphere (n + 2) ↦ ‖euclideanTail y.val‖⁻¹ • euclideanTail y.val) y₀ :=
    (htail.norm.inv₀ hw₀).smul htail
  have hind : Topology.IsInducing (fun x : AntipodalSphere (n + 1) ↦ x.val) := ⟨rfl⟩
  rw [hind.continuousAt_iff]
  refine hsmul.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hy₀] with y hy
  exact normalizedTail_val_of_ne_zero (euclideanTail_ne_zero_of_abs_lt_one hy)

/-- `sphereUnjoinParam z` is the piecewise-linear parameter
$\tau(z) = \mathrm{proj}_{[0, 1]}(3|z| - 1) \in I$. -/
noncomputable def sphereUnjoinParam (z : ℝ) : I :=
  Set.projIcc 0 1 zero_le_one (3 * |z| - 1)

lemma sphereUnjoinParam_def (z : ℝ) :
    sphereUnjoinParam z = Set.projIcc 0 1 zero_le_one (3 * |z| - 1) := rfl

/-- `sphereUnjoinParam` is continuous. -/
lemma continuous_sphereUnjoinParam : Continuous sphereUnjoinParam :=
  continuous_projIcc.comp ((continuous_const.mul continuous_abs).sub continuous_const)

/-- `sphereUnjoinParam` is even (`sphereUnjoinParam (-z) = sphereUnjoinParam z`). -/
@[simp, grind =]
lemma sphereUnjoinParam_neg (z : ℝ) : sphereUnjoinParam (-z) = sphereUnjoinParam z := by
  simp [sphereUnjoinParam, abs_neg]

/-- `sphereUnjoinParam |z|` equals `sphereUnjoinParam z`. -/
@[simp, grind =]
lemma sphereUnjoinParam_abs (z : ℝ) : sphereUnjoinParam |z| = sphereUnjoinParam z := by
  simp [sphereUnjoinParam]

/-- Multiplying `z` by `zmod2Sign g` leaves `sphereUnjoinParam` invariant. -/
@[simp, grind =]
lemma sphereUnjoinParam_zmod2Sign_mul (g : Multiplicative (ZMod 2)) (z : ℝ) :
    sphereUnjoinParam (zmod2Sign g * z) = sphereUnjoinParam z := by
  simp [sphereUnjoinParam, abs_mul, abs_zmod2Sign]

/-- When `|z| ≤ 1/3`, `sphereUnjoinParam z = 0`. -/
lemma sphereUnjoinParam_eq_zero_of_abs_le {z : ℝ} (hz : |z| ≤ 1 / 3) :
    sphereUnjoinParam z = 0 :=
  Set.projIcc_of_le_left zero_le_one (by linarith)

/-- When `2/3 ≤ |z|`, `sphereUnjoinParam z = 1`. -/
lemma sphereUnjoinParam_eq_one_of_le_abs {z : ℝ} (hz : 2 / 3 ≤ |z|) :
    sphereUnjoinParam z = 1 :=
  Set.projIcc_of_right_le zero_le_one (by linarith)

/-- At `0`, `sphereUnjoinParam 0 = 0`. -/
@[simp, grind =]
lemma sphereUnjoinParam_zero : sphereUnjoinParam 0 = 0 :=
  sphereUnjoinParam_eq_zero_of_abs_le (by norm_num)

/-- At `1`, `sphereUnjoinParam 1 = 1`. -/
@[simp, grind =]
lemma sphereUnjoinParam_one : sphereUnjoinParam 1 = 1 :=
  sphereUnjoinParam_eq_one_of_le_abs (by norm_num)

variable (n) in
/-- The head coordinate `y ↦ y.1 0` is continuous on `AntipodalSphere (n + 1)`. -/
lemma continuous_head : Continuous (fun y : AntipodalSphere (n + 1) ↦ y.val 0) :=
  (EuclideanSpace.proj 0).continuous.comp continuous_val

/-- `sphereOneEquatorialPoint` is the equatorial point `(0, 1) ∈ AntipodalSphere 2` on
$S^1 \subset \mathbb{R}^2$. -/
def sphereOneEquatorialPoint : AntipodalSphere 2 :=
  sphereInlFun 1 (northPole 0)

lemma sphereOneEquatorialPoint_def : sphereOneEquatorialPoint = sphereInlFun 1 (northPole 0) := rfl

/-- The head coordinate of `sphereOneEquatorialPoint` is `0`. -/
@[simp, grind =]
lemma sphereOneEquatorialPoint_zero : sphereOneEquatorialPoint.val 0 = 0 := rfl

/-- Coordinate `1` of `sphereOneEquatorialPoint` is `1`. -/
@[simp, grind =]
lemma sphereOneEquatorialPoint_one : sphereOneEquatorialPoint.val 1 = 1 := by
  change (sphereInlFun 1 (northPole 0)).val (0 : Fin 1).succ = 1
  rw [sphereInlFun_succ, northPole_zero]

/-- `sphereOneEquatorialPoint` is distinct from `northPole 1 = (1, 0)`. -/
lemma sphereOneEquatorialPoint_ne_northPole : sphereOneEquatorialPoint ≠ northPole 1 := by
  intro h
  have h0 := congrArg (fun x : AntipodalSphere 2 ↦ x.val 0) h
  simp at h0

/-- `sphereOneEquatorialPoint` is distinct from `southPole 1 = (-1, 0)`. -/
lemma sphereOneEquatorialPoint_ne_southPole : sphereOneEquatorialPoint ≠ southPole 1 := by
  intro h
  have h0 := congrArg (fun x : AntipodalSphere 2 ↦ x.val 0) h
  simp at h0

/-- `sphereCapPath t x` is the straight-line chord `(1 - t) • (0, x) + t • (1, 0)` in
`EuclideanSpace ℝ (Fin (n + 1))` connecting `sphereInlFun n x` to `northPole n`. -/
noncomputable def sphereCapPath (t : I) (x : AntipodalSphere n) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (1 - (t : ℝ)) • (sphereInlFun n x).val + (t : ℝ) • (northPole n).val

lemma sphereCapPath_def (t : I) (x : AntipodalSphere n) :
    sphereCapPath t x = (1 - (t : ℝ)) • (sphereInlFun n x).val + (t : ℝ) • (northPole n).val := rfl

/-- At `t = 0`, `sphereCapPath 0 x` is `(sphereInlFun n x).1`. -/
@[simp, grind =]
lemma sphereCapPath_zero_left (x : AntipodalSphere n) :
    sphereCapPath 0 x = (sphereInlFun n x).val := by simp [sphereCapPath]

/-- At `t = 1`, `sphereCapPath 1 x` is `(northPole n).1`. -/
@[simp, grind =]
lemma sphereCapPath_one_left (x : AntipodalSphere n) :
    sphereCapPath 1 x = (northPole n).val := by simp [sphereCapPath]

/-- The head coordinate of `sphereCapPath t x` is `(t : ℝ)`. -/
@[simp, grind =]
lemma sphereCapPath_apply_zero (t : I) (x : AntipodalSphere n) :
    sphereCapPath t x 0 = (t : ℝ) := by simp [sphereCapPath]

/-- Coordinate `i.succ` of `sphereCapPath t x` is `(1 - (t : ℝ)) * x.1 i`. -/
@[simp, grind =]
lemma sphereCapPath_apply_succ (t : I) (x : AntipodalSphere n) (i : Fin n) :
    sphereCapPath t x i.succ = (1 - (t : ℝ)) * x.val i := by simp [sphereCapPath]

/-- The sum of squares of the coordinates of `sphereCapPath t x` equals
`(t : ℝ) ^ 2 + (1 - (t : ℝ)) ^ 2`. -/
lemma sum_sq_sphereCapPath (t : I) (x : AntipodalSphere n) :
    ∑ i : Fin (n + 1), (sphereCapPath t x i) ^ 2 = (t : ℝ) ^ 2 + (1 - (t : ℝ)) ^ 2 := by
  rw [Fin.sum_univ_succ, sphereCapPath_apply_zero]
  have htail : (∑ i : Fin n, (sphereCapPath t x i.succ) ^ 2) =
      (1 - (t : ℝ)) ^ 2 * ∑ i : Fin n, (x.val i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sphereCapPath_apply_succ, mul_pow]
  rw [htail, sum_sq_val x, mul_one]

/-- The chord `sphereCapPath t x` has strictly positive norm for every `t : I` and
`x : AntipodalSphere n`. -/
lemma sphereCapPath_norm_pos (t : I) (x : AntipodalSphere n) : 0 < ‖sphereCapPath t x‖ := by
  rw [norm_pos_iff]
  intro h0
  have hsq : ∑ i : Fin (n + 1), (sphereCapPath t x i) ^ 2 = 0 := by simp [h0]
  rw [sum_sq_sphereCapPath] at hsq
  nlinarith

/-- `sphereCapHomotopy` is the northern-cap homotopy
`I → AntipodalSphere n → AntipodalSphere (n + 1)` contracting the equatorial inclusion
`sphereInlFun n` to the constant map at `northPole n`. -/
noncomputable def sphereCapHomotopy (t : I) (x : AntipodalSphere n) : AntipodalSphere (n + 1) :=
  ⟨‖sphereCapPath t x‖⁻¹ • sphereCapPath t x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (ne_of_gt (sphereCapPath_norm_pos t x))]⟩

/-- The ambient vector of `sphereCapHomotopy t x` is
`‖sphereCapPath t x‖⁻¹ • sphereCapPath t x`. -/
@[simp, grind =]
lemma val_sphereCapHomotopy (t : I) (x : AntipodalSphere n) :
    (sphereCapHomotopy t x).val = ‖sphereCapPath t x‖⁻¹ • sphereCapPath t x := rfl

/-- `sphereCapHomotopy` is jointly continuous on `I × AntipodalSphere n`. -/
lemma continuous_sphereCapHomotopy :
    Continuous (fun p : I × AntipodalSphere n ↦ sphereCapHomotopy p.1 p.2) := by
  have hpath : Continuous (fun p : I × AntipodalSphere n ↦ sphereCapPath p.1 p.2) :=
    ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
      (continuous_val.comp ((continuous_sphereInlFun n).comp continuous_snd))).add
      ((continuous_subtypeVal.comp continuous_fst).smul continuous_const)
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_norm.comp hpath).inv₀
    (fun p ↦ ne_of_gt (sphereCapPath_norm_pos p.1 p.2))).smul hpath

/-- At `t = 0`, `sphereCapHomotopy 0 x` is `sphereInlFun n x`. -/
@[simp, grind =]
lemma sphereCapHomotopy_zero (x : AntipodalSphere n) :
    sphereCapHomotopy 0 x = sphereInlFun n x := by
  ext i
  simp only [val_sphereCapHomotopy, sphereCapPath_zero_left, PiLp.smul_apply, smul_eq_mul,
    norm_val, inv_one, one_mul]

/-- At `t = 1`, `sphereCapHomotopy 1 x` is `northPole n`. -/
@[simp, grind =]
lemma sphereCapHomotopy_one (x : AntipodalSphere n) :
    sphereCapHomotopy 1 x = northPole n := by
  ext i
  simp only [val_sphereCapHomotopy, sphereCapPath_one_left, PiLp.smul_apply, smul_eq_mul,
    norm_val, inv_one, one_mul]

end AntipodalSphere

end AntipodalSpherePolesInclusionsAndCap

section SphereBundledMaps

namespace AntipodalSphere

/-- Every element of the trivial subgroup `⊥ : Subgroup (Multiplicative (ZMod 2))` fixes
`northPole n`. -/
lemma smul_northPole_bot (n : ℕ) (k : (⊥ : Subgroup (Multiplicative (ZMod 2)))) :
    k • northPole n = northPole n := by
  have hk : k = 1 := Subtype.ext (Subgroup.mem_bot.mp k.property)
  rw [hk, one_smul]

/-- `sphereInl n` is the bundled $\mathbb{Z}/2\mathbb{Z}$-equivariant equatorial inclusion
`AntipodalSphere n → AntipodalSphere (n + 1)` prepending `0` at the head coordinate. -/
def sphereInl (n : ℕ) :
    EquivariantMap (Multiplicative (ZMod 2)) (AntipodalSphere n) (AntipodalSphere (n + 1)) where
  toContinuousMap := ⟨sphereInlFun n, continuous_sphereInlFun n⟩
  map_smul' := sphereInlFun_smul

lemma sphereInl_def (n : ℕ) :
    sphereInl n = ⟨⟨sphereInlFun n, continuous_sphereInlFun n⟩, sphereInlFun_smul⟩ := rfl

/-- Evaluating `sphereInl n` at `u` returns `sphereInlFun n u`. -/
@[simp, grind =]
lemma sphereInl_apply (n : ℕ) (u : AntipodalSphere n) : sphereInl n u = sphereInlFun n u := rfl

end AntipodalSphere

export AntipodalSphere (sphereInl sphereInl_apply)

/-- `sphereInr n` is the bundled $\mathbb{Z}/2\mathbb{Z}$-equivariant polar inclusion
`Multiplicative (ZMod 2) → AntipodalSphere (n + 1)` sending `g` to `(zmod2Sign g, 0)`. -/
def sphereInr (n : ℕ) :
    EquivariantMap (Multiplicative (ZMod 2))
      (Multiplicative (ZMod 2)) (AntipodalSphere (n + 1)) where
  toContinuousMap := ⟨AntipodalSphere.sphereInrFun n, AntipodalSphere.continuous_sphereInrFun n⟩
  map_smul' := AntipodalSphere.sphereInrFun_smul

lemma sphereInr_def (n : ℕ) :
    sphereInr n =
      ⟨⟨AntipodalSphere.sphereInrFun n, AntipodalSphere.continuous_sphereInrFun n⟩,
        AntipodalSphere.sphereInrFun_smul⟩ := rfl

/-- Evaluating `sphereInr n` at `g` returns `AntipodalSphere.sphereInrFun n g`. -/
@[simp, grind =]
lemma sphereInr_apply (n : ℕ) (g : Multiplicative (ZMod 2)) :
    sphereInr n g = AntipodalSphere.sphereInrFun n g := rfl

/-- `sphereToZMod2` is the bundled $\mathbb{Z}/2\mathbb{Z}$-equivariant sign map
`AntipodalSphere 1 → Multiplicative (ZMod 2)` on $S^0 \subset \mathbb{R}^1$. -/
noncomputable def sphereToZMod2 :
    EquivariantMap (Multiplicative (ZMod 2)) (AntipodalSphere 1) (Multiplicative (ZMod 2)) where
  toContinuousMap := ⟨AntipodalSphere.sphereToZMod2Fun, AntipodalSphere.continuous_sphereToZMod2Fun⟩
  map_smul' := AntipodalSphere.sphereToZMod2Fun_smul

lemma sphereToZMod2_def :
    sphereToZMod2 =
      ⟨⟨AntipodalSphere.sphereToZMod2Fun, AntipodalSphere.continuous_sphereToZMod2Fun⟩,
        AntipodalSphere.sphereToZMod2Fun_smul⟩ := rfl

/-- Evaluating `sphereToZMod2` at `y : AntipodalSphere 1` returns `realSignToZMod2 (y.1 0)`. -/
@[simp, grind =]
lemma sphereToZMod2_apply (y : AntipodalSphere 1) : sphereToZMod2 y = realSignToZMod2 (y.val 0) :=
  rfl

/-- `sphereToZMod2` is a left inverse to `sphereInr 0`. -/
lemma sphereToZMod2_sphereInr (g : Multiplicative (ZMod 2)) :
    sphereToZMod2 (sphereInr 0 g) = g := by
  simp [sphereToZMod2_apply]

/-- `sphereInr 0` is a left inverse to `sphereToZMod2` on $S^0 = \mathrm{AntipodalSphere}\ 1$. -/
lemma sphereInr_sphereToZMod2 (y : AntipodalSphere 1) : sphereInr 0 (sphereToZMod2 y) = y := by
  rcases AntipodalSphere.eq_northPole_or_southPole y with rfl | rfl
  · rw [AntipodalSphere.northPole_def, ← sphereInr_apply, sphereToZMod2_sphereInr]
  · rw [AntipodalSphere.southPole_def, ← sphereInr_apply, sphereToZMod2_sphereInr]

/-- `zmod2EquivariantHomeomorphSphereOne` is the bundled $\mathbb{Z}/2\mathbb{Z}$-equivariant
homeomorphism between `Multiplicative (ZMod 2)` and $S^0 = \mathrm{AntipodalSphere}\ 1$. -/
noncomputable def zmod2EquivariantHomeomorphSphereOne :
    EquivariantHomeomorph (Multiplicative (ZMod 2))
      (Multiplicative (ZMod 2)) (AntipodalSphere 1) where
  toHomeomorph :=
    { toFun := sphereInr 0
      invFun := sphereToZMod2
      left_inv := sphereToZMod2_sphereInr
      right_inv := sphereInr_sphereToZMod2
      continuous_toFun := (sphereInr 0).continuous
      continuous_invFun := sphereToZMod2.continuous }
  map_smul' := (sphereInr 0).map_smul

/-- Forward evaluation of `zmod2EquivariantHomeomorphSphereOne` agrees with `sphereInr 0`. -/
@[simp, grind =]
lemma zmod2EquivariantHomeomorphSphereOne_apply (g : Multiplicative (ZMod 2)) :
    zmod2EquivariantHomeomorphSphereOne g = sphereInr 0 g := rfl

/-- Inverse evaluation of `zmod2EquivariantHomeomorphSphereOne` agrees with `sphereToZMod2`. -/
@[simp, grind =]
lemma zmod2EquivariantHomeomorphSphereOne_symm_apply (y : AntipodalSphere 1) :
    zmod2EquivariantHomeomorphSphereOne.symm y = sphereToZMod2 y := rfl

namespace AntipodalSphere

/-- `castLe h` is the bundled $\mathbb{Z}/2\mathbb{Z}$-equivariant equatorial inclusion
`AntipodalSphere m → AntipodalSphere n` for `m ≤ n` extending coordinates by `0`. -/
def castLe {m n : ℕ} (h : m ≤ n) :
    EquivariantMap (Multiplicative (ZMod 2)) (AntipodalSphere m) (AntipodalSphere n) where
  toContinuousMap := ⟨castLeInl h, continuous_castLeInl h⟩
  map_smul' := castLeInl_smul h

lemma castLe_def {m n : ℕ} (h : m ≤ n) :
    castLe h = ⟨⟨castLeInl h, continuous_castLeInl h⟩, castLeInl_smul h⟩ := rfl

/-- Evaluating `castLe h` at `x` gives `castLeInl h x`. -/
@[simp, grind =]
lemma castLe_apply {m n : ℕ} (h : m ≤ n) (x : AntipodalSphere m) :
    castLe h x = castLeInl h x := rfl

/-- `sphereInlIterated m d` is the iterated $\mathbb{Z}/2\mathbb{Z}$-equivariant equatorial
inclusion `AntipodalSphere m → AntipodalSphere (m + d)` obtained by composing `sphereInl`. -/
def sphereInlIterated (m : ℕ) :
    ∀ d : ℕ, EquivariantMap (Multiplicative (ZMod 2))
      (AntipodalSphere m) (AntipodalSphere (m + d))
  | 0 => EquivariantMap.id (Multiplicative (ZMod 2)) (AntipodalSphere m)
  | d + 1 => (sphereInl (m + d)).comp (sphereInlIterated m d)

/-- At `d = 0`, `sphereInlIterated m 0` is the identity equivariant map on `AntipodalSphere m`. -/
@[simp, grind =]
lemma sphereInlIterated_zero (m : ℕ) :
    sphereInlIterated m 0 = EquivariantMap.id (Multiplicative (ZMod 2)) (AntipodalSphere m) := rfl

/-- At `d + 1`, `sphereInlIterated m (d + 1)` composes `sphereInl (m + d)` with
`sphereInlIterated m d`. -/
@[simp, grind =]
lemma sphereInlIterated_succ (m d : ℕ) :
    sphereInlIterated m (d + 1) = (sphereInl (m + d)).comp (sphereInlIterated m d) := rfl

/-- The equatorial inclusion `sphereInl n : S^{n-1} → S^n`, when restricted to the trivial subgroup
`⊥ : Subgroup (Multiplicative (ZMod 2))`, is equivariantly homotopic to the constant map at
`northPole n`. -/
lemma sphereInl_restrictSubgroup_bot_homotopic_const (n : ℕ) :
    EquivariantHomotopic
      ((sphereInl n).restrictSubgroup (⊥ : Subgroup (Multiplicative (ZMod 2))))
      (EquivariantMap.constOfFixed (⊥ : Subgroup (Multiplicative (ZMod 2)))
        (AntipodalSphere n) (northPole n) (smul_northPole_bot n)) := by
  refine ⟨{
    toContinuousMap := ⟨fun tx ↦ sphereCapHomotopy tx.1 tx.2, continuous_sphereCapHomotopy⟩
    map_zero_left := sphereCapHomotopy_zero
    map_one_left := sphereCapHomotopy_one
    prop' := fun _ h _ ↦ by
      have h1 : h = 1 := Subtype.ext (Subgroup.mem_bot.mp h.property)
      rw [h1, one_smul, one_smul] }⟩

/-- The iterated equatorial inclusion `sphereInlIterated m (d + 1) : S^{m-1} → S^{m+d}`, when
restricted to the trivial subgroup `⊥ : Subgroup (Multiplicative (ZMod 2))`, is equivariantly
homotopic to the constant map at `northPole (m + d)`. -/
theorem sphereInlIterated_restrictSubgroup_bot_homotopic_const (m d : ℕ) :
    EquivariantHomotopic
      ((sphereInlIterated m (d + 1)).restrictSubgroup
        (⊥ : Subgroup (Multiplicative (ZMod 2))))
      (EquivariantMap.constOfFixed (⊥ : Subgroup (Multiplicative (ZMod 2)))
        (AntipodalSphere m) (northPole (m + d)) (smul_northPole_bot (m + d))) := by
  rw [sphereInlIterated_succ, EquivariantMap.restrictSubgroup_comp]
  have hcomp := (sphereInl_restrictSubgroup_bot_homotopic_const (m + d)).comp_right
    ((sphereInlIterated m d).restrictSubgroup (⊥ : Subgroup (Multiplicative (ZMod 2))))
  rwa [EquivariantMap.constOfFixed_comp] at hcomp

/-- For any $\mathbb{Z}/2\mathbb{Z}$-equivariant homotopy class
`c ∈ [X, AntipodalSphere m]^{\mathbb{Z}/2}` and any `d : ℕ`, the restriction to `⊥` of its
pushforward under `sphereInlIterated m (d + 1)` is a constant homotopy class. -/
theorem isConstantClass_restrictSubgroup_bot_postcomp_sphereInlIterated
    {X : Type*} [TopologicalSpace X] [MulAction (Multiplicative (ZMod 2)) X] (m d : ℕ)
    (c : EquivariantHomotopyClasses (Multiplicative (ZMod 2)) X (AntipodalSphere m)) :
    EquivariantHomotopyClasses.IsConstantClass
      (EquivariantHomotopyClasses.restrictSubgroup (⊥ : Subgroup (Multiplicative (ZMod 2)))
        (EquivariantHomotopyClasses.postcomp (sphereInlIterated m (d + 1)) c)) := by
  induction c using EquivariantHomotopyClasses.ind with
  | h f =>
    refine ⟨northPole (m + d), smul_northPole_bot (m + d), ?_⟩
    rw [EquivariantHomotopyClasses.postcomp_mk, EquivariantHomotopyClasses.restrictSubgroup_mk,
      EquivariantMap.restrictSubgroup_comp, EquivariantHomotopyClasses.mk_eq_mk_iff]
    have hcomp := (sphereInlIterated_restrictSubgroup_bot_homotopic_const m d).comp_right
      (f.restrictSubgroup (⊥ : Subgroup (Multiplicative (ZMod 2))))
    rwa [EquivariantMap.constOfFixed_comp] at hcomp

end AntipodalSphere

export AntipodalSphere (
  sphereInlIterated
  sphereInlIterated_zero
  sphereInlIterated_succ
  sphereInlIterated_restrictSubgroup_bot_homotopic_const
  isConstantClass_restrictSubgroup_bot_postcomp_sphereInlIterated
)

end SphereBundledMaps
