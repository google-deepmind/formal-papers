module

public import PaperLib.NumericalAnalysis.PeetreKFunctional.BivariatePeetre

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bivariate Hestenes Boundary Reflection Extension on $[0, 1]^2$

Two-dimensional odd second-difference-preserving Hestenes boundary reflection extending
$f \in C([0, 1]^2, \mathbb{R})$ to a globally continuous function $F : \mathbb{R}^2 \to \mathbb{R}$
with bounded second-order differences:

- `ContinuousMap.bivariateHestenesExtension`: bivariate Hestenes reflection extension across
  all four boundary edges of $[0, 1]^2$.
- `ContinuousMap.bivariateHestenesExtension_of_mem`: agreement with $f$ on $[0, 1]^2$.
- `ContinuousMap.continuous_bivariateHestenesExtension`,
  `ContinuousMap.abs_bivariateHestenesExtension_le`: continuity and $L^\infty$ bound
  $|F(x, y)| \le 169\,\|f\|_{C(I^2)}$.
- `ContinuousMap.abs_bivariateHestenesExtension_secondDiff_le`: second-difference control
  $|F(x + u, y + v) - 2 F(x, y) + F(x - u, y - v)| \le 5548\,\omega_2(f; h)$ near $I^2$.

## Main declarations

- `ContinuousMap.bivariateHestenesExtension`,
  `ContinuousMap.bivariateHestenesExtension_of_mem`,
  `ContinuousMap.continuous_bivariateHestenesExtension`,
  `ContinuousMap.abs_bivariateHestenesExtension_le`,
  `ContinuousMap.abs_bivariateHestenesExtension_secondDiff_le`.

## References

* Jaspreet Kaur, Meenu Goyal, Khursheed J. Ansari, *Fractional $\alpha$-Bernstein-Kantorovich
  operators of order $\beta$: A new construction and approximation results*, arXiv:2409.17594
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace ContinuousMap

section BivariateHestenes

private lemma abs_sub_le_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa [sub_eq_add_neg] using abs_add_le a (-b)

private noncomputable def clampSquare (f : C(unitInterval × unitInterval, ℝ)) (x y : ℝ) : ℝ :=
  f (Set.projIcc 0 1 zero_le_one x, Set.projIcc 0 1 zero_le_one y)

private lemma continuous_clampSquare (f : C(unitInterval × unitInterval, ℝ)) :
    Continuous (fun p : ℝ × ℝ ↦ clampSquare f p.1 p.2) :=
  f.continuous.comp (continuous_projIcc.prodMap continuous_projIcc)

private lemma clampSquare_of_mem (f : C(unitInterval × unitInterval, ℝ))
    {x y : ℝ} (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) :
    clampSquare f x y = f (⟨x, hx⟩, ⟨y, hy⟩) := by
  simp [clampSquare, Set.projIcc_of_mem zero_le_one hx, Set.projIcc_of_mem zero_le_one hy]

private lemma clampSquare_of_le_zero_left (f : C(unitInterval × unitInterval, ℝ))
    {x y : ℝ} (hx : x ≤ 0) :
    clampSquare f x y = clampSquare f 0 y := by
  simp [clampSquare, Set.projIcc_of_le_left zero_le_one hx]

private lemma clampSquare_of_one_le_left (f : C(unitInterval × unitInterval, ℝ))
    {x y : ℝ} (hx : 1 ≤ x) :
    clampSquare f x y = clampSquare f 1 y := by
  simp [clampSquare, Set.projIcc_of_right_le zero_le_one hx]

private lemma clampSquare_of_le_zero_right (f : C(unitInterval × unitInterval, ℝ))
    {x y : ℝ} (hy : y ≤ 0) :
    clampSquare f x y = clampSquare f x 0 := by
  simp [clampSquare, Set.projIcc_of_le_left zero_le_one hy]

private lemma clampSquare_of_one_le_right (f : C(unitInterval × unitInterval, ℝ))
    {x y : ℝ} (hy : 1 ≤ y) :
    clampSquare f x y = clampSquare f x 1 := by
  simp [clampSquare, Set.projIcc_of_right_le zero_le_one hy]

private lemma abs_clampSquare_le (f : C(unitInterval × unitInterval, ℝ)) (x y : ℝ) :
    |clampSquare f x y| ≤ ‖f‖ := by
  simpa [clampSquare, Real.norm_eq_abs] using f.norm_coe_le_norm _

private noncomputable def hestenes1D (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  φ t +
    3 * (φ (-t) - φ 0) - 2 * (φ (-2 * t) - φ 0) +
    3 * (φ (2 - t) - φ 1) - 2 * (φ (3 - 2 * t) - φ 1)

private lemma abs_hestenes1D_le {φ : ℝ → ℝ} {M : ℝ} (hM : ∀ t, |φ t| ≤ M) (t : ℝ) :
    |hestenes1D φ t| ≤ 13 * M := by
  unfold hestenes1D
  have h1 := hM t
  have h2 := hM (-t)
  have h3 := hM 0
  have h4 := hM (-2 * t)
  have h5 := hM (2 - t)
  have h6 := hM 1
  have h7 := hM (3 - 2 * t)
  have hid : φ t + 3 * (φ (-t) - φ 0) - 2 * (φ (-2 * t) - φ 0) +
      3 * (φ (2 - t) - φ 1) - 2 * (φ (3 - 2 * t) - φ 1) =
      φ t + 3 * φ (-t) - φ 0 - 2 * φ (-2 * t) + 3 * φ (2 - t) - φ 1 -
        2 * φ (3 - 2 * t) := by ring
  rw [hid]
  have t1 := abs_sub_le_add_abs (φ t + 3 * φ (-t) - φ 0 - 2 * φ (-2 * t) +
    3 * φ (2 - t) - φ 1) (2 * φ (3 - 2 * t))
  have t2 := abs_sub_le_add_abs (φ t + 3 * φ (-t) - φ 0 - 2 * φ (-2 * t) +
    3 * φ (2 - t)) (φ 1)
  have t3 := abs_add_le (φ t + 3 * φ (-t) - φ 0 - 2 * φ (-2 * t)) (3 * φ (2 - t))
  have t4 := abs_sub_le_add_abs (φ t + 3 * φ (-t) - φ 0) (2 * φ (-2 * t))
  have t5 := abs_sub_le_add_abs (φ t + 3 * φ (-t)) (φ 0)
  have t6 := abs_add_le (φ t) (3 * φ (-t))
  simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at t1 t3 t4 t6
  linarith

private lemma hestenes1D_of_mem {φ : ℝ → ℝ}
    (h0 : ∀ s ≤ 0, φ s = φ 0) (h1 : ∀ s, 1 ≤ s → φ s = φ 1)
    {t : ℝ} (ht : t ∈ unitInterval) :
    hestenes1D φ t = φ t := by
  unfold hestenes1D
  rw [h0 (-t) (by linarith [ht.1]), h0 (-2 * t) (by linarith [ht.1]),
    h1 (2 - t) (by linarith [ht.2]), h1 (3 - 2 * t) (by linarith [ht.2])]
  ring

private lemma hestenes1D_of_neg {φ : ℝ → ℝ}
    (h0 : ∀ s ≤ 0, φ s = φ 0) (h1 : ∀ s, 1 ≤ s → φ s = φ 1)
    {t : ℝ} (ht0 : t ≤ 0) :
    hestenes1D φ t = 3 * φ (-t) - 2 * φ (-2 * t) := by
  unfold hestenes1D
  rw [h0 t ht0, h1 (2 - t) (by linarith), h1 (3 - 2 * t) (by linarith)]
  ring

private lemma hestenes1D_of_one_le {φ : ℝ → ℝ}
    (h0 : ∀ s ≤ 0, φ s = φ 0) (h1 : ∀ s, 1 ≤ s → φ s = φ 1)
    {t : ℝ} (ht1 : 1 ≤ t) :
    hestenes1D φ t = 3 * φ (2 - t) - 2 * φ (3 - 2 * t) := by
  unfold hestenes1D
  rw [h1 t ht1, h0 (-t) (by linarith), h0 (-2 * t) (by linarith)]
  ring

private lemma hestenes1D_reflect (φ : ℝ → ℝ) (t : ℝ) :
    hestenes1D (fun s ↦ φ (1 - s)) t = hestenes1D φ (1 - t) := by
  unfold hestenes1D
  dsimp only
  rw [show 1 - -t = 2 - (1 - t) by ring,
    show 1 - 0 = (1 : ℝ) by ring,
    show 1 - -2 * t = 3 - 2 * (1 - t) by ring,
    show 1 - (2 - t) = -(1 - t) by ring,
    show 1 - 1 = (0 : ℝ) by ring,
    show 1 - (3 - 2 * t) = -2 * (1 - t) by ring]
  ring

private noncomputable def hestenesX (f : C(unitInterval × unitInterval, ℝ)) (x y : ℝ) : ℝ :=
  hestenes1D (fun t ↦ clampSquare f t y) x

/-- Bivariate Hestenes odd second-difference boundary reflection extending
$f \in C([0, 1]^2, \mathbb{R})$ to $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def bivariateHestenesExtension
    (f : C(unitInterval × unitInterval, ℝ)) (p : ℝ × ℝ) : ℝ :=
  hestenes1D (fun s ↦ hestenesX f p.1 s) p.2

/-- Explicit unfolding of `ContinuousMap.bivariateHestenesExtension`. -/
lemma bivariateHestenesExtension_def
    (f : C(unitInterval × unitInterval, ℝ)) (p : ℝ × ℝ) :
    bivariateHestenesExtension f p =
      let hx := fun y : ℝ ↦
        f (Set.projIcc 0 1 zero_le_one p.1, Set.projIcc 0 1 zero_le_one y) +
          3 * (f (Set.projIcc 0 1 zero_le_one (-p.1), Set.projIcc 0 1 zero_le_one y) -
            f (Set.projIcc 0 1 zero_le_one 0, Set.projIcc 0 1 zero_le_one y)) -
          2 * (f (Set.projIcc 0 1 zero_le_one (-2 * p.1), Set.projIcc 0 1 zero_le_one y) -
            f (Set.projIcc 0 1 zero_le_one 0, Set.projIcc 0 1 zero_le_one y)) +
          3 * (f (Set.projIcc 0 1 zero_le_one (2 - p.1), Set.projIcc 0 1 zero_le_one y) -
            f (Set.projIcc 0 1 zero_le_one 1, Set.projIcc 0 1 zero_le_one y)) -
          2 * (f (Set.projIcc 0 1 zero_le_one (3 - 2 * p.1), Set.projIcc 0 1 zero_le_one y) -
            f (Set.projIcc 0 1 zero_le_one 1, Set.projIcc 0 1 zero_le_one y))
      hx p.2 + 3 * (hx (-p.2) - hx 0) - 2 * (hx (-2 * p.2) - hx 0) +
        3 * (hx (2 - p.2) - hx 1) - 2 * (hx (3 - 2 * p.2) - hx 1) := by
  unfold bivariateHestenesExtension hestenesX hestenes1D clampSquare
  rfl

/-- Global continuity of `ContinuousMap.bivariateHestenesExtension`. -/
lemma continuous_bivariateHestenesExtension (f : C(unitInterval × unitInterval, ℝ)) :
    Continuous (bivariateHestenesExtension f) := by
  unfold bivariateHestenesExtension hestenesX hestenes1D
  have hc := continuous_clampSquare f
  fun_prop

/-- Global uniform bound $|F(p)| \le 169\,\|f\|_{C(I^2)}$ for
`ContinuousMap.bivariateHestenesExtension`. -/
lemma abs_bivariateHestenesExtension_le (f : C(unitInterval × unitInterval, ℝ)) (p : ℝ × ℝ) :
    |bivariateHestenesExtension f p| ≤ 169 * ‖f‖ := by
  unfold bivariateHestenesExtension
  exact (abs_hestenes1D_le (M := 13 * ‖f‖)
    (fun s ↦ abs_hestenes1D_le (fun t ↦ abs_clampSquare_le f t s) p.1) p.2).trans_eq (by ring)

private lemma hestenesX_le_zero_right (f : C(unitInterval × unitInterval, ℝ))
    (x : ℝ) {s : ℝ} (hs : s ≤ 0) :
    hestenesX f x s = hestenesX f x 0 := by
  simp only [hestenesX, hestenes1D, clampSquare_of_le_zero_right f hs]

private lemma hestenesX_one_le_right (f : C(unitInterval × unitInterval, ℝ))
    (x : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    hestenesX f x s = hestenesX f x 1 := by
  simp only [hestenesX, hestenes1D, clampSquare_of_one_le_right f hs]

private lemma hestenesXY_of_mem_right (f : C(unitInterval × unitInterval, ℝ))
    (x : ℝ) {y : ℝ} (hy : y ∈ unitInterval) :
    bivariateHestenesExtension f (x, y) = hestenesX f x y := by
  unfold bivariateHestenesExtension
  exact hestenes1D_of_mem (φ := fun s ↦ hestenesX f x s)
    (fun _ hs ↦ hestenesX_le_zero_right f x hs) (fun _ hs ↦ hestenesX_one_le_right f x hs) hy

private lemma hestenesXY_of_neg_right (f : C(unitInterval × unitInterval, ℝ))
    (x : ℝ) {y : ℝ} (hy0 : y ≤ 0) (hy_lo : -1 / 2 ≤ y) :
    bivariateHestenesExtension f (x, y) =
      3 * bivariateHestenesExtension f (x, -y) -
        2 * bivariateHestenesExtension f (x, -2 * y) := by
  unfold bivariateHestenesExtension
  have h1 := hestenes1D_of_neg (φ := fun s ↦ hestenesX f x s)
    (fun _ hs ↦ hestenesX_le_zero_right f x hs) (fun _ hs ↦ hestenesX_one_le_right f x hs) hy0
  have m1 := hestenesXY_of_mem_right f x (y := -y) ⟨by linarith, by linarith⟩
  have m2 := hestenesXY_of_mem_right f x (y := -2 * y) ⟨by linarith, by linarith⟩
  unfold bivariateHestenesExtension at m1 m2
  dsimp only at m1 m2
  rw [h1, m1, m2]

private lemma hestenesXY_of_one_le_right (f : C(unitInterval × unitInterval, ℝ))
    (x : ℝ) {y : ℝ} (hy1 : 1 ≤ y) (hy_hi : y ≤ 3 / 2) :
    bivariateHestenesExtension f (x, y) =
      3 * bivariateHestenesExtension f (x, 2 - y) -
        2 * bivariateHestenesExtension f (x, 3 - 2 * y) := by
  unfold bivariateHestenesExtension
  have h1 := hestenes1D_of_one_le (φ := fun s ↦ hestenesX f x s)
    (fun _ hs ↦ hestenesX_le_zero_right f x hs) (fun _ hs ↦ hestenesX_one_le_right f x hs) hy1
  have m1 := hestenesXY_of_mem_right f x (y := 2 - y) ⟨by linarith, by linarith⟩
  have m2 := hestenesXY_of_mem_right f x (y := 3 - 2 * y) ⟨by linarith, by linarith⟩
  unfold bivariateHestenesExtension at m1 m2
  dsimp only at m1 m2
  rw [h1, m1, m2]

/-- Exact agreement of `ContinuousMap.bivariateHestenesExtension` with $f$ on `unitSquare`. -/
lemma bivariateHestenesExtension_of_mem (f : C(unitInterval × unitInterval, ℝ))
    {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    bivariateHestenesExtension f p = f (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩) := by
  rcases p with ⟨x, y⟩
  rcases hp with ⟨hx, hy⟩
  rw [hestenesXY_of_mem_right f x hy, hestenesX,
    hestenes1D_of_mem (φ := fun t ↦ clampSquare f t y)
      (fun _ ht ↦ clampSquare_of_le_zero_left f ht)
      (fun _ ht ↦ clampSquare_of_one_le_left f ht) hx,
    clampSquare_of_mem f hx hy]

private lemma hestenesXY_swapCoords (f : C(unitInterval × unitInterval, ℝ)) (x y : ℝ) :
    bivariateHestenesExtension f.swapCoords (x, y) = bivariateHestenesExtension f (y, x) := by
  unfold bivariateHestenesExtension hestenesX hestenes1D
  simp only [clampSquare, swapCoords_apply]
  ring

private lemma hestenesXY_reflectFst (f : C(unitInterval × unitInterval, ℝ)) (x y : ℝ) :
    bivariateHestenesExtension f.reflectFst (x, y) =
      bivariateHestenesExtension f (1 - x, y) := by
  have hx : ∀ t, hestenesX f.reflectFst x t = hestenesX f (1 - x) t := by
    intro t
    rw [hestenesX, hestenesX, ← hestenes1D_reflect]
    congr 1; ext s
    simp only [clampSquare, reflectFst_apply]
    congr 2
    apply Subtype.ext
    change 1 - (Set.projIcc 0 1 zero_le_one s : ℝ) = (Set.projIcc 0 1 zero_le_one (1 - s) : ℝ)
    rcases le_total s 0 with hs0 | hs0
    · rw [Set.projIcc_of_le_left zero_le_one hs0,
        Set.projIcc_of_right_le zero_le_one (by linarith)]
      norm_num
    · rcases le_total 1 s with hs1 | hs1
      · rw [Set.projIcc_of_right_le zero_le_one hs1,
          Set.projIcc_of_le_left zero_le_one (by linarith)]
        norm_num
      · rw [Set.projIcc_of_mem zero_le_one ⟨hs0, hs1⟩,
          Set.projIcc_of_mem zero_le_one ⟨sub_nonneg.mpr hs1, by linarith⟩]
  unfold bivariateHestenesExtension
  dsimp only
  rw [show (fun s ↦ hestenesX f.reflectFst x s) = (fun s ↦ hestenesX f (1 - x) s) from funext hx]

private lemma abs_secondDiff_congr_pts (f : C(unitInterval × unitInterval, ℝ))
    (a₁ b₁ a₂ b₂ a₃ b₃ a₁' b₁' a₂' b₂' a₃' b₃' : ℝ)
    {ha₁ : a₁ ∈ unitInterval} {hb₁ : b₁ ∈ unitInterval}
    {ha₂ : a₂ ∈ unitInterval} {hb₂ : b₂ ∈ unitInterval}
    {ha₃ : a₃ ∈ unitInterval} {hb₃ : b₃ ∈ unitInterval}
    {ha₁' : a₁' ∈ unitInterval} {hb₁' : b₁' ∈ unitInterval}
    {ha₂' : a₂' ∈ unitInterval} {hb₂' : b₂' ∈ unitInterval}
    {ha₃' : a₃' ∈ unitInterval} {hb₃' : b₃' ∈ unitInterval}
    (h1 : a₁ = a₁') (k1 : b₁ = b₁')
    (h2 : a₂ = a₂') (k2 : b₂ = b₂')
    (h3 : a₃ = a₃') (k3 : b₃ = b₃') :
    |f (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩) - 2 * f (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩) +
        f (⟨a₃, ha₃⟩, ⟨b₃, hb₃⟩)| =
      |f (⟨a₁', ha₁'⟩, ⟨b₁', hb₁'⟩) - 2 * f (⟨a₂', ha₂'⟩, ⟨b₂', hb₂'⟩) +
        f (⟨a₃', ha₃'⟩, ⟨b₃', hb₃'⟩)| := by
  have p1 : ((⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩) : unitInterval × unitInterval) =
      (⟨a₁', ha₁'⟩, ⟨b₁', hb₁'⟩) := Prod.ext (Subtype.ext h1) (Subtype.ext k1)
  have p2 : ((⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩) : unitInterval × unitInterval) =
      (⟨a₂', ha₂'⟩, ⟨b₂', hb₂'⟩) := Prod.ext (Subtype.ext h2) (Subtype.ext k2)
  have p3 : ((⟨a₃, ha₃⟩, ⟨b₃, hb₃⟩) : unitInterval × unitInterval) =
      (⟨a₃', ha₃'⟩, ⟨b₃', hb₃'⟩) := Prod.ext (Subtype.ext h3) (Subtype.ext k3)
  rw [p1, p2, p3]

private lemma abs_clampSquare_secondDiff_x (f : C(unitInterval × unitInterval, ℝ))
    {y : ℝ} (hy : y ∈ unitInterval) {x u δ : ℝ}
    (h0 : x ∈ unitInterval) (h1 : x + u ∈ unitInterval) (h2 : x + 2 * u ∈ unitInterval)
    (hu : |u| ≤ δ) :
    |clampSquare f (x + 2 * u) y - 2 * clampSquare f (x + u) y + clampSquare f x y| ≤
      f.bivariateSecondModulus δ := by
  rw [clampSquare_of_mem f h2 hy, clampSquare_of_mem f h1 hy, clampSquare_of_mem f h0 hy]
  have hstep : Real.sqrt (u ^ 2 + (0 : ℝ) ^ 2) ≤ δ := by
    simpa [Real.sqrt_sq_eq_abs] using hu
  have hb := f.abs_bivariateSecondDiff_le (x := x) (y := y) (u := u) (v := 0)
    ⟨h0, hy⟩ ⟨h1, by simpa using hy⟩ ⟨h2, by simpa using hy⟩ hstep
  exact (abs_secondDiff_congr_pts f (x + 2 * u) y (x + u) y x y
    (x + 2 * u) (y + 2 * 0) (x + u) (y + 0) x y
    rfl (by ring) rfl (by ring) rfl rfl).trans_le hb

private lemma abs_hestenesX_secondDiff_le_nonneg (f : C(unitInterval × unitInterval, ℝ))
    {y : ℝ} (hy : y ∈ unitInterval) {x u τ : ℝ}
    (hu0 : 0 ≤ u) (huτ : u ≤ τ) (hτ4 : τ ≤ 1 / 4)
    (hx_lo : -1 / 2 ≤ x - u) (hx_hi : x + u ≤ 1) :
    |hestenesX f (x + u) y - 2 * hestenesX f x y + hestenesX f (x - u) y| ≤
      17 * f.bivariateSecondModulus τ := by
  have h0_fn : ∀ t ≤ 0, clampSquare f t y = clampSquare f 0 y :=
    fun _ ht ↦ clampSquare_of_le_zero_left f ht
  have h1_fn : ∀ t, 1 ≤ t → clampSquare f t y = clampSquare f 1 y :=
    fun _ ht ↦ clampSquare_of_one_le_left f ht
  have hnn : 0 ≤ f.bivariateSecondModulus τ := f.bivariateSecondModulus_nonneg τ
  have heval_mem : ∀ {t : ℝ}, t ∈ unitInterval →
      hestenesX f t y = clampSquare f t y := fun ht ↦ by
    rw [hestenesX, hestenes1D_of_mem h0_fn h1_fn ht]
  have heval_neg : ∀ {t : ℝ}, t ≤ 0 →
      hestenesX f t y = 3 * clampSquare f (-t) y - 2 * clampSquare f (-2 * t) y := fun ht0 ↦ by
    rw [hestenesX, hestenes1D_of_neg h0_fn h1_fn ht0]
  rcases le_or_gt 0 (x - u) with hx_sub | hx_sub
  · have m0 : x - u ∈ unitInterval := ⟨hx_sub, by linarith⟩
    have m1 : x ∈ unitInterval := ⟨by linarith, by linarith⟩
    have m2 : x + u ∈ unitInterval := ⟨by linarith, hx_hi⟩
    rw [heval_mem m2, heval_mem m1, heval_mem m0]
    have hb := abs_clampSquare_secondDiff_x f hy (x := x - u) (u := u) (δ := τ) m0
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by rwa [abs_of_nonneg hu0])
    rw [show x - u + 2 * u = x + u by ring, show x - u + u = x by ring] at hb
    have hu_mod := f.bivariateSecondModulus_mono huτ
    linarith
  · rcases le_or_gt 0 x with hx0 | hx0
    · let a : ℝ := x
      let b : ℝ := u - x
      have ha0 : 0 ≤ a := hx0
      have hb0 : 0 ≤ b := by dsimp [b]; linarith
      have m0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
      have ma : a ∈ unitInterval := ⟨ha0, by linarith⟩
      have m2a : 2 * a ∈ unitInterval := ⟨by linarith, by linarith⟩
      have mb : b ∈ unitInterval := ⟨hb0, by linarith⟩
      have m2b : 2 * b ∈ unitInterval := ⟨by linarith, by linarith⟩
      have mab : a + b ∈ unitInterval := ⟨by linarith, by linarith⟩
      have m2a2b : 2 * a + 2 * b ∈ unitInterval := ⟨by linarith, by linarith⟩
      have m2ab : 2 * a + b ∈ unitInterval := ⟨by linarith, by linarith⟩
      rw [heval_mem ⟨by linarith, hx_hi⟩, heval_mem ma, heval_neg hx_sub.le]
      rw [show x + u = 2 * a + b by dsimp [a, b]; ring,
        show -(x - u) = b by dsimp [b]; ring,
        show -2 * (x - u) = 2 * b by dsimp [b]; ring]
      have d0 := abs_clampSquare_secondDiff_x f hy (x := 0) (u := a) (δ := a) m0
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (abs_of_nonneg ha0).le
      have d1 := abs_clampSquare_secondDiff_x f hy (x := 0) (u := b) (δ := b) m0
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (abs_of_nonneg hb0).le
      have d2 := abs_clampSquare_secondDiff_x f hy (x := 0) (u := u) (δ := τ) m0
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (by rwa [abs_of_nonneg hu0])
      have d3 := abs_clampSquare_secondDiff_x f hy (x := b) (u := a) (δ := a) mb
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (abs_of_nonneg ha0).le
      have d4 := abs_clampSquare_secondDiff_x f hy (x := 2 * a) (u := b) (δ := b) m2a m2ab m2a2b
        (abs_of_nonneg hb0).le
      simp only [zero_add] at d0 d1 d2
      rw [show u = a + b by dsimp [a, b]; ring,
        show 2 * (a + b) = 2 * a + 2 * b by ring] at d2
      rw [show b + a = a + b by ring, show b + 2 * a = 2 * a + b by ring] at d3
      set A0 := clampSquare f (2 * a) y - 2 * clampSquare f a y + clampSquare f 0 y
      set A1 := clampSquare f (2 * b) y - 2 * clampSquare f b y + clampSquare f 0 y
      set A2 := clampSquare f (2 * a + 2 * b) y - 2 * clampSquare f (a + b) y + clampSquare f 0 y
      set A3 := clampSquare f (2 * a + b) y - 2 * clampSquare f (a + b) y + clampSquare f b y
      set A4 := clampSquare f (2 * a + 2 * b) y - 2 * clampSquare f (2 * a + b) y +
        clampSquare f (2 * a) y
      have hid : clampSquare f (2 * a + b) y - 2 * clampSquare f a y +
          (3 * clampSquare f b y - 2 * clampSquare f (2 * b) y) =
          A0 - 2 * A1 + A2 - A3 - A4 := by simp only [A0, A1, A2, A3, A4]; ring
      rw [hid]
      have t1 := abs_sub_le_add_abs (A0 - 2 * A1 + A2 - A3) A4
      have t2 := abs_sub_le_add_abs (A0 - 2 * A1 + A2) A3
      have t3 := abs_add_le (A0 - 2 * A1) A2
      have t4 := abs_sub_le_add_abs A0 (2 * A1)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at t4
      have da := f.bivariateSecondModulus_mono (by dsimp [a]; linarith : a ≤ τ)
      have db := f.bivariateSecondModulus_mono (by dsimp [b]; linarith : b ≤ τ)
      have du := f.bivariateSecondModulus_mono (by dsimp [a, b]; linarith : a + b ≤ τ)
      linarith
    · rcases le_or_gt (x + u) 0 with hxu0 | hxu0
      · have m_p : -(x + u) ∈ unitInterval := ⟨by linarith, by linarith⟩
        have m_0 : -x ∈ unitInterval := ⟨by linarith, by linarith⟩
        have m_m : -(x - u) ∈ unitInterval := ⟨by linarith, by linarith⟩
        have m2_p : -2 * (x + u) ∈ unitInterval := ⟨by linarith, by linarith⟩
        have m2_0 : -2 * x ∈ unitInterval := ⟨by linarith, by linarith⟩
        have m2_m : -2 * (x - u) ∈ unitInterval := ⟨by linarith, by linarith⟩
        rw [heval_neg hxu0, heval_neg hx0.le, heval_neg hx_sub.le]
        have d1 := abs_clampSquare_secondDiff_x f hy (x := -(x + u)) (u := u) (δ := u) m_p
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          (abs_of_nonneg hu0).le
        have d2 := abs_clampSquare_secondDiff_x f hy (x := -2 * (x + u)) (u := 2 * u) (δ := 2 * u)
          m2_p ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          (abs_of_nonneg (by linarith : 0 ≤ 2 * u)).le
        have h2τ : f.bivariateSecondModulus (2 * τ) ≤ 4 * f.bivariateSecondModulus τ :=
          (f.bivariateSecondModulus_nat_mul_le 2 τ).trans_eq (by norm_num)
        rw [show -(x + u) + 2 * u = -(x - u) by ring,
          show -(x + u) + u = -x by ring] at d1
        rw [show -2 * (x + u) + 2 * (2 * u) = -2 * (x - u) by ring,
          show -2 * (x + u) + 2 * u = -2 * x by ring] at d2
        set S1 := clampSquare f (-(x - u)) y - 2 * clampSquare f (-x) y + clampSquare f (-(x + u)) y
        set S2 := clampSquare f (-2 * (x - u)) y -
          2 * clampSquare f (-2 * x) y + clampSquare f (-2 * (x + u)) y
        have hid :
            (3 * clampSquare f (-(x + u)) y - 2 * clampSquare f (-2 * (x + u)) y) -
              2 * (3 * clampSquare f (-x) y - 2 * clampSquare f (-2 * x) y) +
              (3 * clampSquare f (-(x - u)) y - 2 * clampSquare f (-2 * (x - u)) y) =
              3 * S1 - 2 * S2 := by simp only [S1, S2]; ring
        rw [hid]
        have t1 := abs_sub_le_add_abs (3 * S1) (2 * S2)
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at t1
        have du := f.bivariateSecondModulus_mono huτ
        have d2u := f.bivariateSecondModulus_mono (mul_le_mul_of_nonneg_left huτ zero_le_two)
        linarith
      · let a : ℝ := -x
        let c : ℝ := x + u
        have ha0 : 0 ≤ a := by dsimp [a]; linarith
        have hc0 : 0 ≤ c := hxu0.le
        have m0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
        have ma : a ∈ unitInterval := ⟨ha0, by dsimp [a]; linarith⟩
        have m2a : 2 * a ∈ unitInterval := ⟨by linarith, by dsimp [a]; linarith⟩
        have mc : c ∈ unitInterval := ⟨hc0, by linarith⟩
        have mac : a + c ∈ unitInterval := ⟨by linarith, by dsimp [a, c]; linarith⟩
        have m2ac : 2 * a + c ∈ unitInterval := ⟨by linarith, by dsimp [a, c]; linarith⟩
        have m2a2c : 2 * a + 2 * c ∈ unitInterval := ⟨by linarith, by dsimp [a, c]; linarith⟩
        have m4a2c : 4 * a + 2 * c ∈ unitInterval := ⟨by linarith, by dsimp [a, c]; linarith⟩
        rw [heval_mem ⟨hc0, hx_hi⟩, heval_neg hx0.le, heval_neg hx_sub.le]
        have h2τ : f.bivariateSecondModulus (2 * τ) ≤ 4 * f.bivariateSecondModulus τ :=
          (f.bivariateSecondModulus_nat_mul_le 2 τ).trans_eq (by norm_num)
        have dD1 := abs_clampSquare_secondDiff_x f hy (x := 0) (u := a) (δ := a) m0
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          (abs_of_nonneg ha0).le
        have dD4 := abs_clampSquare_secondDiff_x f hy (x := 0) (u := 2 * a + c) (δ := 2 * a + c)
          m0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          (abs_of_nonneg (by linarith : 0 ≤ 2 * a + c)).le
        have dE1 := abs_clampSquare_secondDiff_x f hy (x := c) (u := a) (δ := a) mc
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          (abs_of_nonneg ha0).le
        have dE2 := abs_clampSquare_secondDiff_x f hy (x := 0) (u := a + c) (δ := a + c) m0
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          (abs_of_nonneg (by linarith : 0 ≤ a + c)).le
        have dE3 := abs_clampSquare_secondDiff_x f hy (x := 2 * a) (u := c) (δ := c) m2a
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          (abs_of_nonneg hc0).le
        simp only [zero_add] at dD1 dD4 dE2
        rw [show 2 * (2 * a + c) = 4 * a + 2 * c by ring] at dD4
        rw [show c + a = a + c by ring, show c + 2 * a = 2 * a + c by ring] at dE1
        rw [show 2 * (a + c) = 2 * a + 2 * c by ring] at dE2
        set D1 := clampSquare f (2 * a) y - 2 * clampSquare f a y + clampSquare f 0 y
        set D4 := clampSquare f (4 * a + 2 * c) y -
          2 * clampSquare f (2 * a + c) y + clampSquare f 0 y
        set E1 := clampSquare f (2 * a + c) y - 2 * clampSquare f (a + c) y + clampSquare f c y
        set E2 := clampSquare f (2 * a + 2 * c) y - 2 * clampSquare f (a + c) y + clampSquare f 0 y
        set E3 := clampSquare f (2 * a + 2 * c) y -
          2 * clampSquare f (2 * a + c) y + clampSquare f (2 * a) y
        rw [show -x = a from rfl,
          show -2 * x = 2 * a by dsimp [a]; ring,
          show -(x - u) = 2 * a + c by dsimp [a, c]; ring,
          show -2 * (x - u) = 4 * a + 2 * c by dsimp [a, c]; ring]
        have hid :
            clampSquare f c y - 2 * (3 * clampSquare f a y - 2 * clampSquare f (2 * a) y) +
              (3 * clampSquare f (2 * a + c) y - 2 * clampSquare f (4 * a + 2 * c) y) =
              -2 * D4 + 3 * D1 + E1 - E2 + E3 := by
          simp only [D1, D4, E1, E2, E3]; ring
        rw [hid]
        have t1 := abs_add_le (-2 * D4 + 3 * D1 + E1 - E2) E3
        have t2 := abs_sub_le_add_abs (-2 * D4 + 3 * D1 + E1) E2
        have t3 := abs_add_le (-2 * D4 + 3 * D1) E1
        have t4 := abs_add_le (-2 * D4) (3 * D1)
        rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at t4
        have da := f.bivariateSecondModulus_mono (by dsimp [a]; linarith : a ≤ τ)
        have dc := f.bivariateSecondModulus_mono (by dsimp [c]; linarith : c ≤ τ)
        have dac := f.bivariateSecondModulus_mono (by dsimp [a, c]; linarith : a + c ≤ τ)
        have d2ac := f.bivariateSecondModulus_mono (by dsimp [a, c]; linarith : 2 * a + c ≤ 2 * τ)
        linarith

private lemma abs_hestenesXY_secondDiff_x_mem (f : C(unitInterval × unitInterval, ℝ))
    {y : ℝ} (hy : y ∈ unitInterval) {x u τ : ℝ}
    (hu : |u| ≤ τ) (hτ4 : τ ≤ 1 / 4)
    (hx_lo : -1 / 2 ≤ x - |u|) (hx_hi : x + |u| ≤ 3 / 2) :
    |bivariateHestenesExtension f (x + u, y) - 2 * bivariateHestenesExtension f (x, y) +
        bivariateHestenesExtension f (x - u, y)| ≤
      17 * f.bivariateSecondModulus τ := by
  rw [hestenesXY_of_mem_right f (x + u) hy, hestenesXY_of_mem_right f x hy,
    hestenesXY_of_mem_right f (x - u) hy]
  let σ : ℝ := |u|
  have hσ0 : 0 ≤ σ := abs_nonneg u
  have hsym : hestenesX f (x + u) y - 2 * hestenesX f x y + hestenesX f (x - u) y =
      hestenesX f (x + σ) y - 2 * hestenesX f x y + hestenesX f (x - σ) y := by
    dsimp [σ]
    rcases le_or_gt 0 u with hu0 | hun
    · rw [abs_of_nonneg hu0]
    · rw [abs_of_neg hun]; ring
  rw [hsym]
  rcases le_or_gt (x + σ) 1 with hle1 | hgt1
  · exact abs_hestenesX_secondDiff_le_nonneg f hy hσ0 hu hτ4 hx_lo hle1
  · have href : hestenesX f (x + σ) y = hestenesX f.reflectFst (1 - (x + σ)) y := by
      have h1 : bivariateHestenesExtension f (x + σ, y) =
          bivariateHestenesExtension f.reflectFst (1 - (x + σ), y) := by
        rw [hestenesXY_reflectFst]; ring_nf
      rwa [hestenesXY_of_mem_right f _ hy, hestenesXY_of_mem_right f.reflectFst _ hy] at h1
    have href0 : hestenesX f x y = hestenesX f.reflectFst (1 - x) y := by
      have h1 : bivariateHestenesExtension f (x, y) =
          bivariateHestenesExtension f.reflectFst (1 - x, y) := by
        rw [hestenesXY_reflectFst]; ring_nf
      rwa [hestenesXY_of_mem_right f _ hy, hestenesXY_of_mem_right f.reflectFst _ hy] at h1
    have hrefm : hestenesX f (x - σ) y = hestenesX f.reflectFst (1 - (x - σ)) y := by
      have h1 : bivariateHestenesExtension f (x - σ, y) =
          bivariateHestenesExtension f.reflectFst (1 - (x - σ), y) := by
        rw [hestenesXY_reflectFst]; ring_nf
      rwa [hestenesXY_of_mem_right f _ hy, hestenesXY_of_mem_right f.reflectFst _ hy] at h1
    rw [href, href0, hrefm,
      show 1 - (x + σ) = (1 - x) - σ by ring,
      show 1 - (x - σ) = (1 - x) + σ by ring,
      show hestenesX f.reflectFst ((1 - x) - σ) y - 2 * hestenesX f.reflectFst (1 - x) y +
        hestenesX f.reflectFst ((1 - x) + σ) y =
        hestenesX f.reflectFst ((1 - x) + σ) y - 2 * hestenesX f.reflectFst (1 - x) y +
        hestenesX f.reflectFst ((1 - x) - σ) y by ring]
    have hb := abs_hestenesX_secondDiff_le_nonneg f.reflectFst hy hσ0 hu hτ4
      (x := 1 - x) (by linarith) (by linarith)
    rwa [bivariateSecondModulus_reflectFst] at hb

/-- Pure $x$-direction second-difference bound for
`ContinuousMap.bivariateHestenesExtension`. -/
lemma abs_bivariateHestenesExtension_secondDiff_x (f : C(unitInterval × unitInterval, ℝ))
    {y : ℝ} (hy_lo : -1 / 2 ≤ y) (hy_hi : y ≤ 3 / 2) {x u τ : ℝ}
    (hu : |u| ≤ τ) (hτ4 : τ ≤ 1 / 4)
    (hx_lo : -1 / 2 ≤ x - |u|) (hx_hi : x + |u| ≤ 3 / 2) :
    |bivariateHestenesExtension f (x + u, y) - 2 * bivariateHestenesExtension f (x, y) +
        bivariateHestenesExtension f (x - u, y)| ≤
      85 * f.bivariateSecondModulus τ := by
  have hnn : 0 ≤ f.bivariateSecondModulus τ := f.bivariateSecondModulus_nonneg τ
  rcases le_or_gt 0 y with hy0 | hy0
  · rcases le_or_gt y 1 with hy1 | hy1
    · exact (abs_hestenesXY_secondDiff_x_mem f ⟨hy0, hy1⟩ hu hτ4 hx_lo hx_hi).trans
        (by linarith)
    · have m1 : 2 - y ∈ unitInterval := ⟨by linarith, by linarith⟩
      have m2 : 3 - 2 * y ∈ unitInterval := ⟨by linarith, by linarith⟩
      rw [hestenesXY_of_one_le_right f (x + u) hy1.le hy_hi,
        hestenesXY_of_one_le_right f x hy1.le hy_hi,
        hestenesXY_of_one_le_right f (x - u) hy1.le hy_hi]
      set S1 := bivariateHestenesExtension f (x + u, 2 - y) -
        2 * bivariateHestenesExtension f (x, 2 - y) +
        bivariateHestenesExtension f (x - u, 2 - y)
      set S2 := bivariateHestenesExtension f (x + u, 3 - 2 * y) -
        2 * bivariateHestenesExtension f (x, 3 - 2 * y) +
        bivariateHestenesExtension f (x - u, 3 - 2 * y)
      have hid :
          (3 * bivariateHestenesExtension f (x + u, 2 - y) -
              2 * bivariateHestenesExtension f (x + u, 3 - 2 * y)) -
            2 * (3 * bivariateHestenesExtension f (x, 2 - y) -
              2 * bivariateHestenesExtension f (x, 3 - 2 * y)) +
            (3 * bivariateHestenesExtension f (x - u, 2 - y) -
              2 * bivariateHestenesExtension f (x - u, 3 - 2 * y)) =
            3 * S1 - 2 * S2 := by simp only [S1, S2]; ring
      rw [hid]
      have b1 := abs_hestenesXY_secondDiff_x_mem f m1 hu hτ4 hx_lo hx_hi
      have b2 := abs_hestenesXY_secondDiff_x_mem f m2 hu hτ4 hx_lo hx_hi
      have t1 := abs_sub_le_add_abs (3 * S1) (2 * S2)
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at t1
      linarith
  · have m1 : -y ∈ unitInterval := ⟨by linarith, by linarith⟩
    have m2 : -2 * y ∈ unitInterval := ⟨by linarith, by linarith⟩
    rw [hestenesXY_of_neg_right f (x + u) hy0.le hy_lo,
      hestenesXY_of_neg_right f x hy0.le hy_lo,
      hestenesXY_of_neg_right f (x - u) hy0.le hy_lo]
    set S1 := bivariateHestenesExtension f (x + u, -y) -
      2 * bivariateHestenesExtension f (x, -y) +
      bivariateHestenesExtension f (x - u, -y)
    set S2 := bivariateHestenesExtension f (x + u, -2 * y) -
      2 * bivariateHestenesExtension f (x, -2 * y) +
      bivariateHestenesExtension f (x - u, -2 * y)
    have hid :
        (3 * bivariateHestenesExtension f (x + u, -y) -
            2 * bivariateHestenesExtension f (x + u, -2 * y)) -
          2 * (3 * bivariateHestenesExtension f (x, -y) -
            2 * bivariateHestenesExtension f (x, -2 * y)) +
          (3 * bivariateHestenesExtension f (x - u, -y) -
            2 * bivariateHestenesExtension f (x - u, -2 * y)) =
          3 * S1 - 2 * S2 := by simp only [S1, S2]; ring
    rw [hid]
    have b1 := abs_hestenesXY_secondDiff_x_mem f m1 hu hτ4 hx_lo hx_hi
    have b2 := abs_hestenesXY_secondDiff_x_mem f m2 hu hτ4 hx_lo hx_hi
    have t1 := abs_sub_le_add_abs (3 * S1) (2 * S2)
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at t1
    linarith

/-- Pure $y$-direction second-difference bound for
`ContinuousMap.bivariateHestenesExtension`. -/
lemma abs_bivariateHestenesExtension_secondDiff_y (f : C(unitInterval × unitInterval, ℝ))
    {x : ℝ} (hx_lo : -1 / 2 ≤ x) (hx_hi : x ≤ 3 / 2) {y v τ : ℝ}
    (hv : |v| ≤ τ) (hτ4 : τ ≤ 1 / 4)
    (hy_lo : -1 / 2 ≤ y - |v|) (hy_hi : y + |v| ≤ 3 / 2) :
    |bivariateHestenesExtension f (x, y + v) - 2 * bivariateHestenesExtension f (x, y) +
        bivariateHestenesExtension f (x, y - v)| ≤
      85 * f.bivariateSecondModulus τ := by
  have heq : bivariateHestenesExtension f (x, y + v) -
      2 * bivariateHestenesExtension f (x, y) +
      bivariateHestenesExtension f (x, y - v) =
      bivariateHestenesExtension f.swapCoords (y + v, x) -
        2 * bivariateHestenesExtension f.swapCoords (y, x) +
        bivariateHestenesExtension f.swapCoords (y - v, x) := by
    simp only [hestenesXY_swapCoords]
  rw [heq]
  have hb := abs_bivariateHestenesExtension_secondDiff_x
    f.swapCoords hx_lo hx_hi hv hτ4 hy_lo hy_hi
  rwa [bivariateSecondModulus_swapCoords] at hb

private lemma abs_secondDiff_shift_step {a₀ a₂ a₄ b₀ b₂ b₄ c₀ c₂ c₄ B₁ B₂ : ℝ}
    (hc2 : |c₂ - 2 * b₂ + a₂| ≤ B₁) (hc4 : |c₄ - 2 * b₄ + a₄| ≤ B₁)
    (hp1 : |c₄ - 2 * c₂ + c₀| ≤ B₂) (hp2 : |b₄ - 2 * b₂ + b₀| ≤ B₂)
    (hp3 : |a₄ - 2 * a₂ + a₀| ≤ B₂) :
    |c₀ - 2 * b₀ + a₀| ≤ 3 * B₁ + 4 * B₂ := by
  have hid : c₀ - 2 * b₀ + a₀ =
      2 * (c₂ - 2 * b₂ + a₂) - (c₄ - 2 * b₄ + a₄) +
        (c₄ - 2 * c₂ + c₀) - 2 * (b₄ - 2 * b₂ + b₀) + (a₄ - 2 * a₂ + a₀) := by ring
  rw [hid]
  have t1 := abs_add_le
    (2 * (c₂ - 2 * b₂ + a₂) - (c₄ - 2 * b₄ + a₄) +
      (c₄ - 2 * c₂ + c₀) - 2 * (b₄ - 2 * b₂ + b₀))
    (a₄ - 2 * a₂ + a₀)
  have t2 := abs_sub_le_add_abs
    (2 * (c₂ - 2 * b₂ + a₂) - (c₄ - 2 * b₄ + a₄) + (c₄ - 2 * c₂ + c₀))
    (2 * (b₄ - 2 * b₂ + b₀))
  have t3 := abs_add_le
    (2 * (c₂ - 2 * b₂ + a₂) - (c₄ - 2 * b₄ + a₄)) (c₄ - 2 * c₂ + c₀)
  have t4 := abs_sub_le_add_abs (2 * (c₂ - 2 * b₂ + a₂)) (c₄ - 2 * b₄ + a₄)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at t2 t4
  linarith

private lemma abs_add_comm_secondDiff (a b c : ℝ) :
    |a - 2 * b + c| = |c - 2 * b + a| := by
  rw [show a - 2 * b + c = c - 2 * b + a by ring]

private lemma abs_hestenesXY_secondDiff_shift_x (f : C(unitInterval × unitInterval, ℝ))
    {x y u v h : ℝ} (hh : 0 < h) (hh8 : h ≤ 1 / 8)
    (hx_lo : -h ≤ x) (hx_hi : x ≤ 1 + h)
    (hy_lo : -h ≤ y) (hy_hi : y ≤ 1 + h)
    (hu : |u| ≤ h) (hv : |v| ≤ h)
    (hcore : ∀ x' : ℝ, x' - u ∈ unitInterval → x' ∈ unitInterval → x' + u ∈ unitInterval →
      |bivariateHestenesExtension f (x' + u, y + v) -
          2 * bivariateHestenesExtension f (x', y) +
          bivariateHestenesExtension f (x' - u, y - v)| ≤
        1396 * f.bivariateSecondModulus h) :
    |bivariateHestenesExtension f (x + u, y + v) -
        2 * bivariateHestenesExtension f (x, y) +
        bivariateHestenesExtension f (x - u, y - v)| ≤
      5548 * f.bivariateSecondModulus h := by
  have h2τ : f.bivariateSecondModulus (2 * h) ≤ 4 * f.bivariateSecondModulus h :=
    (f.bivariateSecondModulus_nat_mul_le 2 h).trans_eq (by norm_num)
  have hpure : ∀ s : ℝ, -1 / 2 ≤ s - 2 * h → s + 2 * h ≤ 3 / 2 →
      ∀ t : ℝ, -1 / 2 ≤ t → t ≤ 3 / 2 →
        |bivariateHestenesExtension f (s + 2 * h, t) -
            2 * bivariateHestenesExtension f (s, t) +
            bivariateHestenesExtension f (s - 2 * h, t)| ≤
          340 * f.bivariateSecondModulus h := fun s hs0 hs1 t ht0 ht1 ↦ by
    have hb := abs_bivariateHestenesExtension_secondDiff_x f (y := t)
      ht0 ht1 (x := s) (u := 2 * h) (τ := 2 * h)
      (by rw [abs_of_pos (by positivity)]) (by linarith)
      (by rw [abs_of_pos (by positivity)]; exact hs0)
      (by rw [abs_of_pos (by positivity)]; exact hs1)
    linarith
  rcases lt_trichotomy x h with hx_lt | hx_eq | hx_gt
  · have c2 := hcore (x + 2 * h) ⟨by linarith [abs_le.mp hu], by linarith [abs_le.mp hu]⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith [abs_le.mp hu], by linarith [abs_le.mp hu]⟩
    have c4 := hcore (x + 4 * h) ⟨by linarith [abs_le.mp hu], by linarith [abs_le.mp hu]⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith [abs_le.mp hu], by linarith [abs_le.mp hu]⟩
    have p1 := hpure (x + u + 2 * h) (by linarith [abs_le.mp hu]) (by linarith [abs_le.mp hu])
      (y + v) (by linarith [abs_le.mp hv]) (by linarith [abs_le.mp hv])
    have p2 := hpure (x + 2 * h) (by linarith) (by linarith) y (by linarith) (by linarith)
    have p3 := hpure (x - u + 2 * h) (by linarith [abs_le.mp hu]) (by linarith [abs_le.mp hu])
      (y - v) (by linarith [abs_le.mp hv]) (by linarith [abs_le.mp hv])
    rw [show x + u + 2 * h + 2 * h = (x + 4 * h) + u by ring,
      show x + u + 2 * h - 2 * h = x + u by ring,
      show x + u + 2 * h = (x + 2 * h) + u by ring] at p1
    rw [show x + 2 * h + 2 * h = x + 4 * h by ring,
      show x + 2 * h - 2 * h = x by ring] at p2
    rw [show x - u + 2 * h + 2 * h = (x + 4 * h) - u by ring,
      show x - u + 2 * h - 2 * h = x - u by ring,
      show x - u + 2 * h = (x + 2 * h) - u by ring] at p3
    exact (abs_secondDiff_shift_step c2 c4 p1 p2 p3).trans (by linarith)
  · rw [hx_eq]
    exact (hcore h ⟨by linarith [abs_le.mp hu], by linarith [abs_le.mp hu]⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith [abs_le.mp hu], by linarith [abs_le.mp hu]⟩).trans
      (by linarith [f.bivariateSecondModulus_nonneg h])
  · rcases le_or_gt x (1 - h) with hx_le | hx_gt1
    · exact (hcore x ⟨by linarith [abs_le.mp hu], by linarith [abs_le.mp hu]⟩
        ⟨by linarith, by linarith⟩ ⟨by linarith [abs_le.mp hu], by linarith [abs_le.mp hu]⟩).trans
        (by linarith [f.bivariateSecondModulus_nonneg h])
    · have c2 := hcore (x - 2 * h) ⟨by linarith [abs_le.mp hu], by linarith [abs_le.mp hu]⟩
        ⟨by linarith, by linarith⟩ ⟨by linarith [abs_le.mp hu], by linarith [abs_le.mp hu]⟩
      have c4 := hcore (x - 4 * h) ⟨by linarith [abs_le.mp hu], by linarith [abs_le.mp hu]⟩
        ⟨by linarith, by linarith⟩ ⟨by linarith [abs_le.mp hu], by linarith [abs_le.mp hu]⟩
      have p1 := hpure (x + u - 2 * h) (by linarith [abs_le.mp hu]) (by linarith [abs_le.mp hu])
        (y + v) (by linarith [abs_le.mp hv]) (by linarith [abs_le.mp hv])
      have p2 := hpure (x - 2 * h) (by linarith) (by linarith) y (by linarith) (by linarith)
      have p3 := hpure (x - u - 2 * h) (by linarith [abs_le.mp hu]) (by linarith [abs_le.mp hu])
        (y - v) (by linarith [abs_le.mp hv]) (by linarith [abs_le.mp hv])
      rw [show x + u - 2 * h + 2 * h = x + u by ring,
        show x + u - 2 * h - 2 * h = (x - 4 * h) + u by ring,
        show x + u - 2 * h = (x - 2 * h) + u by ring] at p1
      rw [show x - 2 * h + 2 * h = x by ring,
        show x - 2 * h - 2 * h = x - 4 * h by ring] at p2
      rw [show x - u - 2 * h + 2 * h = x - u by ring,
        show x - u - 2 * h - 2 * h = (x - 4 * h) - u by ring,
        show x - u - 2 * h = (x - 2 * h) - u by ring] at p3
      rw [abs_add_comm_secondDiff] at p1 p2 p3
      exact (abs_secondDiff_shift_step c2 c4 p1 p2 p3).trans (by linarith)

/-- Joint second-difference bound for `ContinuousMap.bivariateHestenesExtension` on the
$h$-neighborhood of $I^2$ ($0 < h \le 1/8$). -/
lemma abs_bivariateHestenesExtension_secondDiff_le (f : C(unitInterval × unitInterval, ℝ))
    {x y u v h : ℝ} (hh : 0 < h) (hh8 : h ≤ 1 / 8)
    (hx_lo : -h ≤ x) (hx_hi : x ≤ 1 + h)
    (hy_lo : -h ≤ y) (hy_hi : y ≤ 1 + h)
    (hu : |u| ≤ h) (hv : |v| ≤ h) :
    |bivariateHestenesExtension f (x + u, y + v) -
        2 * bivariateHestenesExtension f (x, y) +
        bivariateHestenesExtension f (x - u, y - v)| ≤
      5548 * f.bivariateSecondModulus h := by
  refine abs_hestenesXY_secondDiff_shift_x f hh hh8 hx_lo hx_hi hy_lo hy_hi
    hu hv fun x' hxm hx0 hxp ↦ ?_
  have h2τ : f.bivariateSecondModulus (2 * h) ≤ 4 * f.bivariateSecondModulus h :=
    (f.bivariateSecondModulus_nat_mul_le 2 h).trans_eq (by norm_num)
  have hpureY : ∀ s : ℝ, s ∈ unitInterval →
      ∀ t : ℝ, -1 / 2 ≤ t - 2 * h → t + 2 * h ≤ 3 / 2 →
        |bivariateHestenesExtension f (s, t + 2 * h) -
            2 * bivariateHestenesExtension f (s, t) +
            bivariateHestenesExtension f (s, t - 2 * h)| ≤
          340 * f.bivariateSecondModulus h := fun s hs t ht0 ht1 ↦ by
    have hb := abs_bivariateHestenesExtension_secondDiff_y f (x := s)
      (by linarith [hs.1]) (by linarith [hs.2]) (y := t) (v := 2 * h) (τ := 2 * h)
      (by rw [abs_of_pos (by positivity)]) (by linarith)
      (by rw [abs_of_pos (by positivity)]; exact ht0)
      (by rw [abs_of_pos (by positivity)]; exact ht1)
    linarith
  have hycore : ∀ y' : ℝ, y' - v ∈ unitInterval → y' ∈ unitInterval → y' + v ∈ unitInterval →
      |bivariateHestenesExtension f (x' + u, y' + v) -
          2 * bivariateHestenesExtension f (x', y') +
          bivariateHestenesExtension f (x' - u, y' - v)| ≤
        12 * f.bivariateSecondModulus h := by
    intro y' hym hy0 hyp
    rw [bivariateHestenesExtension_of_mem f ⟨hxp, hyp⟩,
      bivariateHestenesExtension_of_mem f ⟨hx0, hy0⟩,
      bivariateHestenesExtension_of_mem f ⟨hxm, hym⟩]
    have hstep : Real.sqrt (u ^ 2 + v ^ 2) ≤ 2 * h := by
      have hu2 : u ^ 2 ≤ h ^ 2 := by
        rw [← sq_abs u]
        exact pow_le_pow_left₀ (abs_nonneg u) hu 2
      have hv2 : v ^ 2 ≤ h ^ 2 := by
        rw [← sq_abs v]
        exact pow_le_pow_left₀ (abs_nonneg v) hv 2
      have hsq : u ^ 2 + v ^ 2 ≤ (2 * h) ^ 2 := by nlinarith [sq_nonneg h]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hb := f.abs_bivariateSecondDiff_le (x := x' - u) (y := y' - v) (u := u) (v := v)
      ⟨hxm, hym⟩ ⟨by convert hx0 using 1; ring, by convert hy0 using 1; ring⟩
      ⟨by convert hxp using 1; ring, by convert hyp using 1; ring⟩ hstep
    have hb' : |f (⟨x' + u, hxp⟩, ⟨y' + v, hyp⟩) - 2 * f (⟨x', hx0⟩, ⟨y', hy0⟩) +
        f (⟨x' - u, hxm⟩, ⟨y' - v, hym⟩)| ≤ f.bivariateSecondModulus (2 * h) :=
      (abs_secondDiff_congr_pts f (x' + u) (y' + v) x' y' (x' - u) (y' - v)
        (x' - u + 2 * u) (y' - v + 2 * v) (x' - u + u) (y' - v + v)
        (x' - u, y' - v).1 (x' - u, y' - v).2
        (by ring) (by ring) (by ring) (by ring) rfl rfl).trans_le hb
    linarith [f.bivariateSecondModulus_nonneg h]
  rcases le_or_gt y h with hy_le | hy_gt
  · have c2 := hycore (y + 2 * h) ⟨by linarith [abs_le.mp hv], by linarith [abs_le.mp hv]⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith [abs_le.mp hv], by linarith [abs_le.mp hv]⟩
    have c4 := hycore (y + 4 * h) ⟨by linarith [abs_le.mp hv], by linarith [abs_le.mp hv]⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith [abs_le.mp hv], by linarith [abs_le.mp hv]⟩
    have p1 := hpureY (x' + u) hxp (y + v + 2 * h)
      (by linarith [abs_le.mp hv]) (by linarith [abs_le.mp hv])
    have p2 := hpureY x' hx0 (y + 2 * h) (by linarith) (by linarith)
    have p3 := hpureY (x' - u) hxm (y - v + 2 * h)
      (by linarith [abs_le.mp hv]) (by linarith [abs_le.mp hv])
    rw [show y + v + 2 * h + 2 * h = (y + 4 * h) + v by ring,
      show y + v + 2 * h - 2 * h = y + v by ring,
      show y + v + 2 * h = (y + 2 * h) + v by ring] at p1
    rw [show y + 2 * h + 2 * h = y + 4 * h by ring,
      show y + 2 * h - 2 * h = y by ring] at p2
    rw [show y - v + 2 * h + 2 * h = (y + 4 * h) - v by ring,
      show y - v + 2 * h - 2 * h = y - v by ring,
      show y - v + 2 * h = (y + 2 * h) - v by ring] at p3
    exact (abs_secondDiff_shift_step c2 c4 p1 p2 p3).trans (by linarith)
  · rcases le_or_gt y (1 - h) with hy_le1 | hy_gt1
    · exact (hycore y ⟨by linarith [abs_le.mp hv], by linarith [abs_le.mp hv]⟩
        ⟨by linarith, by linarith⟩ ⟨by linarith [abs_le.mp hv], by linarith [abs_le.mp hv]⟩).trans
        (by linarith [f.bivariateSecondModulus_nonneg h])
    · have c2 := hycore (y - 2 * h) ⟨by linarith [abs_le.mp hv], by linarith [abs_le.mp hv]⟩
        ⟨by linarith, by linarith⟩ ⟨by linarith [abs_le.mp hv], by linarith [abs_le.mp hv]⟩
      have c4 := hycore (y - 4 * h) ⟨by linarith [abs_le.mp hv], by linarith [abs_le.mp hv]⟩
        ⟨by linarith, by linarith⟩ ⟨by linarith [abs_le.mp hv], by linarith [abs_le.mp hv]⟩
      have p1 := hpureY (x' + u) hxp (y + v - 2 * h)
        (by linarith [abs_le.mp hv]) (by linarith [abs_le.mp hv])
      have p2 := hpureY x' hx0 (y - 2 * h) (by linarith) (by linarith)
      have p3 := hpureY (x' - u) hxm (y - v - 2 * h)
        (by linarith [abs_le.mp hv]) (by linarith [abs_le.mp hv])
      rw [show y + v - 2 * h + 2 * h = y + v by ring,
        show y + v - 2 * h - 2 * h = (y - 4 * h) + v by ring,
        show y + v - 2 * h = (y - 2 * h) + v by ring] at p1
      rw [show y - 2 * h + 2 * h = y by ring,
        show y - 2 * h - 2 * h = y - 4 * h by ring] at p2
      rw [show y - v - 2 * h + 2 * h = y - v by ring,
        show y - v - 2 * h - 2 * h = (y - 4 * h) - v by ring,
        show y - v - 2 * h = (y - 2 * h) - v by ring] at p3
      rw [abs_add_comm_secondDiff] at p1 p2 p3
      exact (abs_secondDiff_shift_step c2 c4 p1 p2 p3).trans (by linarith)

end BivariateHestenes

end ContinuousMap
