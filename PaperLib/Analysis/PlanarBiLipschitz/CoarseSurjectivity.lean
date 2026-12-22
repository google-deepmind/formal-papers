module

public import PaperLib.Analysis.PlanarBiLipschitz.Basic
public import TauCeti.Topology.Circle.Degree

/-!
# Coarse Surjectivity of Planar Bi-Lipschitz Maps on `ℤ²`

This module proves that every symmetrically `L`-bi-Lipschitz map `f : ℤ² → ℝ²` is coarsely
surjective: every point `q ∈ ℝ²` lies within Euclidean distance `√2 * L` of `f(ℤ²)`, and in
particular `f(ℤ²)` cannot be contained in any upper or lower half-plane.

The proof extends a map `g : ℤ² → ℝ²` to a continuous map `latticeBilinear g : ℝ² → ℝ²` by
bilinear interpolation on unit squares, shows that every antipodal loop in `Circle` has odd
(hence nonzero) degree, and deduces surjectivity of continuous, coercive, coarsely injective
maps `F : ℝ² → ℝ²` via `Circle.degree`.

## Main declarations

- `EuclideanSpace.latticeBilinear`, `EuclideanSpace.latticeBilinear_def`,
  `EuclideanSpace.latticeBilinear_int`: bilinear interpolation of `ℤ²`-valued data on unit
  squares.
- `EuclideanSpace.continuous_latticeBilinear`: continuity of `latticeBilinear g`.
- `EuclideanSpace.norm_latticeBilinear_sub_le`: uniform deviation bound
  `‖latticeBilinear g x - g (⌊x 0⌋, ⌊x 1⌋)‖ ≤ √2 * L` under a lattice `L`-Lipschitz bound.
- `Circle.odd_degree_of_antipodal`: antipodal loops in `Circle` have odd degree.
- `EuclideanSpace.surjective_of_continuous_of_coarse_inj`: every continuous, coercive, coarsely
  injective map `ℝ² → ℝ²` is surjective.
- `EuclideanSpace.exists_intLattice_dist_le_of_symmBiLipschitzOnWith`: coarse surjectivity of
  symmetrically `L`-bi-Lipschitz maps on `ℤ²` with radius `√2 * L`.
- `EuclideanSpace.not_image_intLattice_subset_upperHalfPlane`,
  `EuclideanSpace.not_image_intLattice_subset_lowerHalfPlane`: the image of `ℤ²` under a
  symmetrically bi-Lipschitz map cannot lie in a half-plane.
- `EuclideanSpace.exists_intLattice_dist_le_sqrt_two`: specialization of coarse surjectivity
  to `id`.

## References

* Michael Dymond, Vojtěch Kaluža, *Planar bilipschitz extension from separated nets*,
  arXiv:2410.22294 (2026) (source licensed under CC BY 4.0).
-/

open Filter Function Metric Set Topology
open scoped Real unitInterval

/-! ### Odd Degree of Antipodal Loops in `Circle` -/

namespace Circle

/-- Every antipodal loop `γ` in `Circle`, satisfying `γ (t + 1 / 2) = -γ t` for all
`t ∈ [0, 1 / 2]`, has odd (and in particular nonzero) degree. -/
public theorem odd_degree_of_antipodal {x : Circle} (γ : Path x x)
    (hγ : ∀ t : Set.Icc (0 : ℝ) (1 / 2),
      γ ⟨t.val + 1 / 2, ⟨by linarith [t.property.1], by linarith [t.property.2]⟩⟩ =
      -γ ⟨t.val, ⟨t.property.1, by linarith [t.property.2]⟩⟩) :
    ∃ m : ℤ, Circle.degree γ = 2 * m + 1 := by
  obtain ⟨θ, hθ⟩ := Circle.exists_lift γ
  let ι₁ : Set.Icc (0 : ℝ) (1 / 2) → I :=
    fun t ↦ ⟨t.val + 1 / 2, ⟨by linarith [t.property.1], by linarith [t.property.2]⟩⟩
  let ι₀ : Set.Icc (0 : ℝ) (1 / 2) → I :=
    fun t ↦ ⟨t.val, ⟨t.property.1, by linarith [t.property.2]⟩⟩
  have hG₁ : Continuous (fun t : Set.Icc (0 : ℝ) (1 / 2) ↦ θ (ι₁ t)) :=
    θ.continuous.comp (Continuous.subtype_mk (continuous_subtypeVal.add continuous_const) _)
  have hG₂ : Continuous (fun t : Set.Icc (0 : ℝ) (1 / 2) ↦ θ (ι₀ t) + π) :=
    (θ.continuous.comp (Continuous.subtype_mk continuous_subtypeVal _)).add continuous_const
  have hexp_pi : Circle.exp π = -1 :=
    Circle.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])
  have hexp_eq : ∀ t : Set.Icc (0 : ℝ) (1 / 2),
      Circle.exp (θ (ι₁ t)) = Circle.exp (θ (ι₀ t) + π) := fun t ↦ by
    rw [Circle.exp_add, hexp_pi, hθ (ι₁ t), hθ (ι₀ t), mul_neg, mul_one]
    exact hγ t
  have : PreconnectedSpace (Set.Icc (0 : ℝ) (1 / 2)) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨m, hm⟩ := Circle.exists_int_forall_eq_add_of_exp_eq hG₁ hG₂ hexp_eq
  have h0 := hm ⟨0, by norm_num, by norm_num⟩
  have hhalf := hm ⟨1 / 2, by norm_num, by norm_num⟩
  have hι₁_0 : ι₁ ⟨0, by norm_num, by norm_num⟩ = ι₀ ⟨1 / 2, by norm_num, by norm_num⟩ := by
    ext; simp [ι₁, ι₀]
  have hι₀_0 : ι₀ ⟨0, by norm_num, by norm_num⟩ = 0 := by ext; simp [ι₀]
  have hι₁_half : ι₁ ⟨1 / 2, by norm_num, by norm_num⟩ = 1 := by
    ext; change (1 / 2 : ℝ) + 1 / 2 = 1; norm_num
  rw [hι₁_0, hι₀_0] at h0
  rw [hι₁_half] at hhalf
  refine ⟨m, Circle.degree_eq_of_sub_eq γ θ.continuous hθ (n := 2 * m + 1) ?_⟩
  push_cast
  linarith

end Circle

/-! ### Bilinear Interpolation on `ℤ²` -/

namespace EuclideanSpace

section LatticeBilinear

/-- Bilinear interpolation of `g : ℤ × ℤ → ℝ²` on each unit square `[m, m + 1] × [n, n + 1]`. -/
@[expose]
public noncomputable def latticeBilinear (g : ℤ × ℤ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let m : ℤ := ⌊x 0⌋
  let n : ℤ := ⌊x 1⌋
  let u : ℝ := x 0 - m
  let v : ℝ := x 1 - n
  ((1 - u) * (1 - v)) • g (m, n) + (u * (1 - v)) • g (m + 1, n) +
    ((1 - u) * v) • g (m, n + 1) + (u * v) • g (m + 1, n + 1)

/-- Definitional unfolding of `EuclideanSpace.latticeBilinear`. -/
public theorem latticeBilinear_def (g : ℤ × ℤ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    latticeBilinear g x =
      ((1 - (x 0 - ⌊x 0⌋)) * (1 - (x 1 - ⌊x 1⌋))) • g (⌊x 0⌋, ⌊x 1⌋) +
      ((x 0 - ⌊x 0⌋) * (1 - (x 1 - ⌊x 1⌋))) • g (⌊x 0⌋ + 1, ⌊x 1⌋) +
      ((1 - (x 0 - ⌊x 0⌋)) * (x 1 - ⌊x 1⌋)) • g (⌊x 0⌋, ⌊x 1⌋ + 1) +
      ((x 0 - ⌊x 0⌋) * (x 1 - ⌊x 1⌋)) • g (⌊x 0⌋ + 1, ⌊x 1⌋ + 1) :=
  rfl

/-- `latticeBilinear g` agrees with `g` at every integer lattice point. -/
@[simp, grind =]
public theorem latticeBilinear_int (g : ℤ × ℤ → EuclideanSpace ℝ (Fin 2)) (m n : ℤ) :
    latticeBilinear g !₂[(m : ℝ), (n : ℝ)] = g (m, n) := by
  simp [latticeBilinear]

/-- Bilinear polynomial expression on a fixed unit square `[m, m + 1] × [n, n + 1]`. -/
private noncomputable def cellBilinear (g : ℤ × ℤ → EuclideanSpace ℝ (Fin 2)) (m n : ℤ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((1 - (x 0 - m)) * (1 - (x 1 - n))) • g (m, n) +
    ((x 0 - m) * (1 - (x 1 - n))) • g (m + 1, n) +
    ((1 - (x 0 - m)) * (x 1 - n)) • g (m, n + 1) +
    ((x 0 - m) * (x 1 - n)) • g (m + 1, n + 1)

private lemma continuous_cellBilinear (g : ℤ × ℤ → EuclideanSpace ℝ (Fin 2)) (m n : ℤ) :
    Continuous (cellBilinear g m n) := by
  have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
  unfold cellBilinear
  fun_prop

private lemma latticeBilinear_eq_cellBilinear (g : ℤ × ℤ → EuclideanSpace ℝ (Fin 2))
    {m n : ℤ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : (m : ℝ) ≤ x 0 ∧ x 0 ≤ m + 1) (hx1 : (n : ℝ) ≤ x 1 ∧ x 1 ≤ n + 1) :
    latticeBilinear g x = cellBilinear g m n x := by
  rcases lt_or_eq_of_le hx0.2 with h0lt | h0eq <;>
    rcases lt_or_eq_of_le hx1.2 with h1lt | h1eq
  · have hm : ⌊x 0⌋ = m := Int.floor_eq_iff.mpr ⟨hx0.1, h0lt⟩
    have hn : ⌊x 1⌋ = n := Int.floor_eq_iff.mpr ⟨hx1.1, h1lt⟩
    simp [latticeBilinear, cellBilinear, hm, hn]
  · have hm : ⌊x 0⌋ = m := Int.floor_eq_iff.mpr ⟨hx0.1, h0lt⟩
    simp [latticeBilinear, cellBilinear, hm, h1eq]
  · have hn : ⌊x 1⌋ = n := Int.floor_eq_iff.mpr ⟨hx1.1, h1lt⟩
    simp [latticeBilinear, cellBilinear, hn, h0eq]
  · simp [latticeBilinear, cellBilinear, h0eq, h1eq]

/-- Bilinear interpolation `latticeBilinear g` is continuous on `ℝ²`. -/
public theorem continuous_latticeBilinear (g : ℤ × ℤ → EuclideanSpace ℝ (Fin 2)) :
    Continuous (latticeBilinear g) := by
  have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
  let K : ℤ → ℤ → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun m n ↦ {x | (m : ℝ) ≤ x 0 ∧ x 0 ≤ m + 1 ∧ (n : ℝ) ≤ x 1 ∧ x 1 ≤ n + 1}
  have hK_closed : ∀ m n : ℤ, IsClosed (K m n) := fun m n ↦ by
    simpa only [K, ofPred_and] using
      (isClosed_le continuous_const h0).inter ((isClosed_le h0 continuous_const).inter
        ((isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const)))
  have hK_cont : ∀ m n : ℤ, ContinuousOn (latticeBilinear g) (K m n) := fun m n ↦
    (continuous_cellBilinear g m n).continuousOn.congr fun x hx ↦
      latticeBilinear_eq_cellBilinear g ⟨hx.1, hx.2.1⟩ ⟨hx.2.2.1, hx.2.2.2⟩
  rw [continuous_iff_continuousAt]
  intro x₀
  let m₀ : ℤ := ⌊x₀ 0⌋
  let n₀ : ℤ := ⌊x₀ 1⌋
  let W₁ : Set (EuclideanSpace ℝ (Fin 2)) := K (m₀ - 1) (n₀ - 1) ∪ K (m₀ - 1) n₀
  let W₂ : Set (EuclideanSpace ℝ (Fin 2)) := K m₀ (n₀ - 1) ∪ K m₀ n₀
  have hW_cont : ContinuousOn (latticeBilinear g) (W₁ ∪ W₂) :=
    ((hK_cont (m₀ - 1) (n₀ - 1)).union_of_isClosed (hK_cont (m₀ - 1) n₀)
      (hK_closed (m₀ - 1) (n₀ - 1)) (hK_closed (m₀ - 1) n₀)).union_of_isClosed
      ((hK_cont m₀ (n₀ - 1)).union_of_isClosed (hK_cont m₀ n₀)
        (hK_closed m₀ (n₀ - 1)) (hK_closed m₀ n₀))
      ((hK_closed (m₀ - 1) (n₀ - 1)).union (hK_closed (m₀ - 1) n₀))
      ((hK_closed m₀ (n₀ - 1)).union (hK_closed m₀ n₀))
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | ((m₀ - 1 : ℤ) : ℝ) < x 0 ∧ x 0 < (m₀ : ℝ) + 1 ∧
      ((n₀ - 1 : ℤ) : ℝ) < x 1 ∧ x 1 < (n₀ : ℝ) + 1}
  have hU_open : IsOpen U := by
    simpa only [U, ofPred_and] using
      (isOpen_lt continuous_const h0).inter ((isOpen_lt h0 continuous_const).inter
        ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)))
  have hx₀U : x₀ ∈ U := by
    refine ⟨?_, Int.lt_floor_add_one (x₀ 0), ?_, Int.lt_floor_add_one (x₀ 1)⟩
    · push_cast; linarith [Int.floor_le (x₀ 0)]
    · push_cast; linarith [Int.floor_le (x₀ 1)]
  have hUW : U ⊆ W₁ ∪ W₂ := fun x hx ↦ by
    rcases le_total (x 0) (m₀ : ℝ) with hx0 | hx0 <;>
      rcases le_total (x 1) (n₀ : ℝ) with hx1 | hx1
    · exact Or.inl (Or.inl ⟨hx.1.le, by push_cast; linarith, hx.2.2.1.le, by push_cast; linarith⟩)
    · exact Or.inl (Or.inr ⟨hx.1.le, by push_cast; linarith, hx1, hx.2.2.2.le⟩)
    · exact Or.inr (Or.inl ⟨hx0, hx.2.1.le, hx.2.2.1.le, by push_cast; linarith⟩)
    · exact Or.inr (Or.inr ⟨hx0, hx.2.1.le, hx1, hx.2.2.2.le⟩)
  exact hW_cont.continuousAt (Filter.mem_of_superset (hU_open.mem_nhds hx₀U) hUW)

/-- Under an `L`-Lipschitz bound on the integer lattice `ℤ²`, the bilinear interpolant stays within
distance `√2 * L` of the value at the lower-left corner `(⌊x 0⌋, ⌊x 1⌋)`. -/
public theorem norm_latticeBilinear_sub_le {g : ℤ × ℤ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 ≤ L)
    (hg : ∀ z₁ z₂ : ℤ × ℤ, ‖g z₁ - g z₂‖ ≤
      L * ‖(!₂[(z₁.1 : ℝ), (z₁.2 : ℝ)] : EuclideanSpace ℝ (Fin 2)) -
        !₂[(z₂.1 : ℝ), (z₂.2 : ℝ)]‖)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖latticeBilinear g x - g (⌊x 0⌋, ⌊x 1⌋)‖ ≤ Real.sqrt 2 * L := by
  set m : ℤ := ⌊x 0⌋
  set n : ℤ := ⌊x 1⌋
  set u : ℝ := x 0 - m
  set v : ℝ := x 1 - n
  have hu0 : 0 ≤ u := sub_nonneg.mpr (Int.floor_le (x 0))
  have hv0 : 0 ≤ v := sub_nonneg.mpr (Int.floor_le (x 1))
  have h1u : 0 ≤ 1 - u := sub_nonneg.mpr (by linarith [Int.lt_floor_add_one (x 0)])
  have h1v : 0 ≤ 1 - v := sub_nonneg.mpr (by linarith [Int.lt_floor_add_one (x 1)])
  have hdiff : latticeBilinear g x - g (m, n) =
      (u * (1 - v)) • (g (m + 1, n) - g (m, n)) +
      ((1 - u) * v) • (g (m, n + 1) - g (m, n)) +
      (u * v) • (g (m + 1, n + 1) - g (m, n)) := by
    rw [latticeBilinear_def]
    module
  have hd10 : ‖(!₂[((m + 1 : ℤ) : ℝ), (n : ℝ)] : EuclideanSpace ℝ (Fin 2)) -
      !₂[(m : ℝ), (n : ℝ)]‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
  have hd01 : ‖(!₂[(m : ℝ), ((n + 1 : ℤ) : ℝ)] : EuclideanSpace ℝ (Fin 2)) -
      !₂[(m : ℝ), (n : ℝ)]‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
  have hd11 : ‖(!₂[((m + 1 : ℤ) : ℝ), ((n + 1 : ℤ) : ℝ)] : EuclideanSpace ℝ (Fin 2)) -
      !₂[(m : ℝ), (n : ℝ)]‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_add,
      Int.cast_one, add_sub_cancel_left, norm_one, one_pow]
    norm_num
  have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hg10 : ‖g (m + 1, n) - g (m, n)‖ ≤ Real.sqrt 2 * L := by
    have h := hg (m + 1, n) (m, n); rw [hd10, mul_one] at h; exact h.trans (by nlinarith)
  have hg01 : ‖g (m, n + 1) - g (m, n)‖ ≤ Real.sqrt 2 * L := by
    have h := hg (m, n + 1) (m, n); rw [hd01, mul_one] at h; exact h.trans (by nlinarith)
  have hg11 : ‖g (m + 1, n + 1) - g (m, n)‖ ≤ Real.sqrt 2 * L := by
    have h := hg (m + 1, n + 1) (m, n); rw [hd11, mul_comm] at h; exact h
  have hsum_le : u * (1 - v) + (1 - u) * v + u * v ≤ 1 := by nlinarith [mul_nonneg h1u h1v]
  rw [hdiff]
  calc ‖(u * (1 - v)) • (g (m + 1, n) - g (m, n)) +
          ((1 - u) * v) • (g (m, n + 1) - g (m, n)) +
          (u * v) • (g (m + 1, n + 1) - g (m, n))‖
      ≤ ‖(u * (1 - v)) • (g (m + 1, n) - g (m, n))‖ +
          ‖((1 - u) * v) • (g (m, n + 1) - g (m, n))‖ +
          ‖(u * v) • (g (m + 1, n + 1) - g (m, n))‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = (u * (1 - v)) * ‖g (m + 1, n) - g (m, n)‖ +
          ((1 - u) * v) * ‖g (m, n + 1) - g (m, n)‖ +
          (u * v) * ‖g (m + 1, n + 1) - g (m, n)‖ := by
          rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg hu0 h1v),
            Real.norm_of_nonneg (mul_nonneg h1u hv0), Real.norm_of_nonneg (mul_nonneg hu0 hv0)]
    _ ≤ (u * (1 - v)) * (Real.sqrt 2 * L) + ((1 - u) * v) * (Real.sqrt 2 * L) +
          (u * v) * (Real.sqrt 2 * L) := by gcongr
    _ = (u * (1 - v) + (1 - u) * v + u * v) * (Real.sqrt 2 * L) := by ring
    _ ≤ 1 * (Real.sqrt 2 * L) :=
          mul_le_mul_of_nonneg_right hsum_le (mul_nonneg (Real.sqrt_nonneg 2) hL)
    _ = Real.sqrt 2 * L := one_mul _

end LatticeBilinear

/-! ### Surjectivity via Circle Degree -/

section CoarseSurjectivity

private noncomputable def toCircle (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / ‖z‖, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)])⟩

private lemma continuous_toCircle {α : Type*} [TopologicalSpace α] {z : α → ℂ}
    (hzc : Continuous z) (hzn : ∀ a, z a ≠ 0) :
    Continuous (fun a ↦ toCircle (z a) (hzn a)) :=
  Continuous.subtype_mk
    (hzc.div (Complex.continuous_ofReal.comp hzc.norm) fun a ↦
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hzn a)))
    _

private noncomputable def mkCircleLoop (z : I → ℂ) (hzc : Continuous z) (hzn : ∀ t, z t ≠ 0)
    (hzl : z 0 = z 1) : Path (toCircle (z 0) (hzn 0)) (toCircle (z 0) (hzn 0)) where
  toFun t := toCircle (z t) (hzn t)
  continuous_toFun := continuous_toCircle hzc hzn
  source' := rfl
  target' := Circle.coe_injective (by change z 1 / ‖z 1‖ = z 0 / ‖z 0‖; rw [hzl])

private lemma degree_mkCircleLoop_eq_of_homotopy {z₀ z₁ : I → ℂ}
    {hz₀c : Continuous z₀} {hz₀n : ∀ t, z₀ t ≠ 0} {hz₀l : z₀ 0 = z₀ 1}
    {hz₁c : Continuous z₁} {hz₁n : ∀ t, z₁ t ≠ 0} {hz₁l : z₁ 0 = z₁ 1}
    (H : I × I → ℂ) (hHc : Continuous H) (hHn : ∀ p, H p ≠ 0)
    (hH0 : ∀ t, H (0, t) = z₀ t) (hH1 : ∀ t, H (1, t) = z₁ t)
    (hHl : ∀ s, H (s, 0) = H (s, 1)) :
    Circle.degree (mkCircleLoop z₀ hz₀c hz₀n hz₀l) =
      Circle.degree (mkCircleLoop z₁ hz₁c hz₁n hz₁l) := by
  let Φ : C(I × I, Circle) :=
    ⟨fun p ↦ toCircle (H p) (hHn p), continuous_toCircle hHc hHn⟩
  refine Circle.degree_eq_of_homotopy _ _ Φ (fun t ↦ Circle.coe_injective ?_)
    (fun t ↦ Circle.coe_injective ?_) (fun s ↦ Circle.coe_injective ?_)
  · change H (0, t) / ‖H (0, t)‖ = z₀ t / ‖z₀ t‖; rw [hH0 t]
  · change H (1, t) / ‖H (1, t)‖ = z₁ t / ‖z₁ t‖; rw [hH1 t]
  · change H (s, 0) / ‖H (s, 0)‖ = H (s, 1) / ‖H (s, 1)‖; rw [hHl s]

/-- **Planar surjectivity from continuity, coercivity, and coarse injectivity**: if `F : ℝ² → ℝ²`
is continuous, coercive (`‖F x - F 0‖ → ∞` as `‖x‖ → ∞`), and coarsely injective (`C ≤ ‖x - y‖ →
F x ≠ F y` for some `C > 0`), then `F` is surjective. -/
public theorem surjective_of_continuous_of_coarse_inj
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF_cont : Continuous F)
    {C : ℝ} (hC : 0 < C)
    (hcinj : ∀ x y, C ≤ ‖x - y‖ → F x ≠ F y)
    (hcoerc : ∀ M : ℝ, ∃ R > 0, ∀ x, R ≤ ‖x‖ → M < ‖F x - F 0‖) :
    Function.Surjective F := by
  intro q
  by_contra hq_ex
  push Not at hq_ex
  let eℂ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  obtain ⟨R, -, hR⟩ := hcoerc ‖q - F 0‖
  let N : ℝ := max C R
  have hCN : C ≤ N := le_max_left C R
  have hRN : R ≤ N := le_max_right C R
  have hNpos : 0 < N := hC.trans_le hCN
  let x : I → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ N • eℂ.symm (Circle.exp (2 * π * (t : ℝ)) : ℂ)
  have hx_cont : Continuous x := by fun_prop
  have hx_norm : ∀ t : I, ‖x t‖ = N := fun t ↦ by
    change ‖N • eℂ.symm (Circle.exp (2 * π * (t : ℝ)) : ℂ)‖ = N
    rw [norm_smul, Real.norm_of_nonneg hNpos.le, eℂ.symm.norm_map, Circle.norm_coe, mul_one]
  have hx_closed : x 0 = x 1 := by simp [x]
  have hx_anti : ∀ t : Set.Icc (0 : ℝ) (1 / 2),
      x ⟨t.val + 1 / 2, ⟨by linarith [t.property.1], by linarith [t.property.2]⟩⟩ =
      -x ⟨t.val, ⟨t.property.1, by linarith [t.property.2]⟩⟩ := fun t ↦ by
    have hmul : 2 * π * (t.val + 1 / 2) = 2 * π * t.val + π := by ring
    have hexp_pi : Circle.exp π = -1 :=
      Circle.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])
    simp only [x, hmul, Circle.exp_add, hexp_pi, mul_neg, mul_one, Circle.coe_neg, map_neg,
      smul_neg]
  let w₁ : I → ℂ := fun t ↦ eℂ (F (x t) - F (-x t))
  let w₂ : I → ℂ := fun t ↦ eℂ (F (x t) - F 0)
  let w₃ : I → ℂ := fun t ↦ eℂ (F (x t) - q)
  let w₄ : I → ℂ := fun _ ↦ eℂ (F 0 - q)
  have hw₁c : Continuous w₁ :=
    eℂ.continuous.comp ((hF_cont.comp hx_cont).sub (hF_cont.comp hx_cont.neg))
  have hw₂c : Continuous w₂ :=
    eℂ.continuous.comp ((hF_cont.comp hx_cont).sub continuous_const)
  have hw₃c : Continuous w₃ :=
    eℂ.continuous.comp ((hF_cont.comp hx_cont).sub continuous_const)
  have hw₄c : Continuous w₄ := continuous_const
  have hw₁n : ∀ t, w₁ t ≠ 0 := fun t ↦ by
    have hd : C ≤ ‖x t - (-x t)‖ := by
      rw [sub_neg_eq_add, ← two_smul ℝ (x t), norm_smul, Real.norm_of_nonneg (by positivity),
        hx_norm t]
      linarith
    exact (map_ne_zero_iff eℂ eℂ.injective).mpr (sub_ne_zero.mpr (hcinj _ _ hd))
  have hw₂n : ∀ t, w₂ t ≠ 0 := fun t ↦ by
    have hd : C ≤ ‖x t - 0‖ := by rw [sub_zero, hx_norm t]; exact hCN
    exact (map_ne_zero_iff eℂ eℂ.injective).mpr (sub_ne_zero.mpr (hcinj _ _ hd))
  have hw₃n : ∀ t, w₃ t ≠ 0 := fun t ↦
    (map_ne_zero_iff eℂ eℂ.injective).mpr (sub_ne_zero.mpr (hq_ex (x t)))
  have hw₄n : ∀ t, w₄ t ≠ 0 := fun _ ↦
    (map_ne_zero_iff eℂ eℂ.injective).mpr (sub_ne_zero.mpr (hq_ex 0))
  have hw₁l : w₁ 0 = w₁ 1 := by simp [w₁, hx_closed]
  have hw₂l : w₂ 0 = w₂ 1 := by simp [w₂, hx_closed]
  have hw₃l : w₃ 0 = w₃ 1 := by simp [w₃, hx_closed]
  let γ₁ := mkCircleLoop w₁ hw₁c hw₁n hw₁l
  let γ₂ := mkCircleLoop w₂ hw₂c hw₂n hw₂l
  let γ₃ := mkCircleLoop w₃ hw₃c hw₃n hw₃l
  let γ₄ := mkCircleLoop w₄ hw₄c hw₄n rfl
  -- Step 1: `γ₁` is antipodal, hence has odd (nonzero) degree.
  have hdeg₁_ne : Circle.degree γ₁ ≠ 0 := by
    obtain ⟨m, hm⟩ := Circle.odd_degree_of_antipodal γ₁ fun t ↦ by
      have hw1_anti : w₁ ⟨t.val + 1 / 2, ⟨by linarith [t.property.1], by linarith [t.property.2]⟩⟩ =
          -w₁ ⟨t.val, ⟨t.property.1, by linarith [t.property.2]⟩⟩ := by
        simp only [w₁, hx_anti t, neg_neg, ← map_neg, neg_sub]
      refine Circle.coe_injective ?_
      change w₁ ⟨t.val + 1 / 2, _⟩ / ‖w₁ ⟨t.val + 1 / 2, _⟩‖ =
        -(w₁ ⟨t.val, _⟩ / ‖w₁ ⟨t.val, _⟩‖)
      rw [hw1_anti, norm_neg, neg_div]
    omega
  -- Step 2: Homotopy from `γ₂` (`s = 0`) to `γ₁` (`s = 1`).
  have hdeg₂₁ : Circle.degree γ₂ = Circle.degree γ₁ := by
    let H₁ : I × I → ℂ := fun p ↦ eℂ (F (x p.2) - F (-(p.1 : ℝ) • x p.2))
    have hH₁c : Continuous H₁ :=
      eℂ.continuous.comp ((hF_cont.comp (hx_cont.comp continuous_snd)).sub
        (hF_cont.comp ((continuous_subtypeVal.comp continuous_fst).neg.smul
          (hx_cont.comp continuous_snd))))
    have hH₁n : ∀ p, H₁ p ≠ 0 := fun p ↦ by
      have hsub : x p.2 - (-(p.1 : ℝ) • x p.2) = (1 + (p.1 : ℝ)) • x p.2 := by
        rw [neg_smul, sub_neg_eq_add, add_smul, one_smul]
      have hd : C ≤ ‖x p.2 - (-(p.1 : ℝ) • x p.2)‖ := by
        rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith [p.1.property.1]), hx_norm p.2]
        nlinarith [p.1.property.1]
      exact (map_ne_zero_iff eℂ eℂ.injective).mpr (sub_ne_zero.mpr (hcinj _ _ hd))
    exact degree_mkCircleLoop_eq_of_homotopy H₁ hH₁c hH₁n
      (fun t ↦ by simp [H₁, w₂]) (fun t ↦ by simp [H₁, w₁]) (fun s ↦ by simp [H₁, hx_closed])
  -- Step 3: Dog-on-a-leash between `γ₃` and `γ₂` using coercivity on the circle of radius `N`.
  have hdeg₃₂ : Circle.degree γ₃ = Circle.degree γ₂ := by
    refine Circle.degree_eq_of_norm_sub_lt γ₃ γ₂ (fun _ ↦ rfl) (fun _ ↦ rfl) fun t ↦ ?_
    have hdiff : w₃ t - w₂ t = eℂ (F 0 - q) := by
      simp only [w₃, w₂, ← map_sub]; congr 1; abel
    rw [hdiff, eℂ.norm_map, eℂ.norm_map, norm_sub_rev]
    exact hR (x t) (hRN.trans_eq (hx_norm t).symm)
  -- Step 4: Homotopy from the constant loop `γ₄` (`s = 0`) to `γ₃` (`s = 1`).
  have hdeg₄₃ : Circle.degree γ₄ = Circle.degree γ₃ := by
    let H₃ : I × I → ℂ := fun p ↦ eℂ (F ((p.1 : ℝ) • x p.2) - q)
    have hH₃c : Continuous H₃ :=
      eℂ.continuous.comp ((hF_cont.comp ((continuous_subtypeVal.comp continuous_fst).smul
        (hx_cont.comp continuous_snd))).sub continuous_const)
    have hH₃n : ∀ p, H₃ p ≠ 0 := fun p ↦
      (map_ne_zero_iff eℂ eℂ.injective).mpr (sub_ne_zero.mpr (hq_ex _))
    exact degree_mkCircleLoop_eq_of_homotopy H₃ hH₃c hH₃n
      (fun t ↦ by simp [H₃, w₄]) (fun t ↦ by simp [H₃, w₃]) (fun s ↦ by simp [H₃, hx_closed])
  -- Step 5: `γ₄` is constant, so its degree is `0`, contradicting `Circle.degree γ₁ ≠ 0`.
  have hdeg₄ : Circle.degree γ₄ = 0 := by
    rw [Circle.degree_congr γ₄ (Path.refl (toCircle (w₄ 0) (hw₄n 0))) (fun _ ↦ rfl),
      Circle.degree_refl]
  exact hdeg₁_ne (by linarith)

end CoarseSurjectivity

/-! ### Coarse Surjectivity of Bi-Lipschitz Maps on `ℤ²` -/

section IntLatticeCorollaries

private lemma norm_sub_floor_le_sqrt_two (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x - !₂[(⌊x 0⌋ : ℝ), (⌊x 1⌋ : ℝ)]‖ ≤ Real.sqrt 2 := by
  have hu0 : 0 ≤ x 0 - ⌊x 0⌋ := sub_nonneg.mpr (Int.floor_le (x 0))
  have hu1 : x 0 - ⌊x 0⌋ ≤ 1 := by linarith [Int.lt_floor_add_one (x 0)]
  have hv0 : 0 ≤ x 1 - ⌊x 1⌋ := sub_nonneg.mpr (Int.floor_le (x 1))
  have hv1 : x 1 - ⌊x 1⌋ ≤ 1 := by linarith [Int.lt_floor_add_one (x 1)]
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_sqrt ?_
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  nlinarith

/-- **Coarse surjectivity of planar bi-Lipschitz maps on `ℤ²`**: if `f : ℝ² → ℝ²` is symmetrically
`L`-bi-Lipschitz on the integer lattice `ℤ²`, then every point `q ∈ ℝ²` lies within Euclidean
distance `√2 * L` of the image of some lattice point `z ∈ ℤ²`. -/
public theorem exists_intLattice_dist_le_of_symmBiLipschitzOnWith {L : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : Metric.SymmBiLipschitzOnWith L f
      (Set.range (fun z : ℤ × ℤ ↦ (!₂[(z.1 : ℝ), (z.2 : ℝ)] : EuclideanSpace ℝ (Fin 2)))))
    (q : EuclideanSpace ℝ (Fin 2)) :
    ∃ z : ℤ × ℤ, ‖f !₂[(z.1 : ℝ), (z.2 : ℝ)] - q‖ ≤ Real.sqrt 2 * L := by
  have hLpos : 0 < L := hf.pos
  let g : ℤ × ℤ → EuclideanSpace ℝ (Fin 2) := fun z ↦ f !₂[(z.1 : ℝ), (z.2 : ℝ)]
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := latticeBilinear g
  have hglip : ∀ z₁ z₂ : ℤ × ℤ, ‖g z₁ - g z₂‖ ≤
      L * ‖(!₂[(z₁.1 : ℝ), (z₁.2 : ℝ)] : EuclideanSpace ℝ (Fin 2)) -
        !₂[(z₂.1 : ℝ), (z₂.2 : ℝ)]‖ := fun z₁ z₂ ↦ by
    simpa only [g, dist_eq_norm] using hf.dist_le_mul (mem_range_self z₁) (mem_range_self z₂)
  have happrox : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖F x - g (⌊x 0⌋, ⌊x 1⌋)‖ ≤ Real.sqrt 2 * L :=
    norm_latticeBilinear_sub_le hLpos.le hglip
  have hlower : ∀ x y : EuclideanSpace ℝ (Fin 2),
      L⁻¹ * (‖x - y‖ - 2 * Real.sqrt 2) - 2 * Real.sqrt 2 * L ≤ ‖F x - F y‖ := by
    intro x y
    let zx : ℤ × ℤ := (⌊x 0⌋, ⌊x 1⌋)
    let zy : ℤ × ℤ := (⌊y 0⌋, ⌊y 1⌋)
    let px : EuclideanSpace ℝ (Fin 2) := !₂[(zx.1 : ℝ), (zx.2 : ℝ)]
    let py : EuclideanSpace ℝ (Fin 2) := !₂[(zy.1 : ℝ), (zy.2 : ℝ)]
    have hxy_le : ‖x - y‖ ≤ ‖x - px‖ + ‖px - py‖ + ‖py - y‖ := by
      have h1 : x - y = (x - px) + (px - py) + (py - y) := by abel
      rw [h1]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hpx : ‖x - px‖ ≤ Real.sqrt 2 := norm_sub_floor_le_sqrt_two x
    have hpy : ‖py - y‖ ≤ Real.sqrt 2 := by rw [norm_sub_rev]; exact norm_sub_floor_le_sqrt_two y
    have hfg : L⁻¹ * ‖px - py‖ ≤ ‖g zx - g zy‖ := by
      simpa only [g, px, py, dist_eq_norm] using
        hf.inv_mul_dist_le (mem_range_self zx) (mem_range_self zy)
    have htri : ‖g zx - g zy‖ ≤ ‖F x - g zx‖ + ‖F x - F y‖ + ‖F y - g zy‖ := by
      have h1 : g zx - g zy = (g zx - F x) + (F x - F y) + (F y - g zy) := by abel
      rw [h1, norm_sub_rev (F x) (g zx)]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hinv_le : L⁻¹ * (‖x - y‖ - 2 * Real.sqrt 2) ≤ L⁻¹ * ‖px - py‖ :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hLpos.le)
    linarith [happrox x, happrox y]
  have hCpos : 0 < 2 * Real.sqrt 2 * (L ^ 2 + 1) + 1 := by positivity
  have hcinj : ∀ x y, 2 * Real.sqrt 2 * (L ^ 2 + 1) + 1 ≤ ‖x - y‖ → F x ≠ F y := by
    intro x y hxy hEq
    have hlb := hlower x y
    rw [hEq, sub_self, norm_zero] at hlb
    have h1 : L⁻¹ * (2 * Real.sqrt 2 * L ^ 2 + 1) ≤ L⁻¹ * (‖x - y‖ - 2 * Real.sqrt 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hLpos.le)
    have h2 : L⁻¹ * (2 * Real.sqrt 2 * L ^ 2 + 1) - 2 * Real.sqrt 2 * L = L⁻¹ := by
      field_simp [hLpos.ne']; ring
    linarith [inv_pos.mpr hLpos]
  have hcoerc : ∀ M : ℝ, ∃ R > 0, ∀ x, R ≤ ‖x‖ → M < ‖F x - F 0‖ := by
    intro M
    let R : ℝ := max 1 (L * (max M 0 + 2 * Real.sqrt 2 * L + 1) + 2 * Real.sqrt 2)
    refine ⟨R, lt_of_lt_of_le one_pos (le_max_left _ _), fun x hx ↦ ?_⟩
    have hlb := hlower x 0
    rw [sub_zero] at hlb
    have hx' : L * (max M 0 + 2 * Real.sqrt 2 * L + 1) ≤ ‖x‖ - 2 * Real.sqrt 2 := by
      linarith [le_max_right (1 : ℝ) (L * (max M 0 + 2 * Real.sqrt 2 * L + 1) + 2 * Real.sqrt 2)]
    have h1 : max M 0 + 2 * Real.sqrt 2 * L + 1 ≤ L⁻¹ * (‖x‖ - 2 * Real.sqrt 2) := by
      have h2 := mul_le_mul_of_nonneg_left hx' (inv_nonneg.mpr hLpos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hLpos.ne', one_mul] at h2
    linarith [le_max_left M 0]
  obtain ⟨x, hx⟩ := surjective_of_continuous_of_coarse_inj
    (continuous_latticeBilinear g) hCpos hcinj hcoerc q
  refine ⟨(⌊x 0⌋, ⌊x 1⌋), ?_⟩
  rw [← hx, norm_sub_rev]
  exact happrox x

/-- The image of `ℤ²` under a symmetrically `L`-bi-Lipschitz map cannot be contained in any upper
half-plane `{y | a ≤ y 1}`. -/
public theorem not_image_intLattice_subset_upperHalfPlane {L : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : Metric.SymmBiLipschitzOnWith L f
      (Set.range (fun z : ℤ × ℤ ↦ (!₂[(z.1 : ℝ), (z.2 : ℝ)] : EuclideanSpace ℝ (Fin 2)))))
    (a : ℝ) :
    ¬ (∀ m n : ℤ, a ≤ f !₂[(m : ℝ), (n : ℝ)] 1) := by
  intro hall
  let q : EuclideanSpace ℝ (Fin 2) := !₂[0, a - Real.sqrt 2 * L - 1]
  obtain ⟨z, hz⟩ := exists_intLattice_dist_le_of_symmBiLipschitzOnWith hf q
  have hcoord : |f !₂[(z.1 : ℝ), (z.2 : ℝ)] 1 - q 1| ≤
      ‖f !₂[(z.1 : ℝ), (z.2 : ℝ)] - q‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
      PiLp.norm_apply_le (f !₂[(z.1 : ℝ), (z.2 : ℝ)] - q) 1
  have hq1 : q 1 = a - Real.sqrt 2 * L - 1 := rfl
  linarith [le_abs_self (f !₂[(z.1 : ℝ), (z.2 : ℝ)] 1 - q 1), hall z.1 z.2]

/-- The image of `ℤ²` under a symmetrically `L`-bi-Lipschitz map cannot be contained in any lower
half-plane `{y | y 1 ≤ a}`. -/
public theorem not_image_intLattice_subset_lowerHalfPlane {L : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : Metric.SymmBiLipschitzOnWith L f
      (Set.range (fun z : ℤ × ℤ ↦ (!₂[(z.1 : ℝ), (z.2 : ℝ)] : EuclideanSpace ℝ (Fin 2)))))
    (a : ℝ) :
    ¬ (∀ m n : ℤ, f !₂[(m : ℝ), (n : ℝ)] 1 ≤ a) := by
  intro hall
  let q : EuclideanSpace ℝ (Fin 2) := !₂[0, a + Real.sqrt 2 * L + 1]
  obtain ⟨z, hz⟩ := exists_intLattice_dist_le_of_symmBiLipschitzOnWith hf q
  have hcoord : |f !₂[(z.1 : ℝ), (z.2 : ℝ)] 1 - q 1| ≤
      ‖f !₂[(z.1 : ℝ), (z.2 : ℝ)] - q‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
      PiLp.norm_apply_le (f !₂[(z.1 : ℝ), (z.2 : ℝ)] - q) 1
  have hq1 : q 1 = a + Real.sqrt 2 * L + 1 := rfl
  linarith [neg_le_abs (f !₂[(z.1 : ℝ), (z.2 : ℝ)] 1 - q 1), hall z.1 z.2]

/-- Applying `exists_intLattice_dist_le_of_symmBiLipschitzOnWith` to `id` shows that every point
of `ℝ²` lies within Euclidean distance `√2` of an integer lattice point. -/
public theorem exists_intLattice_dist_le_sqrt_two (q : EuclideanSpace ℝ (Fin 2)) :
    ∃ z : ℤ × ℤ, ‖(!₂[(z.1 : ℝ), (z.2 : ℝ)] : EuclideanSpace ℝ (Fin 2)) - q‖ ≤ Real.sqrt 2 := by
  simpa only [id_eq, mul_one] using
    exists_intLattice_dist_le_of_symmBiLipschitzOnWith
      (isometry_id.symmBiLipschitzOnWith
        (Set.range (fun z : ℤ × ℤ ↦ (!₂[(z.1 : ℝ), (z.2 : ℝ)] : EuclideanSpace ℝ (Fin 2))))) q

end IntLatticeCorollaries

end EuclideanSpace
