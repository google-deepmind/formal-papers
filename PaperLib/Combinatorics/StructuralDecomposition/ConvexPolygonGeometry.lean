module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarContraction
public import PaperLib.Topology.JordanCurve.PlanarGraph.Models
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import PaperLib.Topology.Path.Arc

/-!
# Strictly Convex Polygons, 2D Cross Products, and Vertex-Splitting Geometry

Provides elementary planar geometry in `ℂ` supporting Thomassen's convex straight-line drawing
theorem:

- 2D cross product `cross2D` and its algebraic, trigonometric, and conical properties;
- cyclic directed edges `hasDirEdge` and strictly convex polygons `IsStrictConvexPoly` together
  with their open/closed interiors `polyOpen`, `polyClosed`, boundary segment characterization,
  and vertex perturbation / splitting lemmas;
- open angular-cone direction-selection lemmas avoiding finitely many ray lines.
-/

@[expose] public section

namespace SimpleGraph

open Complex Function Set Topology

/-! ### 1. 2D Cross Product and Conical Geometry in `ℂ` -/

section Cross2D

/-- The 2D determinant / cross product `a.re * b.im - a.im * b.re` in `ℂ`. -/
def cross2D (a b : ℂ) : ℝ :=
  a.re * b.im - a.im * b.re

lemma cross2D_def (a b : ℂ) : cross2D a b = a.re * b.im - a.im * b.re := by rfl

@[simp]
lemma cross2D_self (a : ℂ) : cross2D a a = 0 := by
  simp [cross2D, mul_comm]

@[simp]
lemma cross2D_zero_left (b : ℂ) : cross2D 0 b = 0 := by
  simp [cross2D]

@[simp]
lemma cross2D_zero_right (a : ℂ) : cross2D a 0 = 0 := by
  simp [cross2D]

lemma cross2D_skew (a b : ℂ) : cross2D a b = -cross2D b a := by
  unfold cross2D; ring

@[simp]
lemma cross2D_neg_left (a b : ℂ) : cross2D (-a) b = -cross2D a b := by
  unfold cross2D; simp; ring

@[simp]
lemma cross2D_neg_right (a b : ℂ) : cross2D a (-b) = -cross2D a b := by
  unfold cross2D; simp; ring

@[simp]
lemma cross2D_add_left (a b c : ℂ) : cross2D (a + b) c = cross2D a c + cross2D b c := by
  unfold cross2D; simp; ring

@[simp]
lemma cross2D_add_right (a b c : ℂ) : cross2D a (b + c) = cross2D a b + cross2D a c := by
  unfold cross2D; simp; ring

@[simp]
lemma cross2D_sub_left (a b c : ℂ) : cross2D (a - b) c = cross2D a c - cross2D b c := by
  unfold cross2D; simp; ring

@[simp]
lemma cross2D_sub_right (a b c : ℂ) : cross2D a (b - c) = cross2D a b - cross2D a c := by
  unfold cross2D; simp; ring

lemma cross2D_smul_left (r : ℝ) (a b : ℂ) : cross2D (r • a) b = r * cross2D a b := by
  unfold cross2D; simp [Complex.real_smul]; ring

lemma cross2D_smul_right (r : ℝ) (a b : ℂ) : cross2D a (r • b) = r * cross2D a b := by
  unfold cross2D; simp [Complex.real_smul]; ring

lemma cross2D_I_mul_right (a : ℂ) : cross2D a (I * a) = Complex.normSq a := by
  unfold cross2D
  rw [Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

lemma cross2D_sub_cycle (a b c : ℂ) : cross2D (b - a) (c - a) = cross2D (c - b) (a - b) := by
  unfold cross2D; simp; ring

lemma cross2D_mul_eq_im (a b : ℂ) : cross2D a b = (starRingEnd ℂ a * b).im := by
  unfold cross2D; simp; ring

lemma cross2D_exp_I (α β : ℝ) :
    cross2D (Complex.exp (α * I)) (Complex.exp (β * I)) = Real.sin (β - α) := by
  unfold cross2D
  rw [Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, Real.sin_sub]
  ring

lemma cross2D_unit_mul (z a b : ℂ) (hz : ‖z‖ = 1) : cross2D (z * a) (z * b) = cross2D a b := by
  have hsq : z.re * z.re + z.im * z.im = 1 := by
    have := Complex.normSq_eq_norm_sq z
    rw [hz, one_pow, Complex.normSq_apply] at this
    exact this
  unfold cross2D
  simp only [Complex.mul_re, Complex.mul_im]
  calc (z.re * a.re - z.im * a.im) * (z.re * b.im + z.im * b.re) -
        (z.re * a.im + z.im * a.re) * (z.re * b.re - z.im * b.im)
      = (z.re * z.re + z.im * z.im) * (a.re * b.im - a.im * b.re) := by ring
    _ = a.re * b.im - a.im * b.re := by rw [hsq, one_mul]

lemma continuous_cross2D : Continuous (fun p : ℂ × ℂ ↦ cross2D p.1 p.2) := by
  unfold cross2D
  fun_prop

lemma cross2D_eq_zero_iff_exists_smul {a b : ℂ} (ha : a ≠ 0) :
    cross2D a b = 0 ↔ ∃ t : ℝ, b = t • a := by
  constructor
  · intro h
    unfold cross2D at h
    by_cases hre : a.re ≠ 0
    · refine ⟨b.re / a.re, ?_⟩
      apply Complex.ext
      · simp [Complex.real_smul, div_mul_cancel₀ _ hre]
      · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero]
        field_simp [hre]
        linarith
    · push Not at hre
      have him : a.im ≠ 0 := fun him0 ↦ ha (Complex.ext hre him0)
      rw [hre, zero_mul, zero_sub] at h
      have hbre : b.re = 0 := (mul_eq_zero.mp (neg_eq_zero.mp h)).resolve_left him
      refine ⟨b.im / a.im, ?_⟩
      apply Complex.ext
      · simp [Complex.real_smul, hre, hbre]
      · simp [Complex.real_smul, div_mul_cancel₀ _ him]
  · rintro ⟨t, rfl⟩
    rw [cross2D_smul_right, cross2D_self, mul_zero]

lemma cross2D_linear_comb {u v w : ℂ} (huv : cross2D u v ≠ 0) :
    w = (cross2D w v / cross2D u v) • u + (cross2D u w / cross2D u v) • v := by
  unfold cross2D at huv ⊢
  apply Complex.ext
  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff huv]
    ring
  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff huv]
    ring

lemma exists_pos_comb_of_cross2D_pos {u v w : ℂ}
    (huv : 0 < cross2D u v) (huw : 0 < cross2D u w) (hwv : 0 < cross2D w v) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ w = α • u + β • v :=
  ⟨cross2D w v / cross2D u v, cross2D u w / cross2D u v,
    div_pos hwv huv, div_pos huw huv, cross2D_linear_comb huv.ne'⟩

lemma exists_nonneg_comb_of_cross2D_nonneg {u v w : ℂ}
    (huv : 0 < cross2D u v) (huw : 0 ≤ cross2D u w) (hwv : 0 ≤ cross2D w v) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ w = α • u + β • v :=
  ⟨cross2D w v / cross2D u v, cross2D u w / cross2D u v,
    div_nonneg hwv huv.le, div_nonneg huw huv.le, cross2D_linear_comb huv.ne'⟩

/-- Any nonempty open interval in `ℝ` contains an angle whose unit vector is not collinear with
any vector in a finite set of nonzero complex numbers. -/
lemma exists_angle_in_Ioo_cross2D_ne_zero {a b : ℝ} (hab : a < b) (S : Finset ℂ) :
    ∃ θ ∈ Set.Ioo a b, ∀ r ∈ S, r ≠ 0 → cross2D (Complex.exp (θ * I)) r ≠ 0 := by
  classical
  let K : Finset ℤ := Finset.Icc (Int.floor ((a - Real.pi) / Real.pi) - 2)
    (Int.ceil ((b + Real.pi) / Real.pi) + 2)
  let bad' : Set ℝ := ⋃ r ∈ S, (fun k : ℤ ↦ r.arg + (k : ℝ) * Real.pi) '' (K : Set ℤ)
  have hbad'_fin : bad'.Finite :=
    S.finite_toSet.biUnion fun r _ ↦ K.finite_toSet.image _
  obtain ⟨θ, hθIoo, hθnot⟩ := ((Set.Ioo_infinite hab).sdiff hbad'_fin).nonempty
  refine ⟨θ, hθIoo, fun r hrS hr0 hzero ↦ ?_⟩
  have hr_eq : r = ‖r‖ • Complex.exp (r.arg * I) := by
    rw [Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
  rw [hr_eq, cross2D_smul_right, cross2D_exp_I] at hzero
  have hsin : Real.sin (r.arg - θ) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (norm_ne_zero_iff.mpr hr0)
  rw [Real.sin_eq_zero_iff] at hsin
  rcases hsin with ⟨m, hm⟩
  have hθ_eq : θ = r.arg + ((-m : ℤ) : ℝ) * Real.pi := by
    push_cast; linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have harg_lo : -Real.pi < r.arg := Complex.neg_pi_lt_arg r
  have harg_hi : r.arg ≤ Real.pi := Complex.arg_le_pi r
  have hm_mem : (-m : ℤ) ∈ K := by
    rw [Finset.mem_Icc]
    have h1 : (a - Real.pi) / Real.pi < ((-m : ℤ) : ℝ) := by
      rw [div_lt_iff₀ hpi]
      have : a < θ := hθIoo.1
      push_cast at hθ_eq ⊢
      linarith
    have h2 : ((-m : ℤ) : ℝ) < (b + Real.pi) / Real.pi := by
      rw [lt_div_iff₀ hpi]
      have : θ < b := hθIoo.2
      push_cast at hθ_eq ⊢
      linarith
    constructor
    · have hf : Int.floor ((a - Real.pi) / Real.pi) ≤ -m :=
        Int.floor_le_iff.mpr (by linarith)
      omega
    · have hc : -m ≤ Int.ceil ((b + Real.pi) / Real.pi) :=
        Int.le_ceil_iff.mpr (by linarith)
      omega
  exact hθnot (Set.mem_biUnion hrS ⟨-m, hm_mem, hθ_eq.symm⟩)

end Cross2D

/-! ### 2. Directed Cyclic Edges and Strictly Convex Polygons -/

section StrictConvexPoly

variable {V : Type*}

/-- Directed cyclic edge `u → v` along a list `L` (wrapping from the last entry to index `0`). -/
def hasDirEdge (L : List V) (u v : V) : Prop :=
  ∃ (i : ℕ) (hi : i < L.length),
    L[i] = u ∧
    L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)) = v

/-- Undirected cyclic edge `{u, v}` along a list `L`. -/
def hasUndirEdge (L : List V) (u v : V) : Prop :=
  hasDirEdge L u v ∨ hasDirEdge L v u

/-- A list `L` of at least 3 distinct vertices whose placement `ν` forms a counterclockwise
strictly convex polygon in `ℂ`. -/
def IsStrictConvexPoly (ν : V → ℂ) (L : List V) : Prop :=
  3 ≤ L.length ∧ L.Nodup ∧
  ∀ (i j : Fin L.length), j ≠ i → j.val ≠ (i.val + 1) % L.length →
    0 < cross2D
      (ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))) -
        ν L[i.val])
      (ν L[j.val] - ν L[i.val])

/-- The closed convex polygon bounded by `L` under `ν` (intersection of closed left half-planes). -/
def polyClosed (ν : V → ℂ) (L : List V) : Set ℂ :=
  {p : ℂ | ∀ i : Fin L.length,
    0 ≤ cross2D
      (ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))) -
        ν L[i.val])
      (p - ν L[i.val])}

/-- The open convex polygon bounded by `L` under `ν` (intersection of open left half-planes). -/
def polyOpen (ν : V → ℂ) (L : List V) : Set ℂ :=
  {p : ℂ | ∀ i : Fin L.length,
    0 < cross2D
      (ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))) -
        ν L[i.val])
      (p - ν L[i.val])}

lemma mem_polyClosed_iff {ν : V → ℂ} {L : List V} {p : ℂ} :
    p ∈ polyClosed ν L ↔ ∀ i : Fin L.length,
      0 ≤ cross2D
        (ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))) -
          ν L[i.val])
        (p - ν L[i.val]) := by rfl

lemma mem_polyOpen_iff {ν : V → ℂ} {L : List V} {p : ℂ} :
    p ∈ polyOpen ν L ↔ ∀ i : Fin L.length,
      0 < cross2D
        (ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))) -
          ν L[i.val])
        (p - ν L[i.val]) := by rfl

lemma polyOpen_subset_polyClosed (ν : V → ℂ) (L : List V) :
    polyOpen ν L ⊆ polyClosed ν L :=
  fun _ hp i ↦ (hp i).le

lemma isOpen_polyOpen (ν : V → ℂ) (L : List V) : IsOpen (polyOpen ν L) := by
  have heq : polyOpen ν L =
      ⋂ i : Fin L.length, {p : ℂ | 0 < cross2D
        (ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))) -
          ν L[i.val])
        (p - ν L[i.val])} := by
    ext p; simp [polyOpen]
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const ?_
  exact continuous_cross2D.comp (continuous_const.prodMk (continuous_id.sub continuous_const))

lemma isClosed_polyClosed (ν : V → ℂ) (L : List V) : IsClosed (polyClosed ν L) := by
  have heq : polyClosed ν L =
      ⋂ i : Fin L.length, {p : ℂ | 0 ≤ cross2D
        (ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))) -
          ν L[i.val])
        (p - ν L[i.val])} := by
    ext p; simp [polyClosed]
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_le continuous_const ?_
  exact continuous_cross2D.comp (continuous_const.prodMk (continuous_id.sub continuous_const))

lemma convex_polyClosed (ν : V → ℂ) (L : List V) : Convex ℝ (polyClosed ν L) := by
  intro p hp q hq a b ha hb hab i
  have hsub : (a • p + b • q) - ν L[i.val] =
      a • (p - ν L[i.val]) + b • (q - ν L[i.val]) := by
    have : ν L[i.val] = (a + b) • ν L[i.val] := by rw [hab, one_smul]
    rw [add_smul] at this
    calc a • p + b • q - ν L[i.val]
        = a • p + b • q - (a • ν L[i.val] + b • ν L[i.val]) := by rw [← this]
      _ = a • (p - ν L[i.val]) + b • (q - ν L[i.val]) := by
          simp only [smul_sub]; abel
  rw [hsub, cross2D_add_right, cross2D_smul_right, cross2D_smul_right]
  exact add_nonneg (mul_nonneg ha (hp i)) (mul_nonneg hb (hq i))

lemma convex_polyOpen (ν : V → ℂ) (L : List V) : Convex ℝ (polyOpen ν L) := by
  intro p hp q hq a b ha hb hab i
  have hsub : (a • p + b • q) - ν L[i.val] =
      a • (p - ν L[i.val]) + b • (q - ν L[i.val]) := by
    have : ν L[i.val] = (a + b) • ν L[i.val] := by rw [hab, one_smul]
    rw [add_smul] at this
    calc a • p + b • q - ν L[i.val]
        = a • p + b • q - (a • ν L[i.val] + b • ν L[i.val]) := by rw [← this]
      _ = a • (p - ν L[i.val]) + b • (q - ν L[i.val]) := by
          simp only [smul_sub]; abel
  rw [hsub, cross2D_add_right, cross2D_smul_right, cross2D_smul_right]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [hb1, zero_mul, one_mul, zero_add]
    exact hq i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hp i)) (mul_nonneg hb (hq i).le)

lemma IsStrictConvexPoly.vertex_mem_polyClosed {ν : V → ℂ} {L : List V}
    (hL : IsStrictConvexPoly ν L) (j : Fin L.length) :
    ν L[j.val] ∈ polyClosed ν L := by
  intro i
  by_cases hji : j = i
  · subst hji; simp
  · by_cases hjnext : j.val = (i.val + 1) % L.length
    · have : L[j.val] =
          L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)) := by
        congr 1
      rw [this]; simp
    · exact (hL.2.2 i j hji hjnext).le

lemma IsStrictConvexPoly.mem_polyClosed_of_mem {ν : V → ℂ} {L : List V}
    (hL : IsStrictConvexPoly ν L) {v : V} (hv : v ∈ L) :
    ν v ∈ polyClosed ν L := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  exact hL.vertex_mem_polyClosed ⟨j, hj⟩

lemma IsStrictConvexPoly.vertex_notMem_polyOpen {ν : V → ℂ} {L : List V}
    (_hL : IsStrictConvexPoly ν L) {v : V} (hv : v ∈ L) :
    ν v ∉ polyOpen ν L := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  intro hopen
  have := hopen ⟨i, hi⟩
  simp at this

lemma IsStrictConvexPoly.polyOpen_nonempty {ν : V → ℂ} {L : List V}
    (hL : IsStrictConvexPoly ν L) :
    (polyOpen ν L).Nonempty := by
  have hlen : 3 ≤ L.length := hL.1
  let p : ℂ := ((1 / 3 : ℝ) • ν (L[0]'(by omega)) + (1 / 3 : ℝ) • ν (L[1]'(by omega))) +
    (1 / 3 : ℝ) • ν (L[2]'(by omega))
  refine ⟨p, fun i ↦ ?_⟩
  let e : ℂ := ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by omega))) - ν L[i.val]
  have hsub : p - ν L[i.val] =
      ((1 / 3 : ℝ) • (ν (L[0]'(by omega)) - ν L[i.val]) +
        (1 / 3 : ℝ) • (ν (L[1]'(by omega)) - ν L[i.val])) +
        (1 / 3 : ℝ) • (ν (L[2]'(by omega)) - ν L[i.val]) := by
    have h1 : ν L[i.val] = ((1 / 3 : ℝ) + (1 / 3 : ℝ) + (1 / 3 : ℝ)) • ν L[i.val] := by
      norm_num
    rw [add_smul, add_smul] at h1
    dsimp only [p]
    calc ((1 / 3 : ℝ) • ν (L[0]'(by omega)) + (1 / 3 : ℝ) • ν (L[1]'(by omega))) +
            (1 / 3 : ℝ) • ν (L[2]'(by omega)) - ν L[i.val]
        = ((1 / 3 : ℝ) • ν (L[0]'(by omega)) + (1 / 3 : ℝ) • ν (L[1]'(by omega))) +
            (1 / 3 : ℝ) • ν (L[2]'(by omega)) -
            (((1 / 3 : ℝ) • ν L[i.val] + (1 / 3 : ℝ) • ν L[i.val]) +
              (1 / 3 : ℝ) • ν L[i.val]) := by rw [← h1]
      _ = ((1 / 3 : ℝ) • (ν (L[0]'(by omega)) - ν L[i.val]) +
            (1 / 3 : ℝ) • (ν (L[1]'(by omega)) - ν L[i.val])) +
            (1 / 3 : ℝ) • (ν (L[2]'(by omega)) - ν L[i.val]) := by
          simp only [smul_sub]; abel
  change 0 < cross2D e (p - ν L[i.val])
  rw [hsub, cross2D_add_right, cross2D_add_right, cross2D_smul_right, cross2D_smul_right,
    cross2D_smul_right]
  have hc0 : (0 : ℝ) ≤ cross2D e (ν (L[0]'(by omega)) - ν L[i.val]) :=
    hL.vertex_mem_polyClosed ⟨0, by omega⟩ i
  have hc1 : (0 : ℝ) ≤ cross2D e (ν (L[1]'(by omega)) - ν L[i.val]) :=
    hL.vertex_mem_polyClosed ⟨1, by omega⟩ i
  have hc2 : (0 : ℝ) ≤ cross2D e (ν (L[2]'(by omega)) - ν L[i.val]) :=
    hL.vertex_mem_polyClosed ⟨2, by omega⟩ i
  have h13 : (0 : ℝ) < 1 / 3 := by norm_num
  have hex : ∃ k : Fin 3, k.val ≠ i.val ∧ k.val ≠ (i.val + 1) % L.length := by
    by_cases h0 : (0 : ℕ) ≠ i.val ∧ (0 : ℕ) ≠ (i.val + 1) % L.length
    · exact ⟨0, h0⟩
    · by_cases h1 : (1 : ℕ) ≠ i.val ∧ (1 : ℕ) ≠ (i.val + 1) % L.length
      · exact ⟨1, h1⟩
      · exact ⟨2, by omega, by omega⟩
  rcases hex with ⟨⟨k, hk3⟩, hki, hkn⟩
  have hpos : 0 < cross2D e (ν (L[k]'(by omega)) - ν L[i.val]) :=
    hL.2.2 i ⟨k, by omega⟩ (fun h ↦ hki (congrArg Fin.val h)) hkn
  interval_cases k
  · linarith [mul_pos h13 hpos, mul_nonneg h13.le hc1, mul_nonneg h13.le hc2]
  · linarith [mul_pos h13 hpos, mul_nonneg h13.le hc0, mul_nonneg h13.le hc2]
  · linarith [mul_pos h13 hpos, mul_nonneg h13.le hc0, mul_nonneg h13.le hc1]

lemma IsStrictConvexPoly.closure_polyOpen_eq_polyClosed {ν : V → ℂ} {L : List V}
    (hL : IsStrictConvexPoly ν L) :
    closure (polyOpen ν L) = polyClosed ν L := by
  apply Set.Subset.antisymm
  · exact closure_minimal (polyOpen_subset_polyClosed ν L) (isClosed_polyClosed ν L)
  · intro q hq
    obtain ⟨p₀, hp₀⟩ := hL.polyOpen_nonempty
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := min (1 / 2) (ε / (2 * (‖p₀ - q‖ + 1)))
    have htpos : 0 < t := by
      refine lt_min (by norm_num) (div_pos hε ?_)
      linarith [norm_nonneg (p₀ - q)]
    have htlt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let x : ℂ := (1 - t) • q + t • p₀
    refine ⟨x, ?_, ?_⟩
    · intro i
      have hsub : x - ν L[i.val] = (1 - t) • (q - ν L[i.val]) + t • (p₀ - ν L[i.val]) := by
        have h1 : ν L[i.val] = ((1 - t) + t) • ν L[i.val] := by rw [sub_add_cancel, one_smul]
        rw [add_smul] at h1
        dsimp only [x]
        calc (1 - t) • q + t • p₀ - ν L[i.val]
            = (1 - t) • q + t • p₀ - ((1 - t) • ν L[i.val] + t • ν L[i.val]) := by rw [← h1]
          _ = (1 - t) • (q - ν L[i.val]) + t • (p₀ - ν L[i.val]) := by
              simp only [smul_sub]; abel
      rw [hsub, cross2D_add_right, cross2D_smul_right, cross2D_smul_right]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hq i)) (mul_pos htpos (hp₀ i))
    · rw [dist_eq_norm]
      have hdiff : q - x = (-t) • (p₀ - q) := by
        dsimp only [x]
        rw [sub_smul, one_smul, neg_smul, smul_sub]
        abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos htpos]
      have ht_le : t ≤ ε / (2 * (‖p₀ - q‖ + 1)) := min_le_right _ _
      calc t * ‖p₀ - q‖ ≤ (ε / (2 * (‖p₀ - q‖ + 1))) * ‖p₀ - q‖ :=
            mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
        _ < (ε / (2 * (‖p₀ - q‖ + 1))) * (2 * (‖p₀ - q‖ + 1)) :=
            mul_lt_mul_of_pos_left (by linarith [norm_nonneg (p₀ - q)])
              (div_pos hε (by linarith [norm_nonneg (p₀ - q)]))
        _ = ε := div_mul_cancel₀ ε (by linarith [norm_nonneg (p₀ - q)])

private lemma add_one_mod_eq {a n : ℕ} (ha : a < n) :
    (a + 1) % n = if a + 1 < n then a + 1 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : a + 1 = n := by omega
    rw [this, Nat.mod_self]

lemma IsStrictConvexPoly.edge_ne_zero {ν : V → ℂ} {L : List V} (hL : IsStrictConvexPoly ν L)
    (i : Fin L.length) :
    ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))) -
      ν L[i.val] ≠ 0 := by
  have hlen : 3 ≤ L.length := hL.1
  have hi : i.val < L.length := i.isLt
  have hmod : (i.val + 1) % L.length = if i.val + 1 < L.length then i.val + 1 else 0 :=
    add_one_mod_eq hi
  have hex : ∃ j : Fin L.length, j ≠ i ∧ j.val ≠ (i.val + 1) % L.length := by
    by_cases h0 : (0 : ℕ) ≠ i.val ∧ (0 : ℕ) ≠ (i.val + 1) % L.length
    · exact ⟨⟨0, by omega⟩, fun h ↦ h0.1 (congrArg Fin.val h), h0.2⟩
    · by_cases h1 : (1 : ℕ) ≠ i.val ∧ (1 : ℕ) ≠ (i.val + 1) % L.length
      · exact ⟨⟨1, by omega⟩, fun h ↦ h1.1 (congrArg Fin.val h), h1.2⟩
      · have h0' : i.val = 0 ∨ (i.val + 1) % L.length = 0 := by tauto
        have h1' : i.val = 1 ∨ (i.val + 1) % L.length = 1 := by tauto
        refine ⟨⟨2, by omega⟩, fun h ↦ ?_, ?_⟩
        · have hval : (2 : ℕ) = i.val := congrArg Fin.val h
          rw [hmod] at h0' h1'
          by_cases hlt : i.val + 1 < L.length
          · simp only [hlt, ↓reduceIte] at h0' h1'
            rcases h0' with h0' | h0' <;> rcases h1' with h1' | h1' <;> omega
          · simp only [hlt, ↓reduceIte] at h0' h1'
            rcases h0' with h0' | h0' <;> rcases h1' with h1' | h1' <;> omega
        · change (2 : ℕ) ≠ (i.val + 1) % L.length
          rw [hmod] at h0' h1' ⊢
          by_cases hlt : i.val + 1 < L.length
          · simp only [hlt, ↓reduceIte] at h0' h1' ⊢
            rcases h0' with h0' | h0' <;> rcases h1' with h1' | h1' <;> omega
          · simp only [hlt, ↓reduceIte] at h0' h1' ⊢
            rcases h0' with h0' | h0' <;> rcases h1' with h1' | h1' <;> omega
  rcases hex with ⟨j, hji, hjn⟩
  have hpos := hL.2.2 i j hji hjn
  intro h0
  rw [h0, cross2D_zero_left] at hpos
  exact lt_irrefl 0 hpos

lemma IsStrictConvexPoly.mem_segment_of_cross2D_eq_zero {ν : V → ℂ} {L : List V}
    (hL : IsStrictConvexPoly ν L) {p : ℂ} (hp : p ∈ polyClosed ν L) (i : Fin L.length)
    (hzero : cross2D
      (ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))) -
        ν L[i.val])
      (p - ν L[i.val]) = 0) :
    p ∈ segment ℝ (ν L[i.val])
      (ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _
        (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)))) := by
  have hlen : 3 ≤ L.length := hL.1
  have hi : i.val < L.length := i.isLt
  have hposL : 0 < L.length := by omega
  let i1 : Fin L.length := ⟨(i.val + 1) % L.length, Nat.mod_lt _ hposL⟩
  let ip : Fin L.length := ⟨(i.val + L.length - 1) % L.length, Nat.mod_lt _ hposL⟩
  let i2 : Fin L.length := ⟨(i1.val + 1) % L.length, Nat.mod_lt _ hposL⟩
  have hi1_eq : i1.val = if i.val + 1 < L.length then i.val + 1 else 0 := add_one_mod_eq hi
  have hip_eq : ip.val = if i.val = 0 then L.length - 1 else i.val - 1 := by
    change (i.val + L.length - 1) % L.length = _
    split_ifs with h0
    · rw [h0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
    · have h1 : i.val + L.length - 1 = (i.val - 1) + L.length := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hi2_eq : i2.val = if i1.val + 1 < L.length then i1.val + 1 else 0 := add_one_mod_eq i1.isLt
  obtain ⟨t, ht⟩ :=
    (cross2D_eq_zero_iff_exists_smul (IsStrictConvexPoly.edge_ne_zero hL i)).mp hzero
  have hp_eq : p = (1 - t) • ν L[i.val] + t • ν L[i1.val] := by
    have : p = ν L[i.val] + t • (ν L[i1.val] - ν L[i.val]) := by
      rw [← ht]; abel
    rw [this, smul_sub, sub_smul, one_smul]; abel
  have hip_next : (ip.val + 1) % L.length = i.val := by
    rw [add_one_mod_eq ip.isLt]
    split_ifs at hip_eq ⊢ <;> omega
  have hip_pos : 0 < cross2D (ν L[i.val] - ν L[ip.val]) (ν L[i1.val] - ν L[i.val]) := by
    have h1 : i1 ≠ ip := by
      intro h; have hval := congrArg Fin.val h
      split_ifs at hi1_eq hip_eq <;> omega
    have h2 : i1.val ≠ (ip.val + 1) % L.length := by
      rw [hip_next]; split_ifs at hi1_eq <;> omega
    have hcr := hL.2.2 ip i1 h1 h2
    have heq : L[(ip.val + 1) % L.length]'(Nat.mod_lt _ hposL) = L[i.val] := by congr 1
    rw [heq] at hcr
    have hsplit : ν L[i1.val] - ν L[ip.val] =
        (ν L[i1.val] - ν L[i.val]) + (ν L[i.val] - ν L[ip.val]) := by abel
    rw [hsplit, cross2D_add_right, cross2D_self, add_zero] at hcr
    exact hcr
  have ht0 : 0 ≤ t := by
    have hcr := hp ip
    have heq : L[(ip.val + 1) % L.length]'(Nat.mod_lt _ hposL) = L[i.val] := by congr 1
    rw [heq] at hcr
    have hsplit : p - ν L[ip.val] =
        t • (ν L[i1.val] - ν L[i.val]) + (ν L[i.val] - ν L[ip.val]) := by
      rw [← ht]; abel
    rw [hsplit, cross2D_add_right, cross2D_smul_right, cross2D_self, add_zero] at hcr
    exact nonneg_of_mul_nonneg_left hcr hip_pos
  have hi1_pos : 0 < cross2D (ν L[i2.val] - ν L[i1.val]) (ν L[i.val] - ν L[i1.val]) := by
    have h1 : i ≠ i1 := by
      intro h; have hval := congrArg Fin.val h; split_ifs at hi1_eq <;> omega
    have h2 : i.val ≠ (i1.val + 1) % L.length := by
      change i.val ≠ i2.val
      split_ifs at hi1_eq hi2_eq <;> omega
    exact hL.2.2 i1 i h1 h2
  have ht1 : t ≤ 1 := by
    have hcr := hp i1
    have hsplit : p - ν L[i1.val] = (1 - t) • (ν L[i.val] - ν L[i1.val]) := by
      rw [hp_eq]; simp only [sub_smul, one_smul, smul_sub]; abel
    rw [hsplit, cross2D_smul_right] at hcr
    have h1t : 0 ≤ 1 - t := nonneg_of_mul_nonneg_left hcr hi1_pos
    linarith
  exact ⟨1 - t, t, by linarith, ht0, by linarith, hp_eq.symm⟩

lemma IsStrictConvexPoly.mem_polyOpen_of_mem_openSegment_nonadj {ν : V → ℂ} {L : List V}
    (hL : IsStrictConvexPoly ν L) {a b : Fin L.length} (hab : a ≠ b)
    (hn1 : b.val ≠ (a.val + 1) % L.length) (hn2 : a.val ≠ (b.val + 1) % L.length)
    {p : ℂ} (hp : p ∈ openSegment ℝ (ν L[a.val]) (ν L[b.val])) :
    p ∈ polyOpen ν L := by
  rcases hp with ⟨s, t, hs, ht, hst, rfl⟩
  intro i
  have hsub : (s • ν L[a.val] + t • ν L[b.val]) - ν L[i.val] =
      s • (ν L[a.val] - ν L[i.val]) + t • (ν L[b.val] - ν L[i.val]) := by
    have h1 : ν L[i.val] = (s + t) • ν L[i.val] := by rw [hst, one_smul]
    rw [add_smul] at h1
    calc s • ν L[a.val] + t • ν L[b.val] - ν L[i.val]
        = s • ν L[a.val] + t • ν L[b.val] - (s • ν L[i.val] + t • ν L[i.val]) := by rw [← h1]
      _ = s • (ν L[a.val] - ν L[i.val]) + t • (ν L[b.val] - ν L[i.val]) := by
          simp only [smul_sub]; abel
  rw [hsub, cross2D_add_right, cross2D_smul_right, cross2D_smul_right]
  have ha0 := hL.vertex_mem_polyClosed a i
  have hb0 := hL.vertex_mem_polyClosed b i
  by_cases ha_on : a = i ∨ a.val = (i.val + 1) % L.length
  · have hbi : b ≠ i := by
      rintro rfl
      rcases ha_on with rfl | h
      · exact hab rfl
      · exact hn2 h
    have hbn : b.val ≠ (i.val + 1) % L.length := by
      intro h
      rcases ha_on with rfl | h'
      · exact hn1 h
      · exact hab (Fin.ext (h'.trans h.symm))
    exact add_pos_of_nonneg_of_pos (mul_nonneg hs.le ha0) (mul_pos ht (hL.2.2 i b hbi hbn))
  · push Not at ha_on
    exact add_pos_of_pos_of_nonneg (mul_pos hs (hL.2.2 i a ha_on.1 ha_on.2)) (mul_nonneg ht.le hb0)

lemma IsStrictConvexPoly.cross2D_pos_of_mem_openSegment_edge {ν : V → ℂ} {L : List V}
    (hL : IsStrictConvexPoly ν L) (i j : Fin L.length) (hij : j ≠ i)
    {p : ℂ} (hp : p ∈ openSegment ℝ (ν L[i.val])
      (ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))))) :
    0 < cross2D
      (ν (L[(j.val + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt))) -
        ν L[j.val])
      (p - ν L[j.val]) := by
  have hlen : 3 ≤ L.length := hL.1
  have hi := i.isLt
  have hj := j.isLt
  let i1 : Fin L.length := ⟨(i.val + 1) % L.length, Nat.mod_lt _ (by omega)⟩
  have hi1_eq : i1.val = if i.val + 1 < L.length then i.val + 1 else 0 := add_one_mod_eq hi
  have hj1_eq : (j.val + 1) % L.length = if j.val + 1 < L.length then j.val + 1 else 0 :=
    add_one_mod_eq hj
  rcases hp with ⟨s, t, hs, ht, hst, rfl⟩
  have hsub : (s • ν L[i.val] + t • ν L[i1.val]) - ν L[j.val] =
      s • (ν L[i.val] - ν L[j.val]) + t • (ν L[i1.val] - ν L[j.val]) := by
    have h1 : ν L[j.val] = (s + t) • ν L[j.val] := by rw [hst, one_smul]
    rw [add_smul] at h1
    calc s • ν L[i.val] + t • ν L[i1.val] - ν L[j.val]
        = s • ν L[i.val] + t • ν L[i1.val] - (s • ν L[j.val] + t • ν L[j.val]) := by rw [← h1]
      _ = s • (ν L[i.val] - ν L[j.val]) + t • (ν L[i1.val] - ν L[j.val]) := by
          simp only [smul_sub]; abel
  rw [hsub, cross2D_add_right, cross2D_smul_right, cross2D_smul_right]
  have h0 := hL.vertex_mem_polyClosed i j
  have h1 := hL.vertex_mem_polyClosed i1 j
  by_cases hi_on : i.val = (j.val + 1) % L.length
  · have hi1j : i1 ≠ j := by
      intro h; have hval := congrArg Fin.val h
      split_ifs at hi1_eq hj1_eq <;> omega
    have hi1n : i1.val ≠ (j.val + 1) % L.length := by
      split_ifs at hi1_eq hj1_eq <;> omega
    exact add_pos_of_nonneg_of_pos (mul_nonneg hs.le h0) (mul_pos ht (hL.2.2 j i1 hi1j hi1n))
  · exact add_pos_of_pos_of_nonneg (mul_pos hs (hL.2.2 j i hij.symm hi_on)) (mul_nonneg ht.le h1)

/-- The intersection of a strictly convex polygon with the line through two non-adjacent vertices
`a, b` is precisely the closed segment `[ν a, ν b]`. -/
lemma IsStrictConvexPoly.mem_segment_of_mem_polyClosed_chord_line {ν : V → ℂ} {L : List V}
    (hL : IsStrictConvexPoly ν L) {a b : Fin L.length} (hab : a ≠ b)
    (hn1 : b.val ≠ (a.val + 1) % L.length) (hn2 : a.val ≠ (b.val + 1) % L.length)
    {p : ℂ} (hp : p ∈ polyClosed ν L)
    (hline : cross2D (ν L[b.val] - ν L[a.val]) (p - ν L[a.val]) = 0) :
    p ∈ segment ℝ (ν L[a.val]) (ν L[b.val]) := by
  have hne : ν L[b.val] - ν L[a.val] ≠ 0 := by
    intro h0
    have hpos := hL.2.2 a b hab.symm hn1
    rw [h0, cross2D_zero_right] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨t, ht⟩ := (cross2D_eq_zero_iff_exists_smul hne).mp hline
  have hp_eq : p = (1 - t) • ν L[a.val] + t • ν L[b.val] := by
    have : p = ν L[a.val] + t • (ν L[b.val] - ν L[a.val]) := by rw [← ht]; abel
    rw [this, smul_sub, sub_smul, one_smul]; abel
  have ht0 : 0 ≤ t := by
    have hpos := hL.2.2 a b hab.symm hn1
    have hcr := hp a
    rw [ht, cross2D_smul_right] at hcr
    exact nonneg_of_mul_nonneg_left hcr hpos
  have ht1 : t ≤ 1 := by
    have hpos := hL.2.2 b a hab hn2
    have hcr := hp b
    have hsplit : p - ν L[b.val] = (1 - t) • (ν L[a.val] - ν L[b.val]) := by
      rw [hp_eq]; simp only [sub_smul, one_smul, smul_sub]; abel
    rw [hsplit, cross2D_smul_right] at hcr
    have : 0 ≤ 1 - t := nonneg_of_mul_nonneg_left hcr hpos
    linarith
  exact ⟨1 - t, t, by linarith, ht0, by linarith, hp_eq.symm⟩

/-- A counterclockwise triangle `[a, b, c]` with positive cross product is strictly convex. -/
lemma isStrictConvexPoly_triangle {ν : V → ℂ} {a b c : V} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (hpos : 0 < cross2D (ν b - ν a) (ν c - ν a)) :
    IsStrictConvexPoly ν [a, b, c] := by
  refine ⟨by simp, by simp [hab, hbc, hac], fun i j hji hjn ↦ ?_⟩
  have h1 : cross2D (ν c - ν b) (ν a - ν b) = cross2D (ν b - ν a) (ν c - ν a) :=
    (cross2D_sub_cycle (ν a) (ν b) (ν c)).symm
  have h2 : cross2D (ν a - ν c) (ν b - ν c) = cross2D (ν b - ν a) (ν c - ν a) := by
    rw [← cross2D_sub_cycle (ν b) (ν c) (ν a), h1]
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  have hi3 : i < 3 := hi
  have hj3 : j < 3 := hj
  interval_cases i <;> interval_cases j <;> simp_all

private lemma add_mod_sub_cancel {n m k : ℕ} (hm : m < n) :
    ((m + k) % n + (n - k % n)) % n = m := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le m) hm
  have hk : k % n < n := Nat.mod_lt k hn
  have h1 : (k % n + (n - k % n) % n) % n = 0 := by
    by_cases hk0 : k % n = 0
    · rw [hk0, Nat.sub_zero, Nat.mod_self, add_zero, Nat.zero_mod]
    · rw [Nat.mod_eq_of_lt (show n - k % n < n by omega),
        show k % n + (n - k % n) = n by omega, Nat.mod_self]
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod, Nat.add_mod k, h1, add_zero,
    Nat.mod_mod, Nat.mod_eq_of_lt hm]

private lemma sub_add_mod_cancel {n m k : ℕ} (hm : m < n) :
    ((m + (n - k % n)) % n + k) % n = m := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le m) hm
  have hk : k % n < n := Nat.mod_lt k hn
  have h1 : ((n - k % n) % n + k % n) % n = 0 := by
    by_cases hk0 : k % n = 0
    · rw [hk0, Nat.sub_zero, Nat.mod_self, add_zero, Nat.zero_mod]
    · rw [Nat.mod_eq_of_lt (show n - k % n < n by omega),
        show n - k % n + k % n = n by omega, Nat.mod_self]
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod, Nat.add_mod (n - k % n), h1, add_zero,
    Nat.mod_mod, Nat.mod_eq_of_lt hm]

/-- Cyclic rotation preserves `hasDirEdge`. -/
lemma hasDirEdge_rotate {L : List V} (k : ℕ) (u v : V) :
    hasDirEdge (L.rotate k) u v ↔ hasDirEdge L u v := by
  by_cases hL0 : L.length = 0
  · simp [hasDirEdge, hL0]
  · have hpos : 0 < L.length := Nat.pos_of_ne_zero hL0
    constructor
    · rintro ⟨i, hi, h1, h2⟩
      rw [List.length_rotate] at hi
      refine ⟨(i + k) % L.length, Nat.mod_lt _ hpos, ?_, ?_⟩
      · simpa [List.getElem_rotate] using h1
      · have hmod : ((i + k) % L.length + 1) % L.length =
            ((i + 1) % L.length + k) % L.length := by
          rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
        rw [List.getElem_rotate] at h2
        simpa [hmod] using h2
    · rintro ⟨i, hi, h1, h2⟩
      let j : ℕ := (i + (L.length - k % L.length)) % L.length
      have hj : j < (L.rotate k).length := by rw [List.length_rotate]; exact Nat.mod_lt _ hpos
      have hjk : (j + k) % L.length = i := sub_add_mod_cancel hi
      refine ⟨j, hj, ?_, ?_⟩
      · simp only [List.getElem_rotate, hjk]; exact h1
      · have hmod : ((j + 1) % (L.rotate k).length + k) % L.length = (i + 1) % L.length := by
          rw [List.length_rotate, Nat.mod_add_mod]
          calc (j + 1 + k) % L.length = (j + k + 1) % L.length := by congr 1; omega
            _ = ((j + k) % L.length + 1) % L.length := (Nat.mod_add_mod _ _ _).symm
            _ = (i + 1) % L.length := by rw [hjk]
        simp only [List.getElem_rotate, hmod]; exact h2

lemma isStrictConvexPoly_rotate_iff {ν : V → ℂ} {L : List V} (k : ℕ) :
    IsStrictConvexPoly ν (L.rotate k) ↔ IsStrictConvexPoly ν L := by
  by_cases hL0 : L.length = 0
  · simp [IsStrictConvexPoly, hL0]
  · have hpos : 0 < L.length := Nat.pos_of_ne_zero hL0
    simp only [IsStrictConvexPoly, List.length_rotate, List.nodup_rotate]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h i j hji hjn ↦ ?_,
      fun h i j hji hjn ↦ ?_⟩
    · let i' : Fin (L.rotate k).length :=
        ⟨(i.val + (L.length - k % L.length)) % L.length, by
          rw [List.length_rotate]; exact Nat.mod_lt _ hpos⟩
      let j' : Fin (L.rotate k).length :=
        ⟨(j.val + (L.length - k % L.length)) % L.length, by
          rw [List.length_rotate]; exact Nat.mod_lt _ hpos⟩
      have hi' : (i'.val + k) % L.length = i.val := sub_add_mod_cancel i.isLt
      have hj' : (j'.val + k) % L.length = j.val := sub_add_mod_cancel j.isLt
      have hi'1 : ((i'.val + 1) % L.length + k) % L.length = (i.val + 1) % L.length := by
        rw [Nat.mod_add_mod]
        calc (i'.val + 1 + k) % L.length = (i'.val + k + 1) % L.length := by congr 1; omega
          _ = ((i'.val + k) % L.length + 1) % L.length := (Nat.mod_add_mod _ _ _).symm
          _ = (i.val + 1) % L.length := by rw [hi']
      have hne1 : j' ≠ i' := fun heq ↦
        hji (Fin.ext (by rw [← hj', ← hi', congrArg Fin.val heq]))
      have hne2 : j'.val ≠ (i'.val + 1) % L.length := fun heq ↦
        hjn (by rw [← hj', heq, hi'1])
      have hcr := h i' j' hne1 hne2
      simp only [List.getElem_rotate, hi', hj', hi'1] at hcr
      exact hcr
    · let i' : Fin L.length := ⟨(i.val + k) % L.length, Nat.mod_lt _ hpos⟩
      let j' : Fin L.length := ⟨(j.val + k) % L.length, Nat.mod_lt _ hpos⟩
      have hi'1 : (i'.val + 1) % L.length = ((i.val + 1) % L.length + k) % L.length := by
        dsimp only [i']; rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
      have hlt_i : i.val < L.length := by simpa [List.length_rotate] using i.isLt
      have hlt_j : j.val < L.length := by simpa [List.length_rotate] using j.isLt
      have hne1 : j' ≠ i' := by
        intro heq
        have hval : (j.val + k) % L.length = (i.val + k) % L.length := congrArg Fin.val heq
        have := congrArg (fun x ↦ (x + (L.length - k % L.length)) % L.length) hval
        rw [add_mod_sub_cancel hlt_j, add_mod_sub_cancel hlt_i] at this
        exact hji (Fin.ext this)
      have hne2 : j'.val ≠ (i'.val + 1) % L.length := by
        intro heq
        rw [hi'1] at heq
        have hlt_i1 : (i.val + 1) % L.length < L.length := Nat.mod_lt _ hpos
        have := congrArg (fun x ↦ (x + (L.length - k % L.length)) % L.length) heq
        dsimp only [j'] at this
        rw [add_mod_sub_cancel hlt_j, add_mod_sub_cancel hlt_i1] at this
        exact hjn this
      have hcr := h i' j' hne1 hne2
      simp only [List.getElem_rotate]
      simpa only [i', j', hi'1] using hcr

/-! ### 3. Perturbation and Vertex-Splitting Strict-Convexity Lemmas -/

private lemma nonadjPairs_nonempty {n : ℕ} (hn : 3 ≤ n) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.2 ≠ p.1 ∧ p.2.val ≠ (p.1.val + 1) % n).attach.Nonempty := by
  refine ⟨⟨(⟨0, by omega⟩, ⟨2, by omega⟩), ?_⟩, Finset.mem_attach _ _⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, by
    dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega⟩

private lemma getElem_eq_of_eq {L : List V} {i j : ℕ} (hi : i < L.length) (hj : j < L.length)
    (h : i = j) : L[i]'hi = L[j]'hj := by
  subst h; rfl

private lemma split_mapIdx_spec {n m : ℕ} (hm : 3 ≤ m) (hn : n = m + 1) {i j : Fin n}
    (hji : j ≠ i) (hjn : j.val ≠ (i.val + 1) % n)
    (hi0 : i.val ≠ 0) (hi1j0 : ¬(i.val = 1 ∧ j.val = 0))
    (hilastj1 : ¬(i.val = m ∧ j.val = 1)) :
    let f : Fin n → Fin m := fun t ↦ if t.val ≤ 1 then ⟨0, by omega⟩ else ⟨t.val - 1, by omega⟩
    (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).val = ((f i).val + 1) % m ∧
    f j ≠ f i ∧ (f j).val ≠ ((f i).val + 1) % m := by
  intro f
  have hi := i.isLt
  have hj := j.isLt
  have hji_val : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
  have hfi : (f i).val = if i.val ≤ 1 then 0 else i.val - 1 := by
    dsimp only [f]; split_ifs <;> rfl
  have hfj : (f j).val = if j.val ≤ 1 then 0 else j.val - 1 := by
    dsimp only [f]; split_ifs <;> rfl
  have hi1_val : (i.val + 1) % n = if i.val + 1 < n then i.val + 1 else 0 := add_one_mod_eq hi
  have hfi1 : (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).val =
      if (i.val + 1) % n ≤ 1 then 0 else (i.val + 1) % n - 1 := by
    dsimp only [f]; split_ifs <;> rfl
  have hmodm : ((f i).val + 1) % m = if (f i).val + 1 < m then (f i).val + 1 else 0 :=
    add_one_mod_eq (f i).isLt
  refine ⟨?_, ?_, ?_⟩
  · rw [hfi1, hmodm]
    split_ifs at hfi hi1_val ⊢ <;> omega
  · intro h; have hval := congrArg Fin.val h
    split_ifs at hfi hfj <;> omega
  · intro hval
    rw [hmodm] at hval
    split_ifs at hfi hfj hi1_val hval <;> omega

/-- Replacing one vertex placement `ν z` by a sufficiently close point preserves strict convexity
of every polygon containing (or avoiding) `z`. -/
lemma IsStrictConvexPoly.eventually_perturb_vertex [DecidableEq V] {ν : V → ℂ} {L : List V}
    (hL : IsStrictConvexPoly ν L) (z : V) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ w : ℂ, ‖w - ν z‖ < ε₀ →
      IsStrictConvexPoly (Function.update ν z w) L := by
  classical
  have hlen : 3 ≤ L.length := hL.1
  let P : Finset (Fin L.length × Fin L.length) :=
    Finset.univ.filter fun p ↦ p.2 ≠ p.1 ∧ p.2.val ≠ (p.1.val + 1) % L.length
  have hopen : ∀ p ∈ P,
      ∃ δ > 0, ∀ w : ℂ, ‖w - ν z‖ < δ →
        0 < cross2D
          (Function.update ν z w
              (L[(p.1.val + 1) % L.length]'(Nat.mod_lt _ (by omega))) -
            Function.update ν z w L[p.1.val])
          (Function.update ν z w L[p.2.val] - Function.update ν z w L[p.1.val]) := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    let f : ℂ → ℝ := fun w ↦ cross2D
      (Function.update ν z w
          (L[(p.1.val + 1) % L.length]'(Nat.mod_lt _ (by omega))) -
        Function.update ν z w L[p.1.val])
      (Function.update ν z w L[p.2.val] - Function.update ν z w L[p.1.val])
    have hcont_upd : ∀ v : V, Continuous (fun w : ℂ ↦ Function.update ν z w v) := fun v ↦ by
      by_cases hv : v = z
      · subst hv; simp only [Function.update_self]; exact continuous_id
      · simp only [Function.update_of_ne hv]; exact continuous_const
    have hcont : Continuous f :=
      continuous_cross2D.comp (((hcont_upd _).sub (hcont_upd _)).prodMk
        ((hcont_upd _).sub (hcont_upd _)))
    have hpos : 0 < f (ν z) := by
      dsimp only [f]; simp only [Function.update_eq_self]
      exact hL.2.2 p.1 p.2 hp.1 hp.2
    have hnhds : {w : ℂ | 0 < f w} ∈ 𝓝 (ν z) :=
      (isOpen_lt continuous_const hcont).mem_nhds hpos
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    exact ⟨δ, hδ, fun w hw ↦ hball (by simpa [Metric.mem_ball, dist_eq_norm] using hw)⟩
  choose δ hδpos hδprop using hopen
  have hPne : P.attach.Nonempty := nonadjPairs_nonempty hlen
  let ε₀ : ℝ := P.attach.inf' hPne (fun p ↦ δ p.val p.property)
  refine ⟨ε₀, ?_, fun w hw ↦ ⟨hL.1, hL.2.1, fun i j hji hjn ↦ ?_⟩⟩
  · dsimp only [ε₀]; rw [Finset.lt_inf'_iff]
    intro p _; exact hδpos p.val p.property
  · have hmem : (i, j) ∈ P := by simp [P, hji, hjn]
    have hle : ε₀ ≤ δ (i, j) hmem := Finset.inf'_le _ (Finset.mem_attach _ ⟨(i, j), hmem⟩)
    exact hδprop (i, j) hmem w (lt_of_lt_of_le hw hle)

/-- Helper: every tail vertex of a strictly convex polygon `z :: w_next :: (mid ++ [w_prev])`
lies in the nonnegative cone spanned by `ν w_next - ν z` and `ν w_prev - ν z`, with nonzero
displacement from `ν z`. -/
private lemma head_cone_decomp {ν : V → ℂ} {z w_next w_prev : V} {mid : List V}
    (hL : IsStrictConvexPoly ν (z :: w_next :: (mid ++ [w_prev])))
    {v : V} (hv : v ∈ w_next :: (mid ++ [w_prev])) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ (0 < α ∨ 0 < β) ∧
      ν v - ν z = α • (ν w_next - ν z) + β • (ν w_prev - ν z) := by
  set L := z :: w_next :: (mid ++ [w_prev]) with hLdef
  have hlenL : L.length = mid.length + 3 := by simp [hLdef]
  have hL0 : L[0]'(by omega) = z := rfl
  have hL1 : L[1]'(by omega) = w_next := rfl
  have hLlast : L[mid.length + 2]'(by omega) = w_prev := by
    simp [hLdef, List.getElem_append_right]
  have hwn_wp : 0 < cross2D (ν w_next - ν z) (ν w_prev - ν z) := by
    have hcr := hL.2.2 ⟨0, by omega⟩ ⟨mid.length + 2, by omega⟩
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    have hmod1 : (0 + 1) % L.length = 1 := Nat.mod_eq_of_lt (by omega)
    have heq1 : L[(0 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = w_next :=
      (getElem_eq_of_eq _ (by omega) hmod1).trans hL1
    simpa only [hL0, heq1, hLlast] using hcr
  by_cases hvw1 : v = w_next
  · exact ⟨1, 0, zero_le_one, le_rfl, Or.inl zero_lt_one, by simp [hvw1]⟩
  · by_cases hvw2 : v = w_prev
    · exact ⟨0, 1, le_rfl, zero_le_one, Or.inr zero_lt_one, by simp [hvw2]⟩
    · obtain ⟨k, hk, hvk⟩ := List.getElem_of_mem hv
      have hk_len : (w_next :: (mid ++ [w_prev])).length = mid.length + 2 := by simp
      have hk_lt : k < mid.length + 2 := hk_len ▸ hk
      have hkL : k + 1 < L.length := by omega
      have hLk : L[k + 1]'hkL = v := by simpa [hLdef] using hvk
      have hc1 : 0 ≤ cross2D (ν w_next - ν z) (ν v - ν z) := by
        have hmem := hL.vertex_mem_polyClosed ⟨k + 1, hkL⟩ ⟨0, by omega⟩
        have hmod1 : (0 + 1) % L.length = 1 := Nat.mod_eq_of_lt (by omega)
        have heq1 : L[(0 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = w_next :=
          (getElem_eq_of_eq _ (by omega) hmod1).trans hL1
        simpa only [hL0, heq1, hLk] using hmem
      have hc2 : 0 ≤ cross2D (ν v - ν z) (ν w_prev - ν z) := by
        have hmem := hL.vertex_mem_polyClosed ⟨k + 1, hkL⟩ ⟨mid.length + 2, by omega⟩
        have hmod0 : (mid.length + 2 + 1) % L.length = 0 := by rw [hlenL]; exact Nat.mod_self _
        have hLnext : L[(mid.length + 2 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = z :=
          (getElem_eq_of_eq _ (by omega) hmod0).trans hL0
        rw [hLnext, hLlast, hLk] at hmem
        have hsplit : ν v - ν w_prev = (ν v - ν z) + (ν z - ν w_prev) := by abel
        rw [hsplit, cross2D_add_right, cross2D_self, add_zero] at hmem
        have hrew : cross2D (ν z - ν w_prev) (ν v - ν z) =
            cross2D (ν v - ν z) (ν w_prev - ν z) := by
          rw [show ν z - ν w_prev = -(ν w_prev - ν z) by abel, cross2D_neg_left, cross2D_skew,
            neg_neg]
        linarith
      obtain ⟨α, β, hα, hβ, hvcomb⟩ := exists_nonneg_comb_of_cross2D_nonneg hwn_wp hc1 hc2
      have hvne : ν v - ν z ≠ 0 := by
        intro h0
        have hk0 : k ≠ 0 := by
          intro hk0; subst hk0; exact hvw1 hvk.symm
        have hpos := hL.2.2 ⟨0, by omega⟩ ⟨k + 1, hkL⟩
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        rw [hL0, hLk, h0, cross2D_zero_right] at hpos
        exact lt_irrefl 0 hpos
      refine ⟨α, β, hα, hβ, ?_, hvcomb⟩
      rcases eq_or_lt_of_le hα with rfl | hα'
      · rcases eq_or_lt_of_le hβ with rfl | hβ'
        · exfalso; apply hvne; simp [hvcomb]
        · exact Or.inr hβ'
      · exact Or.inl hα'

/-- Expanding the head vertex `z` of a strictly convex polygon `z :: w_next :: (mid ++ [w_prev])`
into `[x, y]` with `ν' x = ν z` and `ν' y = ν z + ε • u`, under the cone conditions
`0 < cross2D u (ν w_prev - ν z)` and `0 < cross2D u (ν w_next - ν z)`. -/
lemma IsStrictConvexPoly.eventually_split_head_xy [DecidableEq V]
    {ν ν' : V → ℂ} {z w_next w_prev x y : V} {mid : List V}
    (hL : IsStrictConvexPoly ν (z :: w_next :: (mid ++ [w_prev])))
    (hxnot : x ∉ w_next :: (mid ++ [w_prev])) (hynot : y ∉ w_next :: (mid ++ [w_prev]))
    (hxy : x ≠ y) (u : ℂ)
    (huprev : 0 < cross2D u (ν w_prev - ν z))
    (hunext : 0 < cross2D u (ν w_next - ν z))
    (hagree : ∀ v ∈ w_next :: (mid ++ [w_prev]), ν' v = ν v) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsStrictConvexPoly (Function.update (Function.update ν' x (ν z)) y (ν z + ε • u))
        (x :: y :: w_next :: (mid ++ [w_prev])) := by
  classical
  set tail := w_next :: (mid ++ [w_prev]) with htaildef
  set L := z :: tail with hLdef
  set L' := x :: y :: tail with hL'def
  have hlenL : L.length = mid.length + 3 := by simp [hLdef, htaildef]
  have hlenL' : L'.length = mid.length + 4 := by simp [hL'def, htaildef]
  have hndtail : tail.Nodup := (List.nodup_cons.mp hL.2.1).2
  have hndL' : L'.Nodup := by
    simp only [hL'def, List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨hxy, hxnot⟩, hynot, hndtail⟩
  have hu_all : ∀ v ∈ tail, 0 < cross2D u (ν v - ν z) := by
    intro v hv
    obtain ⟨α, β, hα, hβ, hpos, hcomb⟩ := head_cone_decomp hL hv
    rw [hcomb, cross2D_add_right, cross2D_smul_right, cross2D_smul_right]
    rcases hpos with hα' | hβ'
    · exact add_pos_of_pos_of_nonneg (mul_pos hα' hunext) (mul_nonneg hβ huprev.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hα hunext.le) (mul_pos hβ' huprev)
  let νe : ℝ → V → ℂ := fun ε ↦ Function.update (Function.update ν' x (ν z)) y (ν z + ε • u)
  have hνe_x : ∀ ε, νe ε x = ν z := fun ε ↦ by
    dsimp only [νe]; rw [Function.update_of_ne hxy, Function.update_self]
  have hνe_y : ∀ ε, νe ε y = ν z + ε • u := fun ε ↦ by
    dsimp only [νe]; rw [Function.update_self]
  have hνe_tail : ∀ ε, ∀ v ∈ tail, νe ε v = ν v := fun ε v hv ↦ by
    dsimp only [νe]
    rw [Function.update_of_ne (fun h ↦ hynot (by rwa [← h])),
      Function.update_of_ne (fun h ↦ hxnot (by rwa [← h])), hagree v hv]
  have hL'_mem_tail : ∀ (t : Fin L'.length), 2 ≤ t.val → L'[t.val] ∈ tail := by
    rintro ⟨m, hm⟩ hge2
    dsimp at hge2
    rcases m with _ | m'
    · omega
    · rcases m' with _ | m''
      · omega
      · exact List.getElem_mem _
  let mapIdx : Fin L'.length → Fin L.length := fun t ↦
    if t.val ≤ 1 then ⟨0, by omega⟩ else ⟨t.val - 1, by omega⟩
  have hνe_zero : ∀ t : Fin L'.length, νe 0 L'[t.val] = ν L[(mapIdx t).val] := by
    rintro ⟨m, hm⟩
    rcases m with _ | m'
    · have h1 : L'[0] = x := rfl
      have h0 : (mapIdx ⟨0, hm⟩).val = 0 := by dsimp only [mapIdx]; split_ifs <;> [rfl; omega]
      have h2 : L[(mapIdx ⟨0, hm⟩).val] = z := getElem_eq_of_eq _ (by omega) h0
      rw [h1, h2, hνe_x]
    · rcases m' with _ | m''
      · have h1 : L'[1] = y := rfl
        have h0 : (mapIdx ⟨1, hm⟩).val = 0 := by dsimp only [mapIdx]; split_ifs <;> [rfl; omega]
        have h2 : L[(mapIdx ⟨1, hm⟩).val] = z := getElem_eq_of_eq _ (by omega) h0
        rw [h1, h2, hνe_y, zero_smul, add_zero]
      · have hmem : L'[m'' + 2] ∈ tail := List.getElem_mem _
        rw [hνe_tail 0 _ hmem]
        have h2 : (mapIdx ⟨m'' + 2, hm⟩).val = m'' + 1 := by
          dsimp only [mapIdx]; split_ifs with hle
          · exfalso; exact absurd hle (by omega)
          · exact Nat.add_sub_cancel _ 1
        have hL'_eq : L'[m'' + 2] = L[m'' + 1]'(by omega) := rfl
        exact congrArg ν (hL'_eq.trans (getElem_eq_of_eq (by omega) _ h2.symm))
  have hcont_eval : ∀ t : Fin L'.length, Continuous (fun ε : ℝ ↦ νe ε L'[t.val]) := by
    rintro ⟨m, hm⟩
    rcases m with _ | m'
    · simp only [show L'[0] = x from rfl, hνe_x]; exact continuous_const
    · rcases m' with _ | m''
      · simp only [show L'[1] = y from rfl, hνe_y]; fun_prop
      · have hmem : L'[m'' + 2] ∈ tail := List.getElem_mem _
        simp only [hνe_tail _ _ hmem]; exact continuous_const
  let P : Finset (Fin L'.length × Fin L'.length) :=
    Finset.univ.filter fun p ↦ p.2 ≠ p.1 ∧ p.2.val ≠ (p.1.val + 1) % L'.length
  have hpair : ∀ p ∈ P,
      ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ →
        0 < cross2D
          (νe ε (L'[(p.1.val + 1) % L'.length]'(Nat.mod_lt _ (by omega))) - νe ε L'[p.1.val])
          (νe ε L'[p.2.val] - νe ε L'[p.1.val]) := by
    intro ⟨i, j⟩ hp
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨hji, hjn⟩
    have hi_lt := i.isLt
    have hj_lt := j.isLt
    by_cases hi0 : i.val = 0
    · refine ⟨1, zero_lt_one, fun ε hε _ ↦ ?_⟩
      have hL'i : L'[i.val] = x := getElem_eq_of_eq _ (by omega) hi0
      have hmod1 : (i.val + 1) % L'.length = 1 := by rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
      have hL'i1 : L'[(i.val + 1) % L'.length]'(Nat.mod_lt _ (by omega)) = y :=
        getElem_eq_of_eq _ (by omega) hmod1
      have hjge2 : 2 ≤ j.val := by
        have : j.val ≠ 0 := fun h ↦ hji (Fin.ext (by omega))
        omega
      have hjmem : L'[j.val] ∈ tail := hL'_mem_tail j hjge2
      rw [hL'i, hL'i1, hνe_x, hνe_y, hνe_tail ε _ hjmem, add_sub_cancel_left, cross2D_smul_left]
      exact mul_pos hε (hu_all _ hjmem)
    · by_cases hi1j0 : i.val = 1 ∧ j.val = 0
      · refine ⟨1, zero_lt_one, fun ε hε _ ↦ ?_⟩
        have hL'i : L'[i.val] = y := getElem_eq_of_eq _ (by omega) hi1j0.1
        have hmod2 : (i.val + 1) % L'.length = 2 := by
          rw [hi1j0.1]; exact Nat.mod_eq_of_lt (by omega)
        have hL'i1 : L'[(i.val + 1) % L'.length]'(Nat.mod_lt _ (by omega)) = w_next :=
          getElem_eq_of_eq _ (by omega) hmod2
        have hL'j : L'[j.val] = x := getElem_eq_of_eq _ (by omega) hi1j0.2
        rw [hL'i, hL'i1, hL'j, hνe_y, hνe_x, hνe_tail ε w_next (by simp [htaildef])]
        have hcalc : cross2D (ν w_next - (ν z + ε • u)) (ν z - (ν z + ε • u)) =
            ε * cross2D u (ν w_next - ν z) := by
          have h1 : ν z - (ν z + ε • u) = (-ε) • u := by rw [neg_smul]; abel
          have h2 : ν w_next - (ν z + ε • u) = (ν w_next - ν z) - ε • u := by abel
          rw [h1, h2, cross2D_sub_left, cross2D_smul_left, cross2D_smul_right, cross2D_smul_right,
            cross2D_self, mul_zero, mul_zero, sub_zero, cross2D_skew]
          ring
        rw [hcalc]
        exact mul_pos hε hunext
      · by_cases hilastj1 : i.val = L.length ∧ j.val = 1
        · refine ⟨1, zero_lt_one, fun ε hε _ ↦ ?_⟩
          have hL'i : L'[i.val] = w_prev := by
            simp [hL'def, htaildef, hilastj1.1, hlenL, List.getElem_append_right]
          have hmod0 : (i.val + 1) % L'.length = 0 := by
            rw [hilastj1.1, hlenL, hlenL']; exact Nat.mod_self _
          have hL'i1 : L'[(i.val + 1) % L'.length]'(Nat.mod_lt _ (by omega)) = x :=
            getElem_eq_of_eq _ (by omega) hmod0
          have hL'j : L'[j.val] = y := getElem_eq_of_eq _ (by omega) hilastj1.2
          rw [hL'i, hL'i1, hL'j, hνe_x, hνe_y, hνe_tail ε w_prev (by simp [htaildef])]
          have hcalc : cross2D (ν z - ν w_prev) (ν z + ε • u - ν w_prev) =
              ε * cross2D u (ν w_prev - ν z) := by
            have h1 : ν z + ε • u - ν w_prev = (ν z - ν w_prev) + ε • u := by abel
            rw [h1, cross2D_add_right, cross2D_self, zero_add, cross2D_smul_right,
              show ν z - ν w_prev = -(ν w_prev - ν z) by abel, cross2D_neg_left, cross2D_skew,
              neg_neg]
          rw [hcalc]
          exact mul_pos hε huprev
        · let i1 : Fin L'.length := ⟨(i.val + 1) % L'.length, Nat.mod_lt _ (by omega)⟩
          let f : ℝ → ℝ := fun ε ↦ cross2D (νe ε L'[i1.val] - νe ε L'[i.val])
            (νe ε L'[j.val] - νe ε L'[i.val])
          have hcont : Continuous f :=
            continuous_cross2D.comp (((hcont_eval i1).sub (hcont_eval i)).prodMk
              ((hcont_eval j).sub (hcont_eval i)))
          have hpos0 : 0 < f 0 := by
            dsimp only [f]
            rw [hνe_zero i1, hνe_zero i, hνe_zero j]
            obtain ⟨hi1_map, hne1, hne2⟩ :=
              split_mapIdx_spec (m := L.length) (by omega) (by omega) hji hjn hi0 hi1j0 hilastj1
            have hcr := hL.2.2 (mapIdx i) (mapIdx j) hne1 hne2
            have heq : L[(mapIdx i1).val] =
                L[((mapIdx i).val + 1) % L.length]'(Nat.mod_lt _ (by omega)) :=
              getElem_eq_of_eq _ _ hi1_map
            rwa [heq]
          obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
            ((isOpen_lt continuous_const hcont).mem_nhds hpos0)
          exact ⟨δ, hδ, fun ε hε0 hεδ ↦ hball (by
            simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε0] using hεδ)⟩
  choose δ hδpos hδprop using hpair
  have hPne : P.attach.Nonempty := nonadjPairs_nonempty (by omega)
  let ε₀ : ℝ := P.attach.inf' hPne (fun p ↦ δ p.val p.property)
  refine ⟨ε₀, ?_, fun ε hε0 hε ↦ ⟨by omega, hndL', fun i j hji hjn ↦ ?_⟩⟩
  · dsimp only [ε₀]; rw [Finset.lt_inf'_iff]; intro p _; exact hδpos p.val p.property
  · have hmem : (i, j) ∈ P := by simp [P, hji, hjn]
    have hle : ε₀ ≤ δ (i, j) hmem := Finset.inf'_le _ (Finset.mem_attach _ ⟨(i, j), hmem⟩)
    exact hδprop (i, j) hmem ε hε0 (lt_of_lt_of_le hε hle)

/-- Expanding the head vertex `z` of a strictly convex polygon `z :: w_next :: (mid ++ [w_prev])`
into `[y, x]` with `ν' x = ν z` and `ν' y = ν z + ε • u`, under the cone conditions
`0 < cross2D (ν w_prev - ν z) u` and `0 < cross2D (ν w_next - ν z) u`. -/
lemma IsStrictConvexPoly.eventually_split_head_yx [DecidableEq V]
    {ν ν' : V → ℂ} {z w_next w_prev x y : V} {mid : List V}
    (hL : IsStrictConvexPoly ν (z :: w_next :: (mid ++ [w_prev])))
    (hxnot : x ∉ w_next :: (mid ++ [w_prev])) (hynot : y ∉ w_next :: (mid ++ [w_prev]))
    (hxy : x ≠ y) (u : ℂ)
    (huprev : 0 < cross2D (ν w_prev - ν z) u)
    (hunext : 0 < cross2D (ν w_next - ν z) u)
    (hagree : ∀ v ∈ w_next :: (mid ++ [w_prev]), ν' v = ν v) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsStrictConvexPoly (Function.update (Function.update ν' x (ν z)) y (ν z + ε • u))
        (y :: x :: w_next :: (mid ++ [w_prev])) := by
  classical
  set tail := w_next :: (mid ++ [w_prev]) with htaildef
  set L := z :: tail with hLdef
  set L' := y :: x :: tail with hL'def
  have hlenL : L.length = mid.length + 3 := by simp [hLdef, htaildef]
  have hlenL' : L'.length = mid.length + 4 := by simp [hL'def, htaildef]
  have hndtail : tail.Nodup := (List.nodup_cons.mp hL.2.1).2
  have hndL' : L'.Nodup := by
    simp only [hL'def, List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨hxy.symm, hynot⟩, hxnot, hndtail⟩
  have hu_all : ∀ v ∈ tail, 0 < cross2D (ν v - ν z) u := by
    intro v hv
    obtain ⟨α, β, hα, hβ, hpos, hcomb⟩ := head_cone_decomp hL hv
    rw [hcomb, cross2D_add_left, cross2D_smul_left, cross2D_smul_left]
    rcases hpos with hα' | hβ'
    · exact add_pos_of_pos_of_nonneg (mul_pos hα' hunext) (mul_nonneg hβ huprev.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hα hunext.le) (mul_pos hβ' huprev)
  let νe : ℝ → V → ℂ := fun ε ↦ Function.update (Function.update ν' x (ν z)) y (ν z + ε • u)
  have hνe_x : ∀ ε, νe ε x = ν z := fun ε ↦ by
    dsimp only [νe]; rw [Function.update_of_ne hxy, Function.update_self]
  have hνe_y : ∀ ε, νe ε y = ν z + ε • u := fun ε ↦ by
    dsimp only [νe]; rw [Function.update_self]
  have hνe_tail : ∀ ε, ∀ v ∈ tail, νe ε v = ν v := fun ε v hv ↦ by
    dsimp only [νe]
    rw [Function.update_of_ne (fun h ↦ hynot (by rwa [← h])),
      Function.update_of_ne (fun h ↦ hxnot (by rwa [← h])), hagree v hv]
  have hL'_mem_tail : ∀ (t : Fin L'.length), 2 ≤ t.val → L'[t.val] ∈ tail := by
    rintro ⟨m, hm⟩ hge2
    dsimp at hge2
    rcases m with _ | m'
    · omega
    · rcases m' with _ | m''
      · omega
      · exact List.getElem_mem _
  let mapIdx : Fin L'.length → Fin L.length := fun t ↦
    if t.val ≤ 1 then ⟨0, by omega⟩ else ⟨t.val - 1, by omega⟩
  have hνe_zero : ∀ t : Fin L'.length, νe 0 L'[t.val] = ν L[(mapIdx t).val] := by
    rintro ⟨m, hm⟩
    rcases m with _ | m'
    · have h1 : L'[0] = y := rfl
      have h0 : (mapIdx ⟨0, hm⟩).val = 0 := by dsimp only [mapIdx]; split_ifs <;> [rfl; omega]
      have h2 : L[(mapIdx ⟨0, hm⟩).val] = z := getElem_eq_of_eq _ (by omega) h0
      rw [h1, h2, hνe_y, zero_smul, add_zero]
    · rcases m' with _ | m''
      · have h1 : L'[1] = x := rfl
        have h0 : (mapIdx ⟨1, hm⟩).val = 0 := by dsimp only [mapIdx]; split_ifs <;> [rfl; omega]
        have h2 : L[(mapIdx ⟨1, hm⟩).val] = z := getElem_eq_of_eq _ (by omega) h0
        rw [h1, h2, hνe_x]
      · have hmem : L'[m'' + 2] ∈ tail := List.getElem_mem _
        rw [hνe_tail 0 _ hmem]
        have h2 : (mapIdx ⟨m'' + 2, hm⟩).val = m'' + 1 := by
          dsimp only [mapIdx]; split_ifs with hle
          · exfalso; exact absurd hle (by omega)
          · exact Nat.add_sub_cancel _ 1
        have hL'_eq : L'[m'' + 2] = L[m'' + 1]'(by omega) := rfl
        exact congrArg ν (hL'_eq.trans (getElem_eq_of_eq (by omega) _ h2.symm))
  have hcont_eval : ∀ t : Fin L'.length, Continuous (fun ε : ℝ ↦ νe ε L'[t.val]) := by
    rintro ⟨m, hm⟩
    rcases m with _ | m'
    · simp only [show L'[0] = y from rfl, hνe_y]; fun_prop
    · rcases m' with _ | m''
      · simp only [show L'[1] = x from rfl, hνe_x]; exact continuous_const
      · have hmem : L'[m'' + 2] ∈ tail := List.getElem_mem _
        simp only [hνe_tail _ _ hmem]; exact continuous_const
  let P : Finset (Fin L'.length × Fin L'.length) :=
    Finset.univ.filter fun p ↦ p.2 ≠ p.1 ∧ p.2.val ≠ (p.1.val + 1) % L'.length
  have hpair : ∀ p ∈ P,
      ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ →
        0 < cross2D
          (νe ε (L'[(p.1.val + 1) % L'.length]'(Nat.mod_lt _ (by omega))) - νe ε L'[p.1.val])
          (νe ε L'[p.2.val] - νe ε L'[p.1.val]) := by
    intro ⟨i, j⟩ hp
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨hji, hjn⟩
    have hi_lt := i.isLt
    have hj_lt := j.isLt
    by_cases hi0 : i.val = 0
    · refine ⟨1, zero_lt_one, fun ε hε _ ↦ ?_⟩
      have hL'i : L'[i.val] = y := getElem_eq_of_eq _ (by omega) hi0
      have hmod1 : (i.val + 1) % L'.length = 1 := by rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
      have hL'i1 : L'[(i.val + 1) % L'.length]'(Nat.mod_lt _ (by omega)) = x :=
        getElem_eq_of_eq _ (by omega) hmod1
      have hjge2 : 2 ≤ j.val := by
        have : j.val ≠ 0 := fun h ↦ hji (Fin.ext (by omega))
        omega
      have hjmem : L'[j.val] ∈ tail := hL'_mem_tail j hjge2
      rw [hL'i, hL'i1, hνe_y, hνe_x, hνe_tail ε _ hjmem]
      have hcalc : cross2D (ν z - (ν z + ε • u)) (ν L'[j.val] - (ν z + ε • u)) =
          ε * cross2D (ν L'[j.val] - ν z) u := by
        have h1 : ν z - (ν z + ε • u) = (-ε) • u := by rw [neg_smul]; abel
        have h2 : ν L'[j.val] - (ν z + ε • u) = (ν L'[j.val] - ν z) - ε • u := by abel
        rw [h1, h2, cross2D_sub_right, cross2D_smul_left, cross2D_smul_left, cross2D_smul_right,
          cross2D_self, mul_zero, mul_zero, sub_zero, cross2D_skew]
        ring
      rw [hcalc]
      exact mul_pos hε (hu_all _ hjmem)
    · by_cases hi1j0 : i.val = 1 ∧ j.val = 0
      · refine ⟨1, zero_lt_one, fun ε hε _ ↦ ?_⟩
        have hL'i : L'[i.val] = x := getElem_eq_of_eq _ (by omega) hi1j0.1
        have hmod2 : (i.val + 1) % L'.length = 2 := by
          rw [hi1j0.1]; exact Nat.mod_eq_of_lt (by omega)
        have hL'i1 : L'[(i.val + 1) % L'.length]'(Nat.mod_lt _ (by omega)) = w_next :=
          getElem_eq_of_eq _ (by omega) hmod2
        have hL'j : L'[j.val] = y := getElem_eq_of_eq _ (by omega) hi1j0.2
        rw [hL'i, hL'i1, hL'j, hνe_x, hνe_y, hνe_tail ε w_next (by simp [htaildef]),
          add_sub_cancel_left, cross2D_smul_right]
        exact mul_pos hε hunext
      · by_cases hilastj1 : i.val = L.length ∧ j.val = 1
        · refine ⟨1, zero_lt_one, fun ε hε _ ↦ ?_⟩
          have hL'i : L'[i.val] = w_prev := by
            simp [hL'def, htaildef, hilastj1.1, hlenL, List.getElem_append_right]
          have hmod0 : (i.val + 1) % L'.length = 0 := by
            rw [hilastj1.1, hlenL, hlenL']; exact Nat.mod_self _
          have hL'i1 : L'[(i.val + 1) % L'.length]'(Nat.mod_lt _ (by omega)) = y :=
            getElem_eq_of_eq _ (by omega) hmod0
          have hL'j : L'[j.val] = x := getElem_eq_of_eq _ (by omega) hilastj1.2
          rw [hL'i, hL'i1, hL'j, hνe_x, hνe_y, hνe_tail ε w_prev (by simp [htaildef])]
          have hcalc : cross2D (ν z + ε • u - ν w_prev) (ν z - ν w_prev) =
              ε * cross2D (ν w_prev - ν z) u := by
            have h1 : ν z + ε • u - ν w_prev = (ν z - ν w_prev) + ε • u := by abel
            rw [h1, cross2D_add_left, cross2D_self, zero_add, cross2D_smul_left,
              show ν z - ν w_prev = -(ν w_prev - ν z) by abel, cross2D_neg_right, cross2D_skew,
              neg_neg]
          rw [hcalc]
          exact mul_pos hε huprev
        · let i1 : Fin L'.length := ⟨(i.val + 1) % L'.length, Nat.mod_lt _ (by omega)⟩
          let f : ℝ → ℝ := fun ε ↦ cross2D (νe ε L'[i1.val] - νe ε L'[i.val])
            (νe ε L'[j.val] - νe ε L'[i.val])
          have hcont : Continuous f :=
            continuous_cross2D.comp (((hcont_eval i1).sub (hcont_eval i)).prodMk
              ((hcont_eval j).sub (hcont_eval i)))
          have hpos0 : 0 < f 0 := by
            dsimp only [f]
            rw [hνe_zero i1, hνe_zero i, hνe_zero j]
            obtain ⟨hi1_map, hne1, hne2⟩ :=
              split_mapIdx_spec (m := L.length) (by omega) (by omega) hji hjn hi0 hi1j0 hilastj1
            have hcr := hL.2.2 (mapIdx i) (mapIdx j) hne1 hne2
            have heq : L[(mapIdx i1).val] =
                L[((mapIdx i).val + 1) % L.length]'(Nat.mod_lt _ (by omega)) :=
              getElem_eq_of_eq _ _ hi1_map
            rwa [heq]
          obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
            ((isOpen_lt continuous_const hcont).mem_nhds hpos0)
          exact ⟨δ, hδ, fun ε hε0 hεδ ↦ hball (by
            simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε0] using hεδ)⟩
  choose δ hδpos hδprop using hpair
  have hPne : P.attach.Nonempty := nonadjPairs_nonempty (by omega)
  let ε₀ : ℝ := P.attach.inf' hPne (fun p ↦ δ p.val p.property)
  refine ⟨ε₀, ?_, fun ε hε0 hε ↦ ⟨by omega, hndL', fun i j hji hjn ↦ ?_⟩⟩
  · dsimp only [ε₀]; rw [Finset.lt_inf'_iff]; intro p _; exact hδpos p.val p.property
  · have hmem : (i, j) ∈ P := by simp [P, hji, hjn]
    have hle : ε₀ ≤ δ (i, j) hmem := Finset.inf'_le _ (Finset.mem_attach _ ⟨(i, j), hmem⟩)
    exact hδprop (i, j) hmem ε hε0 (lt_of_lt_of_le hε hle)

end StrictConvexPoly

end SimpleGraph
