module

public import Mathlib.Data.Sym.Sym2
public import PaperLib.Geometry.Euclidean.DiskUnionEuler

import PaperLib.Geometry.Euclidean.AnnulusTrilateration
import Mathlib.Data.Finset.Sort
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Strict Delaunay Edges, Half-Plane Angular Packing, and the Planar Edge Bound

Unconditional (under standard Lean axioms) planar Delaunay graph theory extending
`PaperLib.Geometry.Euclidean.DiskUnionEuler`:

1. **Strict empty-circle Delaunay edges** (`IsDelaunayEdge`, `delaunayEdges`): two sites
   `u, v ∈ ω` form a strict Delaunay edge if `u ≠ v` and there exists a positive-radius empty
   ball `B(p, R)` whose boundary sphere contains `u, v` and no other site of `ω`. This excludes
   diagonals of cocircular polygons cleanly.
2. **Half-plane angular packing** (`sum_angle_le_pi_of_disjoint_triangles_halfplane`,
   `card_add_card_le_two_mul_of_disjoint_triangles`): point reflection across a boundary vertex
   reduces half-plane packing to `sum_angle_le_two_pi_of_disjoint_triangles`, giving
   `Fintype.card ι + H.card ≤ 2 * ω.card` whenever every `v ∈ H ⊆ ω` admits a supporting
   half-plane containing `ω`.
3. **Planar Delaunay edge bound** (`card_delaunayEdges_le_three_mul`): for every finite planar
   point set `ω ⊂ ℝ²`, `(delaunayEdges ω).card ≤ 3 * ω.card`.

## Main declarations

* `IsDelaunayEdge`, `isDelaunayEdge_def`, `isDelaunayEdge_iff`, `IsDelaunayEdge.symm`,
  `IsDelaunayEdge.isEmptyCircle`, `delaunayEdges`, `delaunayEdges_def`, `mem_delaunayEdges`,
  `mk_mem_delaunayEdges_iff`, `delaunayEdges_empty`, `delaunayEdges_singleton`
* `sum_angle_le_pi_of_disjoint_triangles_halfplane`,
  `card_add_card_le_two_mul_of_disjoint_triangles`, `card_delaunayEdges_le_three_mul`
* `exists_isDelaunayEdge_and_not_isDelaunayEdge`, `not_isDelaunayEdge_fourDiskRing_diag`
-/

public section

open EuclideanGeometry
open scoped Real InnerProductSpace

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private lemma r2_inner_eq (u v : R2) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two, mul_comm]

private lemma r2_norm_sq (u : R2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, r2_inner_eq]; ring

private lemma r2_dist_sq (x y : R2) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, r2_norm_sq]; simp

private lemma r2_ext {x y : R2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

private lemma collinear_smul_of_cross_zero {d w : R2} (hd : d ≠ 0) (hc : planarCross d w = 0) :
    w = (inner ℝ w d / ‖d‖ ^ 2) • d := by
  have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
  have hp : planarCross d (w - (inner ℝ w d / ‖d‖ ^ 2) • d) = 0 := by
    rw [planarCross_sub_right, planarCross_smul_right, planarCross_self, mul_zero, sub_zero, hc]
  have hi : inner ℝ (w - (inner ℝ w d / ‖d‖ ^ 2) • d) d = 0 := by
    rw [inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hd_pos.ne', sub_self]
  have hlag := planarCross_sq_add_inner_sq d (w - (inner ℝ w d / ‖d‖ ^ 2) • d)
  rw [hp, real_inner_comm, hi, zero_pow two_ne_zero, add_zero] at hlag
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hlag.symm).resolve_left hd_pos.ne')))

/-! ### Section 1: Strict Empty-Circle Delaunay Edges -/

section DelaunayEdges

variable {X : Type*} [PseudoMetricSpace X]

/-- Two sites `u, v ∈ ω` form a strict empty-circle (strong) Delaunay edge if `u ≠ v` and there
exists a positive-radius empty ball `B(p, R)` whose boundary sphere contains `u, v` and no other
site of `ω`. -/
def IsDelaunayEdge (ω : Finset X) (u v : X) : Prop :=
  u ∈ ω ∧ v ∈ ω ∧ u ≠ v ∧
    ∃ (p : X) (R : ℝ), 0 < R ∧ dist p u = R ∧ dist p v = R ∧
      ∀ w ∈ ω, w ≠ u → w ≠ v → R < dist p w

/-- Definitional unfolding of `IsDelaunayEdge`. -/
theorem isDelaunayEdge_def (ω : Finset X) (u v : X) :
    IsDelaunayEdge ω u v ↔
      u ∈ ω ∧ v ∈ ω ∧ u ≠ v ∧
        ∃ (p : X) (R : ℝ), 0 < R ∧ dist p u = R ∧ dist p v = R ∧
          ∀ w ∈ ω, w ≠ u → w ≠ v → R < dist p w := Iff.rfl

@[simp, grind =] theorem isDelaunayEdge_iff {ω : Finset X} {u v : X} :
    IsDelaunayEdge ω u v ↔
      u ∈ ω ∧ v ∈ ω ∧ u ≠ v ∧
        ∃ (p : X) (R : ℝ), 0 < R ∧ dist p u = R ∧ dist p v = R ∧
          ∀ w ∈ ω, w ≠ u → w ≠ v → R < dist p w := Iff.rfl

/-- Symmetry of `IsDelaunayEdge`. -/
theorem IsDelaunayEdge.symm {ω : Finset X} {u v : X} (h : IsDelaunayEdge ω u v) :
    IsDelaunayEdge ω v u :=
  let ⟨hu, hv, hne, p, R, hR, hdu, hdv, hstr⟩ := h
  ⟨hv, hu, hne.symm, p, R, hR, hdv, hdu, fun w hw h1 h2 ↦ hstr w hw h2 h1⟩

/-- Any witnessing circle of `IsDelaunayEdge` is an empty circle (`IsEmptyCircle`). -/
theorem IsDelaunayEdge.isEmptyCircle {ω : Finset X} {u v p : X} {R : ℝ}
    (hdu : dist p u = R) (hdv : dist p v = R)
    (hstr : ∀ w ∈ ω, w ≠ u → w ≠ v → R < dist p w) : IsEmptyCircle ω p R :=
  isEmptyCircle_iff.mpr fun w hw ↦ by
    by_cases hwu : w = u; · rw [hwu, hdu]
    by_cases hwv : w = v; · rw [hwv, hdv]
    exact (hstr w hw hwu hwv).le

/-- The finite set of unordered strict empty-circle Delaunay edges of `ω` in `Sym2 X`. -/
noncomputable def delaunayEdges (ω : Finset X) : Finset (Sym2 X) := by
  classical
  exact ((ω ×ˢ ω).image (fun p ↦ s(p.1, p.2))).filter
    (Sym2.lift ⟨fun u v ↦ IsDelaunayEdge ω u v,
      fun _ _ ↦ propext ⟨IsDelaunayEdge.symm, IsDelaunayEdge.symm⟩⟩)

/-- Definitional unfolding of `delaunayEdges`. -/
theorem delaunayEdges_def (ω : Finset X) :
    ∀ e : Sym2 X, e ∈ delaunayEdges ω ↔ ∃ u v, e = s(u, v) ∧ IsDelaunayEdge ω u v := by
  classical
  intro e
  simp only [delaunayEdges, Finset.mem_filter, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨⟨⟨u, v⟩, -, rfl⟩, hd⟩
    exact ⟨u, v, rfl, hd⟩
  · rintro ⟨u, v, rfl, hd⟩
    exact ⟨⟨(u, v), ⟨hd.1, hd.2.1⟩, rfl⟩, hd⟩

/-- Membership characterization of `delaunayEdges`. -/
theorem mem_delaunayEdges {ω : Finset X} {e : Sym2 X} :
    e ∈ delaunayEdges ω ↔ ∃ u v, e = s(u, v) ∧ IsDelaunayEdge ω u v := delaunayEdges_def ω e

@[simp, grind =] theorem mk_mem_delaunayEdges_iff {ω : Finset X} {u v : X} :
    s(u, v) ∈ delaunayEdges ω ↔ IsDelaunayEdge ω u v := by
  rw [mem_delaunayEdges]
  refine ⟨fun ⟨a, b, hab, h⟩ ↦ ?_, fun h ↦ ⟨u, v, rfl, h⟩⟩
  rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact h.symm

@[simp] theorem delaunayEdges_empty : delaunayEdges (∅ : Finset X) = ∅ := by
  ext e; simp [mem_delaunayEdges]

@[simp] theorem delaunayEdges_singleton (x : X) : delaunayEdges ({x} : Finset X) = ∅ := by
  ext e; simp only [mem_delaunayEdges, Finset.notMem_empty, iff_false, not_exists, not_and]
  rintro u v rfl ⟨hu, hv, hne, -⟩
  exact hne ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm)

end DelaunayEdges

/-! ### Section 2: Half-Plane Angular Packing and Disjoint-Triangle Bound -/

section HalfPlanePacking

private lemma inner_lt_zero_of_mem_interior_convexHull_halfplane {S : Set R2} {v n z : R2}
    (hn : n ≠ 0) (hsub : ∀ x ∈ S, inner ℝ (x - v) n ≤ 0)
    (hz : z ∈ interior (convexHull ℝ S)) : inner ℝ (z - v) n < 0 := by
  have hconv : Convex ℝ {p : R2 | inner ℝ (p - v) n ≤ 0} := fun x hx y hy a b ha hb hab ↦ by
    change inner ℝ (x - v) n ≤ 0 at hx; change inner ℝ (y - v) n ≤ 0 at hy
    change inner ℝ (a • x + b • y - v) n ≤ 0
    rw [show a • x + b • y - v = a • (x - v) + b • (y - v) by
      rw [show a • x + b • y - v = a • x + b • y - (a + b) • v by rw [hab, one_smul],
        add_smul, smul_sub, smul_sub]; abel, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]; nlinarith
  rcases Metric.isOpen_iff.mp isOpen_interior z hz with ⟨ε, hε, hball⟩
  have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn
  let t : ℝ := ε / (2 * ‖n‖)
  have ht_pos : 0 < t := div_pos hε (by positivity)
  have hmem : z + t • n ∈ Metric.ball z ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le,
      show t * ‖n‖ = ε / 2 by dsimp only [t]; field_simp [hn_pos.ne']]; linarith
  have hle : inner ℝ (z + t • n - v) n ≤ 0 :=
    convexHull_min (fun x hx ↦ hsub x hx) hconv (interior_subset (hball hmem))
  rw [show z + t • n - v = (z - v) + t • n by abel, inner_add_left, inner_smul_left,
    conj_trivial, real_inner_self_eq_norm_sq] at hle
  linarith [mul_pos ht_pos (sq_pos_of_pos hn_pos)]

private lemma mem_interior_convexHull_pointRefl {v p q z : R2}
    (hz : z ∈ interior (convexHull ℝ ({v, (2 : ℝ) • v - p, (2 : ℝ) • v - q} : Set R2))) :
    (2 : ℝ) • v - z ∈ interior (convexHull ℝ ({v, p, q} : Set R2)) := by
  let refl : R2 → R2 := fun x ↦ (2 : ℝ) • v - x
  have hinv : ∀ x : R2, refl (refl x) = x := fun x ↦ by
    ext i; simp only [refl, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hfix : refl v = v := by
    ext i; simp only [refl, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hmap : ∀ u ∈ ({v, refl p, refl q} : Set R2), refl u ∈ ({v, p, q} : Set R2) := by
    rintro u (rfl | rfl | rfl)
    · exact Or.inl hfix
    · exact Or.inr (Or.inl (hinv p))
    · exact Or.inr (Or.inr (hinv q))
  have hconv : Convex ℝ (refl ⁻¹' convexHull ℝ ({v, p, q} : Set R2)) :=
    fun a ha b hb s t hs ht hst ↦ by
      change refl (s • a + t • b) ∈ convexHull ℝ ({v, p, q} : Set R2)
      rw [show refl (s • a + t • b) = s • refl a + t • refl b by
        ext i; simp only [refl, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination 2 * v i * hst.symm]
      exact (convex_convexHull ℝ _) ha hb hs ht hst
  have hsub : refl ⁻¹' interior (convexHull ℝ ({v, refl p, refl q} : Set R2)) ⊆
      convexHull ℝ ({v, p, q} : Set R2) := fun x hx ↦ by
    have hmem : refl x ∈ refl ⁻¹' convexHull ℝ ({v, p, q} : Set R2) :=
      convexHull_min (s := ({v, refl p, refl q} : Set R2))
        (fun u hu ↦ show refl u ∈ convexHull ℝ ({v, p, q} : Set R2) from
          subset_convexHull ℝ _ (hmap u hu))
        hconv (interior_subset hx : refl x ∈ convexHull ℝ ({v, refl p, refl q} : Set R2))
    change refl (refl x) ∈ convexHull ℝ ({v, p, q} : Set R2) at hmem
    rwa [hinv x] at hmem
  exact interior_maximal hsub (isOpen_interior.preimage (continuous_const.sub continuous_id))
    (show refl (refl z) ∈ interior (convexHull ℝ ({v, refl p, refl q} : Set R2)) by rwa [hinv z])

/-- **Half-Plane Angular Packing Lemma**: around `v ∈ ℝ²` with nonzero outward normal `n`,
pairwise disjoint open interiors of non-degenerate triangles `(v, p i, q i)` in the closed
half-plane `{x | inner ℝ (x - v) n ≤ 0}` have total angle at `v` at most `π`. -/
theorem sum_angle_le_pi_of_disjoint_triangles_halfplane {ι : Type*} [Fintype ι]
    (v n : EuclideanSpace ℝ (Fin 2)) (hn : n ≠ 0) (p q : ι → EuclideanSpace ℝ (Fin 2))
    (hp : ∀ i, inner ℝ (p i - v) n ≤ 0) (hq : ∀ i, inner ℝ (q i - v) n ≤ 0)
    (hind : ∀ i, AffineIndependent ℝ ![v, p i, q i])
    (hdisj : Pairwise fun i j ↦ Disjoint
      (interior (convexHull ℝ ({v, p i, q i} : Set (EuclideanSpace ℝ (Fin 2)))))
      (interior (convexHull ℝ ({v, p j, q j} : Set (EuclideanSpace ℝ (Fin 2)))))) :
    ∑ i : ι, angle (p i) v (q i) ≤ π := by
  let p' : ι ⊕ ι → R2 := Sum.elim p (fun i ↦ (2 : ℝ) • v - p i)
  let q' : ι ⊕ ι → R2 := Sum.elim q (fun i ↦ (2 : ℝ) • v - q i)
  have hneg : ∀ a : R2, (2 : ℝ) • v - a - v = -(a - v) := fun a ↦ by
    ext k; simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hind' : ∀ s : ι ⊕ ι, AffineIndependent ℝ ![v, p' s, q' s] := by
    rintro (i | i)
    · exact hind i
    · refine (planarCross_ne_zero_iff_affineIndependent v _ _).mp ?_
      dsimp only [p', q', Sum.elim_inr]; rw [hneg (p i), hneg (q i),
        show planarCross (-(p i - v)) (-(q i - v)) = planarCross (p i - v) (q i - v) by
          simp only [planarCross_def, PiLp.neg_apply]; ring]
      exact (planarCross_ne_zero_iff_affineIndependent v (p i) (q i)).mpr (hind i)
  have hhalf : ∀ (i : ι) {z : R2},
      z ∈ interior (convexHull ℝ ({v, p i, q i} : Set R2)) → inner ℝ (z - v) n < 0 := fun i z hz ↦
    inner_lt_zero_of_mem_interior_convexHull_halfplane hn (by
      rintro x (rfl | rfl | rfl); · simp
      · exact hp i
      · exact hq i) hz
  have hdisj' : Pairwise fun s₁ s₂ : ι ⊕ ι ↦ Disjoint
      (interior (convexHull ℝ ({v, p' s₁, q' s₁} : Set R2)))
      (interior (convexHull ℝ ({v, p' s₂, q' s₂} : Set R2))) := by
    rintro (i | i) (j | j) hne
    · exact hdisj fun h ↦ hne (congrArg Sum.inl h)
    · rw [Set.disjoint_left]; intro z h1 h2
      have h' := hhalf j (mem_interior_convexHull_pointRefl h2)
      rw [hneg z, inner_neg_left] at h'; linarith [hhalf i h1]
    · rw [Set.disjoint_left]; intro z h1 h2
      have h' := hhalf i (mem_interior_convexHull_pointRefl h1)
      rw [hneg z, inner_neg_left] at h'; linarith [hhalf j h2]
    · rw [Set.disjoint_left]; intro z h1 h2
      exact Set.disjoint_left.mp (hdisj fun h ↦ hne (congrArg Sum.inr h))
        (mem_interior_convexHull_pointRefl h1) (mem_interior_convexHull_pointRefl h2)
  have hsum := sum_angle_le_two_pi_of_disjoint_triangles v p' q' hind' hdisj'
  rw [Fintype.sum_sum_type] at hsum
  have hright : ∑ i : ι, angle (p' (Sum.inr i)) v (q' (Sum.inr i)) =
      ∑ i : ι, angle (p i) v (q i) := Finset.sum_congr rfl fun i _ ↦ by
    dsimp only [p', q', Sum.elim_inr]
    rw [EuclideanGeometry.angle, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
      vsub_eq_sub, vsub_eq_sub, hneg (p i), hneg (q i), InnerProductGeometry.angle_neg_neg]
  change ∑ i : ι, angle (p i) v (q i) + ∑ i : ι, angle (p' (Sum.inr i)) v (q' (Sum.inr i)) ≤ 2 * π
    at hsum
  rw [hright] at hsum; linarith

private lemma affineIndependent_rotate_left {v p q : R2}
    (h : AffineIndependent ℝ ![v, p, q]) : AffineIndependent ℝ ![p, q, v] :=
  (planarCross_ne_zero_iff_affineIndependent p q v).mp (by
    rw [show planarCross (q - p) (v - p) = planarCross (p - v) (q - v) by
      simp only [planarCross_def, PiLp.sub_apply]; ring]
    exact (planarCross_ne_zero_iff_affineIndependent v p q).mpr h)

/-- **Boundary-Sharpened Disjoint-Triangle Cardinality Bound**: if `H ⊆ ω` is a subset of boundary
vertices each admitting a supporting half-plane containing `ω`, then any finite family `ι` of
non-degenerate planar triangles with vertices in `ω` and pairwise disjoint open interiors satisfies
`Fintype.card ι + H.card ≤ 2 * ω.card`. -/
theorem card_add_card_le_two_mul_of_disjoint_triangles {ι : Type*} [Fintype ι]
    {ω H : Finset (EuclideanSpace ℝ (Fin 2))} (hH : H ⊆ ω)
    (hsupp : ∀ v ∈ H, ∃ n : EuclideanSpace ℝ (Fin 2), n ≠ 0 ∧ ∀ x ∈ ω, inner ℝ (x - v) n ≤ 0)
    (a b c : ι → EuclideanSpace ℝ (Fin 2))
    (ha : ∀ i, a i ∈ ω) (hb : ∀ i, b i ∈ ω) (hc : ∀ i, c i ∈ ω)
    (hind : ∀ i, AffineIndependent ℝ ![a i, b i, c i])
    (hdisj : Pairwise fun i j ↦ Disjoint
      (interior (convexHull ℝ ({a i, b i, c i} : Set (EuclideanSpace ℝ (Fin 2)))))
      (interior (convexHull ℝ ({a j, b j, c j} : Set (EuclideanSpace ℝ (Fin 2)))))) :
    Fintype.card ι + H.card ≤ 2 * ω.card := by
  classical
  let vert : ι × Fin 3 → R2 := fun ⟨i, k⟩ ↦ ![a i, b i, c i] k
  let leftN : ι × Fin 3 → R2 := fun ⟨i, k⟩ ↦ match k with | 0 => b i | 1 => c i | 2 => a i
  let rightN : ι × Fin 3 → R2 := fun ⟨i, k⟩ ↦ match k with | 0 => c i | 1 => a i | 2 => b i
  have hset_eq : ∀ ik : ι × Fin 3,
      ({vert ik, leftN ik, rightN ik} : Set R2) = {a ik.1, b ik.1, c ik.1} := by
    rintro ⟨i, k⟩; fin_cases k <;> ext x <;> simp [vert, leftN, rightN, or_comm, or_left_comm]
  have hind_k : ∀ ik : ι × Fin 3, AffineIndependent ℝ ![vert ik, leftN ik, rightN ik] := by
    rintro ⟨i, k⟩; fin_cases k
    · simpa [vert, leftN, rightN] using hind i
    · simpa [vert, leftN, rightN] using affineIndependent_rotate_left (hind i)
    · simpa [vert, leftN, rightN] using
        affineIndependent_rotate_left (affineIndependent_rotate_left (hind i))
  have hsum_tri : ∀ i : ι,
      ∑ k : Fin 3, angle (leftN (i, k)) (vert (i, k)) (rightN (i, k)) = π := fun i ↦ by
    rw [Fin.sum_univ_three]
    have hba : b i ≠ a i := fun heq ↦
      (by decide : (1 : Fin 3) ≠ 0) ((hind i).injective (by simpa using heq))
    have hpi := angle_add_angle_add_angle_eq_pi (c i) hba
    dsimp only [vert, leftN, rightN]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    linarith [angle_comm (c i) (b i) (a i), angle_comm (b i) (a i) (c i),
      angle_comm (a i) (c i) (b i)]
  have hdisj_fiber : ∀ (v : R2), Pairwise fun x y :
      {ik : ι × Fin 3 // ik ∈ Finset.univ.filter (fun ik : ι × Fin 3 ↦ vert ik = v)} ↦
      Disjoint (interior (convexHull ℝ ({v, leftN x.val, rightN x.val} : Set R2)))
        (interior (convexHull ℝ ({v, leftN y.val, rightN y.val} : Set R2))) := fun v x y hxy ↦ by
    dsimp only
    have hvx : vert x.val = v := (Finset.mem_filter.mp x.property).2
    have hvy : vert y.val = v := (Finset.mem_filter.mp y.property).2
    have hfst : x.val.1 ≠ y.val.1 := fun hsame ↦ hxy (Subtype.ext (Prod.ext hsame (by
      apply (hind x.val.1).injective
      have heq := hvx.trans hvy.symm; dsimp only [vert] at heq; simpa [hsame] using heq)))
    have hx_eq : ({v, leftN x.val, rightN x.val} : Set R2) = {a x.val.1, b x.val.1, c x.val.1} := by
      have := hset_eq x.val; rwa [hvx] at this
    have hy_eq : ({v, leftN y.val, rightN y.val} : Set R2) = {a y.val.1, b y.val.1, c y.val.1} := by
      have := hset_eq y.val; rwa [hvy] at this
    rw [hx_eq, hy_eq]; exact hdisj hfst
  have hfiber_le : ∀ v ∈ ω, ∑ ik ∈ Finset.univ.filter (fun ik : ι × Fin 3 ↦ vert ik = v),
      angle (leftN ik) (vert ik) (rightN ik) ≤ if v ∈ H then π else 2 * π := fun v _ ↦ by
    let F := Finset.univ.filter (fun ik : ι × Fin 3 ↦ vert ik = v)
    rw [← Finset.sum_coe_sort F, show ∑ ik : F, angle (leftN ik.val) (vert ik.val) (rightN ik.val) =
        ∑ ik : F, angle (leftN ik.val) v (rightN ik.val) from
      Finset.sum_congr rfl fun ik _ ↦ by rw [(Finset.mem_filter.mp ik.property).2]]
    split_ifs with hvH
    · rcases hsupp v hvH with ⟨n, hn, hle⟩
      exact sum_angle_le_pi_of_disjoint_triangles_halfplane v n hn
        (fun ik : F ↦ leftN ik.val) (fun ik : F ↦ rightN ik.val)
        (fun ik ↦ hle _ (by
          rcases ik.val with ⟨i, k⟩; fin_cases k <;> [exact hb i; exact hc i; exact ha i]))
        (fun ik ↦ hle _ (by
          rcases ik.val with ⟨i, k⟩; fin_cases k <;> [exact hc i; exact ha i; exact hb i]))
        (fun ik ↦ (Finset.mem_filter.mp ik.property).2 ▸ hind_k ik.val) (hdisj_fiber v)
    · exact sum_angle_le_two_pi_of_disjoint_triangles v
        (fun ik : F ↦ leftN ik.val) (fun ik : F ↦ rightN ik.val)
        (fun ik ↦ (Finset.mem_filter.mp ik.property).2 ▸ hind_k ik.val) (hdisj_fiber v)
  have hmaps : ∀ ik ∈ (Finset.univ : Finset (ι × Fin 3)), vert ik ∈ ω := by
    rintro ⟨i, k⟩ _; fin_cases k <;> [exact ha i; exact hb i; exact hc i]
  have hcard : ((ω \ H).card : ℝ) + (H.card : ℝ) = (ω.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hH
  have htot : (Fintype.card ι : ℝ) * π ≤ (2 * (ω.card : ℝ) - (H.card : ℝ)) * π :=
    calc (Fintype.card ι : ℝ) * π
        = ∑ ik : ι × Fin 3, angle (leftN ik) (vert ik) (rightN ik) := by
          rw [Fintype.sum_prod_type]; simp_rw [hsum_tri]; simp [nsmul_eq_mul]
      _ = ∑ v ∈ ω, ∑ ik ∈ Finset.univ.filter (fun ik : ι × Fin 3 ↦ vert ik = v),
            angle (leftN ik) (vert ik) (rightN ik) :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑ v ∈ ω, (if v ∈ H then π else 2 * π) := Finset.sum_le_sum hfiber_le
      _ = (H.card : ℝ) * π + ((ω \ H).card : ℝ) * (2 * π) := by
          rw [← Finset.sum_sdiff hH]
          have h1 : (∑ v ∈ H, if v ∈ H then π else 2 * π) = (H.card : ℝ) * π := by
            rw [Finset.sum_congr rfl fun v hv ↦ ite_eq_left_iff.mpr (fun h ↦ absurd hv h),
              Finset.sum_const, nsmul_eq_mul]
          have h2 : (∑ v ∈ ω \ H, if v ∈ H then π else 2 * π) = ((ω \ H).card : ℝ) * (2 * π) := by
            rw [Finset.sum_congr rfl fun v hv ↦ ite_eq_right_iff.mpr
                (fun h ↦ absurd h (Finset.mem_sdiff.mp hv).2), Finset.sum_const, nsmul_eq_mul]
          linarith
      _ = (2 * (ω.card : ℝ) - (H.card : ℝ)) * π := by linear_combination 2 * π * hcard
  exact_mod_cast (show (Fintype.card ι : ℝ) + (H.card : ℝ) ≤ 2 * (ω.card : ℝ) by
    nlinarith [Real.pi_pos])

end HalfPlanePacking

/-! ### Section 3: Cyclic-Polygon Fan Triangulation and Planar Delaunay Edge Bound -/

section DelaunayBound

private noncomputable def bisectorPt (u v : R2) (t : ℝ) : R2 :=
  (1 / 2 : ℝ) • (u + v) + t • rot90 (v - u)

private lemma dist_bisectorPt_eq (u v : R2) (t : ℝ) :
    dist (bisectorPt u v t) u = dist (bisectorPt u v t) v := by
  have hsq : dist (bisectorPt u v t) u ^ 2 = dist (bisectorPt u v t) v ^ 2 := by
    simp only [r2_dist_sq, bisectorPt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      rot90_apply_zero, rot90_apply_one, PiLp.sub_apply]; ring
  nlinarith [dist_nonneg (x := bisectorPt u v t) (y := u),
    dist_nonneg (x := bisectorPt u v t) (y := v)]

private lemma dist_bisectorPt_sq_sub (u v w : R2) (t : ℝ) :
    dist (bisectorPt u v t) w ^ 2 - dist (bisectorPt u v t) u ^ 2 =
      inner ℝ (w - u) (w - v) - 2 * t * planarCross (v - u) (w - u) := by
  simp only [r2_dist_sq, r2_inner_eq, planarCross_def, bisectorPt, PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, rot90_apply_zero, rot90_apply_one]; ring

private lemma exists_bisectorPt_of_dist_eq {u v p : R2} (hne : u ≠ v) (hd : dist p u = dist p v) :
    ∃ t : ℝ, p = bisectorPt u v t := by
  have hsq : dist p u ^ 2 = dist p v ^ 2 := by rw [hd]
  rw [r2_dist_sq, r2_dist_sq] at hsq
  have hperp : inner ℝ (p - (1 / 2 : ℝ) • (u + v)) (v - u) = 0 := by
    rw [r2_inner_eq]; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    linarith
  have hd_ne : rot90 (v - u) ≠ 0 := fun h ↦
    hne (sub_eq_zero.mp (norm_eq_zero.mp (by rw [← norm_rot90, h, norm_zero]))).symm
  have hc : planarCross (rot90 (v - u)) (p - (1 / 2 : ℝ) • (u + v)) = 0 := by
    rw [planarCross_eq_inner_rot90, rot90_rot90, inner_neg_left, real_inner_comm, hperp, neg_zero]
  refine ⟨inner ℝ (p - (1 / 2 : ℝ) • (u + v)) (rot90 (v - u)) / ‖rot90 (v - u)‖ ^ 2, ?_⟩
  have hcol := collinear_smul_of_cross_zero hd_ne hc
  dsimp only [bisectorPt]; rw [← hcol]; abel

private lemma collinear_inner_neg_of_between {a b u v w : R2}
    (hu : planarCross (b - a) (u - a) = 0) (hv : planarCross (b - a) (v - a) = 0)
    (hw : planarCross (b - a) (w - a) = 0)
    (h1 : inner ℝ (u - a) (b - a) < inner ℝ (w - a) (b - a))
    (h2 : inner ℝ (w - a) (b - a) < inner ℝ (v - a) (b - a)) :
    inner ℝ (w - u) (w - v) < 0 := by
  have hd_pos : 0 < ‖b - a‖ ^ 2 := by
    by_contra h; push Not at h
    have h0 : b - a = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (b - a)])
    rw [h0, inner_zero_right, inner_zero_right] at h1; exact lt_irrefl 0 h1
  have hcx : planarCross (b - a) (w - u) = 0 := by
    rw [show w - u = (w - a) - (u - a) by abel, planarCross_sub_right, hw, hu, sub_zero]
  have hcy : planarCross (b - a) (w - v) = 0 := by
    rw [show w - v = (w - a) - (v - a) by abel, planarCross_sub_right, hw, hv, sub_zero]
  have hmul : inner ℝ (w - u) (w - v) * ‖b - a‖ ^ 2 =
      inner ℝ (w - u) (b - a) * inner ℝ (w - v) (b - a) +
        planarCross (b - a) (w - u) * planarCross (b - a) (w - v) := by
    simp only [r2_inner_eq, r2_norm_sq, planarCross_def, PiLp.sub_apply]; ring
  rw [hcx, hcy, mul_zero, add_zero,
    show inner ℝ (w - u) (b - a) = inner ℝ (w - a) (b - a) - inner ℝ (u - a) (b - a) by
      rw [show w - u = (w - a) - (u - a) by abel, inner_sub_left],
    show inner ℝ (w - v) (b - a) = inner ℝ (w - a) (b - a) - inner ℝ (v - a) (b - a) by
      rw [show w - v = (w - a) - (v - a) by abel, inner_sub_left]] at hmul
  nlinarith

private lemma planarCross_eq_zero_of_all_collinear {ω : Finset R2} (u : R2) {d : R2} (hd : d ≠ 0)
    (h : ∀ w ∈ ω, planarCross d (w - u) = 0) :
    ∀ a ∈ ω, ∀ b ∈ ω, ∀ c ∈ ω, planarCross (b - a) (c - a) = 0 := by
  intro a ha b hb c hc
  have hba : planarCross d (b - a) = 0 := by
    rw [show b - a = (b - u) - (a - u) by abel, planarCross_sub_right, h b hb, h a ha, sub_zero]
  have hca : planarCross d (c - a) = 0 := by
    rw [show c - a = (c - u) - (a - u) by abel, planarCross_sub_right, h c hc, h a ha, sub_zero]
  rw [collinear_smul_of_cross_zero hd hba, collinear_smul_of_cross_zero hd hca,
    planarCross_smul_left, planarCross_smul_right, planarCross_self, mul_zero, mul_zero]

private lemma eq_of_planarCross_zero_inner_eq {a b x y : R2} (hab : a ≠ b)
    (hx : planarCross (b - a) (x - a) = 0) (hy : planarCross (b - a) (y - a) = 0)
    (hxy : inner ℝ (x - a) (b - a) = inner ℝ (y - a) (b - a)) : x = y := by
  have hd : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [← sub_left_inj (a := a), collinear_smul_of_cross_zero hd hx,
    collinear_smul_of_cross_zero hd hy, hxy]

private lemma not_between_of_isDelaunayEdge {ω : Finset R2} {a b w : R2}
    (hd : IsDelaunayEdge ω a b) (hw : w ∈ ω) (hcw : planarCross (b - a) (w - a) = 0)
    (hlo : 0 < inner ℝ (w - a) (b - a)) (hhi : inner ℝ (w - a) (b - a) < ‖b - a‖ ^ 2) : False := by
  rcases hd with ⟨_, _, hab, p, R, _, hda, hdb, hstr⟩
  obtain ⟨t, rfl⟩ := exists_bisectorPt_of_dist_eq hab (hda.trans hdb.symm)
  have hwa : w ≠ a := fun h ↦ by rw [h, sub_self, inner_zero_left] at hlo; exact lt_irrefl 0 hlo
  have hwb : w ≠ b := fun h ↦ by rw [h, real_inner_self_eq_norm_sq] at hhi; exact lt_irrefl _ hhi
  have hgt : R ^ 2 < dist (bisectorPt a b t) w ^ 2 := by
    nlinarith [hstr w hw hwa hwb, dist_nonneg (x := bisectorPt a b t) (y := w)]
  have hdiff := dist_bisectorPt_sq_sub a b w t
  rw [hda, hcw, mul_zero, sub_zero] at hdiff
  linarith [collinear_inner_neg_of_between (a := a) (b := b) (u := a) (v := b)
    (by simp) (by simp) hcw (by simpa using hlo) (by simpa [real_inner_self_eq_norm_sq] using hhi)]

private lemma card_delaunayEdges_le_of_collinear {ω : Finset R2}
    (hcoll : ∀ a ∈ ω, ∀ b ∈ ω, ∀ c ∈ ω, planarCross (b - a) (c - a) = 0) :
    (delaunayEdges ω).card ≤ ω.card := by
  classical
  by_cases hpair : ∃ a ∈ ω, ∃ b ∈ ω, a ≠ b
  · rcases hpair with ⟨a, ha, b, hb, hab⟩
    let f : R2 → ℝ := fun x ↦ inner ℝ (x - a) (b - a)
    have hf_inj : Set.InjOn f (ω : Set R2) := fun x hx y hy hxy ↦
      eq_of_planarCross_zero_inner_eq hab (hcoll a ha b hb x hx) (hcoll a ha b hb y hy) hxy
    have hgap : ∀ {u v : R2}, IsDelaunayEdge ω u v → f u < f v →
        ∀ w ∈ ω, ¬(f u < f w ∧ f w < f v) := by
      rintro u v ⟨hu, hv, huv, p, R, _, hdu, hdv, hstr⟩ _ w hw ⟨h1, h2⟩
      obtain ⟨t, rfl⟩ := exists_bisectorPt_of_dist_eq huv (hdu.trans hdv.symm)
      have hgt : R ^ 2 < dist (bisectorPt u v t) w ^ 2 := by
        nlinarith [hstr w hw (fun h ↦ (h ▸ h1).ne rfl) (fun h ↦ (h ▸ h2).ne rfl),
          dist_nonneg (x := bisectorPt u v t) (y := w)]
      have hdiff := dist_bisectorPt_sq_sub u v w t
      rw [hdu, hcoll u hu v hv w hw, mul_zero, sub_zero] at hdiff
      linarith [collinear_inner_neg_of_between (hcoll a ha b hb u hu) (hcoll a ha b hb v hv)
        (hcoll a ha b hb w hw) h1 h2]
    let topVal : Sym2 R2 → ℝ := Sym2.lift ⟨fun u v ↦ max (f u) (f v), fun _ _ ↦ max_comm _ _⟩
    exact (Finset.card_le_card_of_injOn (t := ω.image f) topVal (fun e he ↦ by
      rcases mem_delaunayEdges.mp he with ⟨u, v, rfl, h⟩
      rcases le_total (f u) (f v) with hle | hle
      · exact Finset.mem_image.mpr ⟨v, h.2.1, (max_eq_right hle).symm⟩
      · exact Finset.mem_image.mpr ⟨u, h.1, (max_eq_left hle).symm⟩) fun e₁ he₁ e₂ he₂ heq ↦ by
      rcases mem_delaunayEdges.mp he₁ with ⟨u₁, v₁, rfl, h₁⟩
      rcases mem_delaunayEdges.mp he₂ with ⟨u₂, v₂, rfl, h₂⟩
      have hord : ∀ {u v : R2}, IsDelaunayEdge ω u v →
          ∃ lo hi : R2, s(u, v) = s(lo, hi) ∧ IsDelaunayEdge ω lo hi ∧ f lo < f hi ∧
            topVal s(u, v) = f hi := fun h ↦ by
        rcases lt_or_gt_of_ne (fun he ↦ h.2.2.1 (hf_inj h.1 h.2.1 he)) with hlt | hlt
        · exact ⟨_, _, rfl, h, hlt, max_eq_right hlt.le⟩
        · exact ⟨_, _, Sym2.eq_swap, h.symm, hlt, max_eq_left hlt.le⟩
      rcases hord h₁ with ⟨lo₁, hi₁, h1eq, hd₁, hlt₁, ht₁⟩
      rcases hord h₂ with ⟨lo₂, hi₂, h2eq, hd₂, hlt₂, ht₂⟩
      have hhi : hi₁ = hi₂ := hf_inj hd₁.2.1 hd₂.2.1 (ht₁.symm.trans (heq.trans ht₂))
      subst hhi
      have hlo : lo₁ = lo₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne (fun h ↦ hne (hf_inj hd₁.1 hd₂.1 h)) with hlt | hlt
        · exact hgap hd₁ hlt₁ lo₂ hd₂.1 ⟨hlt, hlt₂⟩
        · exact hgap hd₂ hlt₂ lo₁ hd₁.1 ⟨hlt, hlt₁⟩
      rw [h1eq, h2eq, hlo]).trans (Finset.card_image_le (f := f))
  · push Not at hpair
    have hE : delaunayEdges ω = ∅ := by
      ext e; simp only [mem_delaunayEdges, Finset.notMem_empty, iff_false, not_exists, not_and]
      rintro u v rfl ⟨hu, hv, hne, -⟩; exact hne (hpair u hu v hv)
    rw [hE, Finset.card_empty]; exact Nat.zero_le _

private lemma planarCross_mul_norm_sq_eq (a₀ n₀ x y : R2) :
    planarCross (x - a₀) (y - a₀) * ‖n₀‖ ^ 2 =
      inner ℝ (x - a₀) (rot90 n₀) * inner ℝ (a₀ - y) n₀ -
        inner ℝ (a₀ - x) n₀ * inner ℝ (y - a₀) (rot90 n₀) := by
  simp only [planarCross_def, r2_norm_sq, r2_inner_eq, rot90_apply_zero, rot90_apply_one,
    PiLp.sub_apply]; ring

/-- Fan triangulation of a cyclic polygon `S` on `S(z, R)` (`|S| ≥ 3`) into `|S| - 2` pairwise
disjoint non-degenerate open triangles contained in `interior (convexHull ℝ S)`. -/
private lemma exists_fan_triangles_of_sphere {S : Finset R2} {z : R2} {R : ℝ} (hR : 0 < R)
    (hS : ∀ x ∈ S, dist z x = R) (hcard : 3 ≤ S.card) :
    ∃ a b c : Fin (S.card - 2) → R2,
      (∀ j, a j ∈ S) ∧ (∀ j, b j ∈ S) ∧ (∀ j, c j ∈ S) ∧
      (∀ j, AffineIndependent ℝ ![a j, b j, c j]) ∧
      (Pairwise fun i j ↦ Disjoint
        (interior (convexHull ℝ ({a i, b i, c i} : Set R2)))
        (interior (convexHull ℝ ({a j, b j, c j} : Set R2)))) ∧
      (∀ j, interior (convexHull ℝ ({a j, b j, c j} : Set R2)) ⊆
        interior (convexHull ℝ (S : Set R2))) := by
  classical
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  set S' : Finset R2 := S.erase a₀
  let n₀ : R2 := a₀ - z; let t₀ : R2 := rot90 n₀
  have hn₀_norm : ‖n₀‖ = R := by rw [← dist_eq_norm, dist_comm]; exact hS a₀ ha₀
  have hn₀_ne : n₀ ≠ 0 := norm_pos_iff.mp (hn₀_norm.symm ▸ hR)
  have hden_eq : ∀ x ∈ S, 2 * inner ℝ (a₀ - x) n₀ = ‖x - a₀‖ ^ 2 := fun x hx ↦ by
    have hxsq : ‖(x - a₀) + n₀‖ ^ 2 = R ^ 2 := by
      rw [show (x - a₀) + n₀ = x - z by dsimp only [n₀]; abel, ← dist_eq_norm, dist_comm, hS x hx]
    rw [norm_add_sq_real, hn₀_norm] at hxsq
    rw [show a₀ - x = -(x - a₀) by abel, inner_neg_left]; linarith
  have hden_pos : ∀ x ∈ S', 0 < inner ℝ (a₀ - x) n₀ := fun x hx ↦ by
    rcases Finset.mem_erase.mp hx with ⟨hxa, hxS⟩
    linarith [hden_eq x hxS, sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxa))]
  let key : R2 → ℝ := fun x ↦ inner ℝ (x - a₀) t₀ / inner ℝ (a₀ - x) n₀
  have hkey_inj : Set.InjOn key (S' : Set R2) := fun x hx y hy hxy ↦ by
    have hpx := hden_pos x hx; have hpy := hden_pos y hy
    have htn : inner ℝ (a₀ - y) n₀ * inner ℝ (x - a₀) t₀ =
        inner ℝ (a₀ - x) n₀ * inner ℝ (y - a₀) t₀ := by
      dsimp only [key] at hxy; field_simp [hpx.ne', hpy.ne'] at hxy; linarith
    have hid := eq_inner_smul_add_rot90_of_norm_eq_one (u := R⁻¹ • n₀) (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hn₀_norm, inv_mul_cancel₀ hR.ne'])
    set w := inner ℝ (a₀ - y) n₀ • (x - a₀) - inner ℝ (a₀ - x) n₀ • (y - a₀)
    have hw1 : inner ℝ w n₀ = 0 := by
      dsimp only [w]; rw [inner_sub_left, inner_smul_left, inner_smul_left, conj_trivial,
        conj_trivial, show x - a₀ = -(a₀ - x) by abel, show y - a₀ = -(a₀ - y) by abel,
        inner_neg_left, inner_neg_left]; ring
    have hw2 : inner ℝ w t₀ = 0 := by
      dsimp only [w]; rw [inner_sub_left, inner_smul_left, inner_smul_left, conj_trivial,
        conj_trivial]; linarith
    have hw0 : w = 0 := by
      have hv := hid w
      rw [rot90_smul, inner_smul_right, inner_smul_right, hw1, hw2, mul_zero,
        zero_smul, zero_smul, zero_add] at hv
      exact hv
    have hvec : inner ℝ (a₀ - y) n₀ • (x - a₀) = inner ℝ (a₀ - x) n₀ • (y - a₀) :=
      sub_eq_zero.mp hw0
    have hnsq := congrArg (fun u : R2 ↦ ‖u‖ ^ 2) hvec
    simp only [norm_smul, Real.norm_of_nonneg hpy.le, Real.norm_of_nonneg hpx.le, mul_pow] at hnsq
    rw [← hden_eq x (Finset.mem_of_mem_erase hx), ← hden_eq y (Finset.mem_of_mem_erase hy)] at hnsq
    have hab : inner ℝ (a₀ - x) n₀ = inner ℝ (a₀ - y) n₀ := by
      have hmul : (inner ℝ (a₀ - x) n₀ - inner ℝ (a₀ - y) n₀) *
          (inner ℝ (a₀ - x) n₀ * inner ℝ (a₀ - y) n₀) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (mul_pos hpx hpy).ne')
    rw [hab] at hvec; exact sub_left_inj.mp (smul_right_injective R2 hpy.ne' hvec)
  set K : Finset ℝ := S'.image key
  have hK_card : K.card = S.card - 1 := by
    rw [Finset.card_image_of_injOn hkey_inj, Finset.card_erase_of_mem ha₀]
  let emb : Fin (S.card - 1) ↪o ℝ := K.orderEmbOfFin hK_card
  choose v hv_mem hv_key using fun j : Fin (S.card - 1) ↦
    Finset.mem_image.mp (K.orderEmbOfFin_mem hK_card j)
  let b : Fin (S.card - 2) → R2 := fun j ↦ v ⟨j.val, by omega⟩
  let c : Fin (S.card - 2) → R2 := fun j ↦ v ⟨j.val + 1, by omega⟩
  have hcross_pos : ∀ j : Fin (S.card - 2), 0 < planarCross (c j - a₀) (b j - a₀) := fun j ↦ by
    have hlt : key (b j) < key (c j) := by
      rw [hv_key, hv_key]; exact emb.strictMono (by simp [Fin.lt_def])
    have hpc := hden_pos (c j) (hv_mem _); have hpb := hden_pos (b j) (hv_mem _)
    have hid := planarCross_mul_norm_sq_eq a₀ n₀ (c j) (b j); rw [hn₀_norm] at hid
    have hnum : 0 < inner ℝ (c j - a₀) t₀ * inner ℝ (a₀ - b j) n₀ -
        inner ℝ (a₀ - c j) n₀ * inner ℝ (b j - a₀) t₀ := by
      dsimp only [key] at hlt; rw [div_lt_div_iff₀ hpb hpc] at hlt; linarith
    exact pos_of_mul_pos_left (hid.symm ▸ hnum) (sq_nonneg R)
  refine ⟨fun _ ↦ a₀, b, c, fun _ ↦ ha₀, fun j ↦ Finset.mem_of_mem_erase (hv_mem _),
    fun j ↦ Finset.mem_of_mem_erase (hv_mem _), fun j ↦
      (planarCross_ne_zero_iff_affineIndependent a₀ (b j) (c j)).mp (by
        rw [planarCross_antisymm]; linarith [hcross_pos j]), fun i j hij ↦ ?_, fun j ↦ ?_⟩
  · dsimp only; rw [Set.disjoint_left]; intro q hqi hqj
    have hioo : ∀ k : Fin (S.card - 2),
        q ∈ interior (convexHull ℝ ({a₀, b k, c k} : Set R2)) →
          key (b k) < key q ∧ key q < key (c k) := fun k hqk ↦ by
      have hqn : inner ℝ (q - a₀) n₀ < 0 :=
        inner_lt_zero_of_mem_interior_convexHull_halfplane hn₀_ne (by
          rintro x (rfl | rfl | rfl); · simp
          · rw [show b k - a₀ = -(a₀ - b k) by abel, inner_neg_left]
            linarith [hden_pos (b k) (hv_mem _)]
          · rw [show c k - a₀ = -(a₀ - c k) by abel, inner_neg_left]
            linarith [hden_pos (c k) (hv_mem _)]) hqk
      have hqp : 0 < inner ℝ (a₀ - q) n₀ := by
        rw [show a₀ - q = -(q - a₀) by abel, inner_neg_left]; linarith
      have hb_ne : rot90 (b k - a₀) ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp (hv_mem _)).1
        (sub_eq_zero.mp (norm_eq_zero.mp (by rw [← norm_rot90, h0, norm_zero])))
      have hc_ne : -rot90 (c k - a₀) ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp (hv_mem _)).1
        (sub_eq_zero.mp (norm_eq_zero.mp (by rw [← norm_rot90, neg_eq_zero.mp h0, norm_zero])))
      have hlo : inner ℝ (q - a₀) (rot90 (b k - a₀)) < 0 :=
        inner_lt_zero_of_mem_interior_convexHull_halfplane hb_ne (by
          rintro x (rfl | rfl | rfl); · simp
          · simp
          · rw [real_inner_comm, ← planarCross_eq_inner_rot90, planarCross_antisymm]
            linarith [hcross_pos k]) hqk
      have hhi : inner ℝ (q - a₀) (-rot90 (c k - a₀)) < 0 :=
        inner_lt_zero_of_mem_interior_convexHull_halfplane hc_ne (by
          rintro x (rfl | rfl | rfl); · simp
          · rw [inner_neg_right, real_inner_comm, ← planarCross_eq_inner_rot90]
            linarith [hcross_pos k]
          · simp) hqk
      have h1 := planarCross_mul_norm_sq_eq a₀ n₀ q (b k); rw [hn₀_norm] at h1
      have h2 := planarCross_mul_norm_sq_eq a₀ n₀ (c k) q; rw [hn₀_norm] at h2
      have hqb : 0 < planarCross (q - a₀) (b k - a₀) := by
        rw [planarCross_antisymm, planarCross_eq_inner_rot90, real_inner_comm]; linarith
      have hcq : 0 < planarCross (c k - a₀) (q - a₀) := by
        rw [inner_neg_right, real_inner_comm, ← planarCross_eq_inner_rot90] at hhi; linarith
      have hpb := hden_pos (b k) (hv_mem _); have hpc := hden_pos (c k) (hv_mem _)
      exact ⟨by dsimp only [key]; rw [div_lt_div_iff₀ hpb hqp]
                linarith [mul_pos hqb (sq_pos_of_pos hR)],
             by dsimp only [key]; rw [div_lt_div_iff₀ hqp hpc]
                linarith [mul_pos hcq (sq_pos_of_pos hR)]⟩
    have hi := hioo i hqi; have hj := hioo j hqj; rw [hv_key, hv_key] at hi hj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have : emb ⟨i.val + 1, by omega⟩ ≤ emb ⟨j.val, by omega⟩ :=
        emb.monotone (by simp only [Fin.le_def]; exact Nat.succ_le_of_lt hlt)
      linarith [hi.2, hj.1]
    · have : emb ⟨j.val + 1, by omega⟩ ≤ emb ⟨i.val, by omega⟩ :=
        emb.monotone (by simp only [Fin.le_def]; exact Nat.succ_le_of_lt hlt)
      linarith [hj.2, hi.1]
  · refine interior_mono (convexHull_mono fun x hx ↦ ?_)
    rcases hx with rfl | rfl | rfl
    · exact ha₀
    · exact Finset.mem_of_mem_erase (hv_mem _)
    · exact Finset.mem_of_mem_erase (hv_mem _)

private lemma exists_max_emptyCircle_of_bdd {ω : Finset R2} {u v : R2}
    (hd : IsDelaunayEdge ω u v) (hpos_ex : ∃ w ∈ ω, 0 < planarCross (v - u) (w - u)) :
    ∃ z : R2, ∃ R : ℝ, 0 < R ∧ IsEmptyCircle ω z R ∧
      u ∈ contactSites ω z R ∧ v ∈ contactSites ω z R ∧
      3 ≤ (contactSites ω z R).card ∧
      ∀ w ∈ contactSites ω z R, w ≠ u → w ≠ v → 0 < planarCross (v - u) (w - u) := by
  classical
  rcases hd with ⟨hu, hv, huv, p₀, R₀, _, hdu₀, hdv₀, hstr₀⟩
  obtain ⟨t₀, rfl⟩ := exists_bisectorPt_of_dist_eq huv (hdu₀.trans hdv₀.symm)
  set Wpos : Finset R2 := ω.filter (fun w ↦ 0 < planarCross (v - u) (w - u))
  have hWne : Wpos.Nonempty := let ⟨w, hw, hp⟩ := hpos_ex; ⟨w, Finset.mem_filter.mpr ⟨hw, hp⟩⟩
  let τ : R2 → ℝ := fun w ↦ inner ℝ (w - u) (w - v) / (2 * planarCross (v - u) (w - u))
  set tstar : ℝ := Wpos.inf' hWne τ
  obtain ⟨wstar, hwm, hw_eq⟩ := Finset.exists_mem_eq_inf' hWne τ
  have hwω : wstar ∈ ω := (Finset.mem_filter.mp hwm).1
  have hw_pos : 0 < planarCross (v - u) (wstar - u) := (Finset.mem_filter.mp hwm).2
  have ht₀_lt : t₀ < tstar := (Finset.lt_inf'_iff hWne).mpr fun w hw ↦ by
    rcases Finset.mem_filter.mp hw with ⟨hwω', hα⟩
    have hwu : w ≠ u := fun h ↦ by rw [h, sub_self, planarCross_zero_right] at hα; linarith
    have hwv : w ≠ v := fun h ↦ by rw [h, planarCross_self] at hα; linarith
    have hgt : R₀ ^ 2 < dist (bisectorPt u v t₀) w ^ 2 := by
      nlinarith [hstr₀ w hwω' hwu hwv, dist_nonneg (x := bisectorPt u v t₀) (y := w)]
    have hdiff := dist_bisectorPt_sq_sub u v w t₀; rw [hdu₀] at hdiff
    dsimp only [τ]; rw [lt_div_iff₀ (by positivity)]; linarith
  let z : R2 := bisectorPt u v tstar; let R : ℝ := dist z u
  have hdv : dist z v = R := (dist_bisectorPt_eq u v tstar).symm
  have hR_pos : 0 < R := by
    by_contra h; push Not at h
    exact huv ((dist_eq_zero.mp (le_antisymm h dist_nonneg)).symm.trans
      (dist_eq_zero.mp (hdv ▸ le_antisymm h dist_nonneg)))
  have hempty : IsEmptyCircle ω z R := isEmptyCircle_iff.mpr fun w hw ↦ by
    have hdiff := dist_bisectorPt_sq_sub u v w tstar
    have hsq : R ^ 2 ≤ dist z w ^ 2 := by
      rcases lt_trichotomy (planarCross (v - u) (w - u)) 0 with hα | hα | hα
      · have hwu : w ≠ u := fun h ↦ by rw [h, sub_self, planarCross_zero_right] at hα; linarith
        have hwv : w ≠ v := fun h ↦ by rw [h, planarCross_self] at hα; linarith
        have hdiff0 := dist_bisectorPt_sq_sub u v w t₀
        have hgt0 : dist (bisectorPt u v t₀) u ^ 2 < dist (bisectorPt u v t₀) w ^ 2 := by
          rw [hdu₀]; nlinarith [hstr₀ w hw hwu hwv, dist_nonneg (x := bisectorPt u v t₀) (y := w)]
        nlinarith
      · by_cases hwu : w = u; · rw [hwu]
        by_cases hwv : w = v; · rw [hwv, hdv]
        have hdiff0 := dist_bisectorPt_sq_sub u v w t₀
        rw [hα, mul_zero, sub_zero] at hdiff hdiff0
        have hgt0 : dist (bisectorPt u v t₀) u ^ 2 < dist (bisectorPt u v t₀) w ^ 2 := by
          rw [hdu₀]; nlinarith [hstr₀ w hw hwu hwv, dist_nonneg (x := bisectorPt u v t₀) (y := w)]
        linarith
      · have hle : tstar ≤ τ w := Finset.inf'_le τ (Finset.mem_filter.mpr ⟨hw, hα⟩)
        dsimp only [τ] at hle; rw [le_div_iff₀ (by positivity)] at hle; linarith
    nlinarith [dist_nonneg (x := z) (y := w)]
  have hw_dist : dist z wstar = R := by
    have hdiff := dist_bisectorPt_sq_sub u v wstar tstar
    have h0 : 2 * tstar * planarCross (v - u) (wstar - u) = inner ℝ (wstar - u) (wstar - v) := by
      rw [show tstar = τ wstar from hw_eq]; dsimp only [τ]; field_simp [hw_pos.ne']
    have hsq : dist z wstar ^ 2 = R ^ 2 := by linarith
    nlinarith [dist_nonneg (x := z) (y := wstar)]
  have hcard3 : 3 ≤ (contactSites ω z R).card := by
    have hwu : wstar ≠ u := fun h ↦ by rw [h, sub_self, planarCross_zero_right] at hw_pos; linarith
    have hwv : wstar ≠ v := fun h ↦ by rw [h, planarCross_self] at hw_pos; linarith
    have hsub : ({u, v, wstar} : Finset R2) ⊆ contactSites ω z R := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact mem_contactSites.mpr ⟨hu, rfl⟩
      · exact mem_contactSites.mpr ⟨hv, hdv⟩
      · exact mem_contactSites.mpr ⟨hwω, hw_dist⟩
    rw [show (3 : ℕ) = ({u, v, wstar} : Finset R2).card by
      rw [Finset.card_insert_of_notMem (by simp [huv, hwu.symm]), Finset.card_pair hwv.symm]]
    exact Finset.card_le_card hsub
  refine ⟨z, R, hR_pos, hempty, mem_contactSites.mpr ⟨hu, rfl⟩, mem_contactSites.mpr ⟨hv, hdv⟩,
    hcard3, fun w hw hwu hwv ↦ ?_⟩
  rcases mem_contactSites.mp hw with ⟨hwω', hdw⟩
  by_contra hle; push Not at hle
  have hdiff := dist_bisectorPt_sq_sub u v w tstar
  have hdiff0 := dist_bisectorPt_sq_sub u v w t₀
  have hgt0 : dist (bisectorPt u v t₀) u ^ 2 < dist (bisectorPt u v t₀) w ^ 2 := by
    rw [hdu₀]; nlinarith [hstr₀ w hwω' hwu hwv, dist_nonneg (x := bisectorPt u v t₀) (y := w)]
  have h0 : dist z w ^ 2 - dist z u ^ 2 = 0 := by rw [hdw]; simp [R]
  nlinarith

private lemma unbdd_fst_injOn {ω : Finset R2}
    (hncoll : ¬ ∀ a ∈ ω, ∀ b ∈ ω, ∀ c ∈ ω, planarCross (b - a) (c - a) = 0)
    {u v₁ v₂ : R2} (hd1 : IsDelaunayEdge ω u v₁) (hd2 : IsDelaunayEdge ω u v₂)
    (h1le : ∀ w ∈ ω, planarCross (v₁ - u) (w - u) ≤ 0)
    (h2le : ∀ w ∈ ω, planarCross (v₂ - u) (w - u) ≤ 0) : v₁ = v₂ := by
  have hcross : planarCross (v₁ - u) (v₂ - u) = 0 := by
    have hb := h2le v₁ hd1.2.1; rw [planarCross_antisymm] at hb; linarith [h1le v₂ hd2.2.1]
  have hd_ne : v₁ - u ≠ 0 := sub_ne_zero.mpr hd1.2.2.1.symm
  have hdn_pos : 0 < ‖v₁ - u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
  have hcol : v₂ - u = (inner ℝ (v₂ - u) (v₁ - u) / ‖v₁ - u‖ ^ 2) • (v₁ - u) :=
    collinear_smul_of_cross_zero hd_ne hcross
  by_contra hv12
  rcases lt_trichotomy (inner ℝ (v₂ - u) (v₁ - u)) 0 with hlt | heq0 | hgt
  · refine hncoll (planarCross_eq_zero_of_all_collinear u hd_ne fun w hw ↦ ?_)
    have h2w := h2le w hw; rw [hcol, planarCross_smul_left] at h2w
    have : inner ℝ (v₂ - u) (v₁ - u) / ‖v₁ - u‖ ^ 2 < 0 := div_neg_of_neg_of_pos hlt hdn_pos
    nlinarith [h1le w hw]
  · exact hd2.2.2.1 (eq_of_planarCross_zero_inner_eq hd1.2.2.1 (by simp) hcross
      (by simpa using heq0.symm))
  · rcases lt_trichotomy (inner ℝ (v₂ - u) (v₁ - u)) (‖v₁ - u‖ ^ 2) with hlt' | heq' | hgt'
    · exact not_between_of_isDelaunayEdge hd1 hd2.2.1 hcross hgt hlt'
    · exact hv12 (eq_of_planarCross_zero_inner_eq hd1.2.2.1 (by simp) hcross
        (by rw [real_inner_self_eq_norm_sq, heq']))
    · have hcross2 : planarCross (v₂ - u) (v₁ - u) = 0 := by
        rw [planarCross_antisymm, hcross, neg_zero]
      have hlag := (planarCross_sq_add_inner_sq (v₁ - u) (v₂ - u)).symm
      rw [hcross, zero_pow two_ne_zero, zero_add] at hlag
      have hdot : inner ℝ (v₁ - u) (v₂ - u) = inner ℝ (v₂ - u) (v₁ - u) := real_inner_comm _ _
      exact not_between_of_isDelaunayEdge hd2 hd1.2.1 hcross2 (hdot ▸ hgt) (by
        have : ‖v₁ - u‖ ^ 2 * ‖v₂ - u‖ ^ 2 = inner ℝ (v₂ - u) (v₁ - u) ^ 2 := by rw [hlag, hdot]
        rw [hdot]; nlinarith)

private lemma card_delaunayEdges_le_of_not_collinear {ω : Finset R2}
    (hncoll : ¬ ∀ a ∈ ω, ∀ b ∈ ω, ∀ c ∈ ω, planarCross (b - a) (c - a) = 0) :
    (delaunayEdges ω).card ≤ 3 * ω.card := by
  classical
  set E := delaunayEdges ω
  set OE : Finset (R2 × R2) := (ω ×ˢ ω).filter (fun p ↦ IsDelaunayEdge ω p.1 p.2)
  have hOE_card : OE.card = 2 * E.card := by
    rw [Finset.card_eq_sum_card_fiberwise (fun p hp ↦
      mk_mem_delaunayEdges_iff.mpr (Finset.mem_filter.mp hp).2)]
    have hfib : ∀ e ∈ E, (OE.filter (fun p ↦ s(p.1, p.2) = e)).card = 2 := by
      intro e he; rcases mem_delaunayEdges.mp he with ⟨u, v, rfl, huv⟩
      rw [show OE.filter (fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} by
        ext ⟨a, b⟩; simp only [OE, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ h.elim
          (fun ⟨h1, h2⟩ ↦ by subst h1 h2; exact ⟨⟨⟨huv.1, huv.2.1⟩, huv⟩, Or.inl ⟨rfl, rfl⟩⟩)
          (fun ⟨h1, h2⟩ ↦ by subst h1 h2; exact ⟨⟨⟨huv.2.1, huv.1⟩, huv.symm⟩, Or.inr ⟨rfl, rfl⟩⟩)⟩,
        Finset.card_pair (fun h ↦ huv.2.2.1 (Prod.mk.inj h).1)]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  set OE_unbdd := OE.filter (fun p ↦ ∀ w ∈ ω, planarCross (p.2 - p.1) (w - p.1) ≤ 0)
  set OE_bdd := OE.filter (fun p ↦ ¬ ∀ w ∈ ω, planarCross (p.2 - p.1) (w - p.1) ≤ 0)
  have hOE_split : OE.card = OE_unbdd.card + OE_bdd.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  set H : Finset R2 := OE_unbdd.image Prod.fst
  have hH_sub : H ⊆ ω := fun u hu ↦ by
    rcases Finset.mem_image.mp hu with ⟨⟨a, b⟩, hab, rfl⟩
    exact ((Finset.mem_filter.mp (Finset.mem_filter.mp hab).1).2).1
  have hH_supp : ∀ v ∈ H, ∃ n : R2, n ≠ 0 ∧ ∀ x ∈ ω, inner ℝ (x - v) n ≤ 0 := fun v hv ↦ by
    rcases Finset.mem_image.mp hv with ⟨⟨a, b⟩, hab, rfl⟩
    have hmem := Finset.mem_filter.mp hab; have hde := (Finset.mem_filter.mp hmem.1).2
    refine ⟨rot90 (b - a), fun h0 ↦ hde.2.2.1 (sub_eq_zero.mp (norm_eq_zero.mp
      (by rw [← norm_rot90, h0, norm_zero]))).symm, fun x hx ↦ ?_⟩
    rw [real_inner_comm, ← planarCross_eq_inner_rot90]; exact hmem.2 x hx
  have hunbdd_card : OE_unbdd.card = H.card :=
    (Finset.card_image_of_injOn fun ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 hfst ↦ by
      dsimp only at hfst; subst hfst
      exact Prod.ext rfl (unbdd_fst_injOn hncoll
        (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)).symm
  have hmax_all : ∀ e : R2 × R2, ∃ z : R2, ∃ R : ℝ, e ∈ OE_bdd →
      0 < R ∧ IsEmptyCircle ω z R ∧
        e.1 ∈ contactSites ω z R ∧ e.2 ∈ contactSites ω z R ∧ 3 ≤ (contactSites ω z R).card ∧
        ∀ w ∈ contactSites ω z R, w ≠ e.1 → w ≠ e.2 → 0 < planarCross (e.2 - e.1) (w - e.1) := by
    intro e; by_cases he : e ∈ OE_bdd
    · rcases Finset.mem_filter.mp he with ⟨heOE, hnot⟩; push Not at hnot
      rcases exists_max_emptyCircle_of_bdd (Finset.mem_filter.mp heOE).2 hnot with ⟨z, R, h⟩
      exact ⟨z, R, fun _ ↦ h⟩
    · exact ⟨0, 0, fun h ↦ absurd h he⟩
  choose zMap RMap hzR using hmax_all
  set Z : Finset R2 := OE_bdd.image zMap
  have hR_unique : ∀ {e₁ e₂ : R2 × R2}, e₁ ∈ OE_bdd → e₂ ∈ OE_bdd →
      zMap e₁ = zMap e₂ → RMap e₁ = RMap e₂ := by
    intro e₁ e₂ h1 h2 hzeq
    have p1 := hzR e₁ h1; have p2 := hzR e₂ h2
    have hle1 : RMap e₁ ≤ RMap e₂ := by
      rcases mem_contactSites.mp p2.2.2.1 with ⟨hm, hd⟩
      have := isEmptyCircle_iff.mp p1.2.1 e₂.1 hm; rwa [hzeq, hd] at this
    have hle2 : RMap e₂ ≤ RMap e₁ := by
      rcases mem_contactSites.mp p1.2.2.1 with ⟨hm, hd⟩
      have := isEmptyCircle_iff.mp p2.2.1 e₁.1 hm; rwa [← hzeq, hd] at this
    exact le_antisymm hle1 hle2
  choose repZ hrep_mem hrep_eq using fun z : Z ↦ Finset.mem_image.mp z.property
  let radZ : Z → ℝ := fun z ↦ RMap (repZ z)
  let siteZ : Z → Finset R2 := fun z ↦ contactSites ω z.val (radZ z)
  have hsiteZ_card : ∀ z : Z, 3 ≤ (siteZ z).card := fun z ↦ by
    have := (hzR _ (hrep_mem z)).2.2.2.2.1; rwa [hrep_eq z] at this
  have hsiteZ_empty : ∀ z : Z, IsEmptyCircle ω z.val (radZ z) := fun z ↦ by
    have := (hzR _ (hrep_mem z)).2.1; rwa [hrep_eq z] at this
  have hfib_le : ∀ z : Z, (OE_bdd.filter (fun e ↦ zMap e = z.val)).card ≤ (siteZ z).card := fun z ↦
    Finset.card_le_card_of_injOn Prod.fst (fun e he ↦ by
      rcases Finset.mem_filter.mp he with ⟨he_bdd, hzeq⟩
      have hReq := hR_unique he_bdd (hrep_mem z) (hzeq.trans (hrep_eq z).symm)
      have hmem := (hzR e he_bdd).2.2.1; rwa [hzeq, hReq] at hmem) (by
      rintro ⟨u, v₁⟩ h₁ ⟨u', v₂⟩ h₂ hfst; dsimp only at hfst; subst hfst
      rcases Finset.mem_filter.mp h₁ with ⟨h1_bdd, hz1⟩
      rcases Finset.mem_filter.mp h₂ with ⟨h2_bdd, hz2⟩
      have hR1 := hR_unique h1_bdd (hrep_mem z) (hz1.trans (hrep_eq z).symm)
      have hR2 := hR_unique h2_bdd (hrep_mem z) (hz2.trans (hrep_eq z).symm)
      by_contra hne
      have hv12 : v₁ ≠ v₂ := fun h ↦ hne (Prod.ext rfl h)
      have hv2_in_1 : v₂ ∈ contactSites ω (zMap (u, v₁)) (RMap (u, v₁)) := by
        rw [hz1, hR1, ← hz2, ← hR2]; exact (hzR (u, v₂) h2_bdd).2.2.2.1
      have hv1_in_2 : v₁ ∈ contactSites ω (zMap (u, v₂)) (RMap (u, v₂)) := by
        rw [hz2, hR2, ← hz1, ← hR1]; exact (hzR (u, v₁) h1_bdd).2.2.2.1
      have hc1 := (hzR (u, v₁) h1_bdd).2.2.2.2.2 v₂ hv2_in_1
        ((Finset.mem_filter.mp (Finset.mem_filter.mp h2_bdd).1).2).2.2.1.symm hv12.symm
      have hc2 := (hzR (u, v₂) h2_bdd).2.2.2.2.2 v₁ hv1_in_2
        ((Finset.mem_filter.mp (Finset.mem_filter.mp h1_bdd).1).2).2.2.1.symm hv12
      rw [planarCross_antisymm] at hc2; linarith)
  choose aT bT cT haT hbT hcT hindT hdisjT hsubT using fun z : Z ↦
    exists_fan_triangles_of_sphere (hzR _ (hrep_mem z)).1
      (fun x hx ↦ (mem_contactSites.mp hx).2) (hsiteZ_card z)
  let ι := Σ z : Z, Fin ((siteZ z).card - 2)
  have htri := card_add_card_le_two_mul_of_disjoint_triangles hH_sub hH_supp
    (fun x : ι ↦ aT x.1 x.2) (fun x : ι ↦ bT x.1 x.2) (fun x : ι ↦ cT x.1 x.2)
    (fun x ↦ contactSites_subset _ _ _ (haT x.1 x.2))
    (fun x ↦ contactSites_subset _ _ _ (hbT x.1 x.2))
    (fun x ↦ contactSites_subset _ _ _ (hcT x.1 x.2))
    (fun x ↦ hindT x.1 x.2) (by
      rintro ⟨z₁, j₁⟩ ⟨z₂, j₂⟩ hne
      by_cases hz : z₁ = z₂
      · subst hz; exact hdisjT z₁ fun h ↦ hne (congrArg (Sigma.mk z₁) h)
      · exact (disjoint_interior_convexHull_contactSites (fun h ↦ hz (Subtype.ext h))
          (hsiteZ_empty z₁) (hsiteZ_empty z₂)).mono (hsubT z₁ j₁) (hsubT z₂ j₂))
  have hcard_ι : Fintype.card ι = ∑ z : Z, ((siteZ z).card - 2) := by
    simp [ι, Fintype.card_sigma]
  have hbdd_le : OE_bdd.card ≤ ∑ z : Z, (siteZ z).card := by
    rw [Finset.card_eq_sum_card_fiberwise (fun e he ↦ Finset.mem_image_of_mem zMap he),
      ← Finset.sum_coe_sort Z]
    exact Finset.sum_le_sum fun z _ ↦ hfib_le z
  have h3_le : ∑ z : Z, (siteZ z).card ≤ 3 * ∑ z : Z, ((siteZ z).card - 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun z _ ↦ by have := hsiteZ_card z; omega
  omega

/-- **Delaunay Empty-Circle Planar Edge Bound**: for every finite point set `ω ⊂ ℝ²`, the number
of unordered strict empty-circle Delaunay edges is at most `3 * ω.card`. -/
theorem card_delaunayEdges_le_three_mul (ω : Finset (EuclideanSpace ℝ (Fin 2))) :
    (delaunayEdges ω).card ≤ 3 * ω.card := by
  by_cases hcoll : ∀ a ∈ ω, ∀ b ∈ ω, ∀ c ∈ ω, planarCross (b - a) (c - a) = 0
  · exact (card_delaunayEdges_le_of_collinear hcoll).trans (by omega)
  · exact card_delaunayEdges_le_of_not_collinear hcoll

end DelaunayBound

/-! ### Section 6: Non-Vacuity & Sharpness Witnesses -/

section Witnesses

/-- Positive and negative witnesses for `IsDelaunayEdge` on `ℝ²`: `{(0, 0), (2, 0)}` forms a strict
Delaunay edge, whereas inserting `(1, 0)` destroys the edge. -/
theorem exists_isDelaunayEdge_and_not_isDelaunayEdge :
    (∃ (ω : Finset (EuclideanSpace ℝ (Fin 2))) (u v : EuclideanSpace ℝ (Fin 2)),
      IsDelaunayEdge ω u v) ∧
    (∃ (ω : Finset (EuclideanSpace ℝ (Fin 2))) (u v : EuclideanSpace ℝ (Fin 2)),
      u ∈ ω ∧ v ∈ ω ∧ u ≠ v ∧ ¬ IsDelaunayEdge ω u v) := by
  classical
  let a : R2 := WithLp.toLp 2 ![(0 : ℝ), 0]
  let m : R2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  let b : R2 := WithLp.toLp 2 ![(2 : ℝ), 0]
  have ne0 : ∀ x y : ℝ, x ≠ y → (WithLp.toLp 2 ![x, 0] : R2) ≠ WithLp.toLp 2 ![y, 0] :=
    fun _ _ hxy h ↦ hxy (congrArg (fun p : R2 ↦ p 0) h)
  constructor
  · refine ⟨{a, b}, a, b, by simp, by simp, ne0 0 2 (by norm_num), m, 1, zero_lt_one, ?_, ?_,
      fun w hw hwa hwb ↦ False.elim ((Finset.mem_insert.mp hw).elim hwa (by simpa using hwb))⟩
    · have : dist m a ^ 2 = 1 := by rw [r2_dist_sq]; norm_num [m, a]
      nlinarith [dist_nonneg (x := m) (y := a)]
    · have : dist m b ^ 2 = 1 := by rw [r2_dist_sq]; norm_num [m, b]
      nlinarith [dist_nonneg (x := m) (y := b)]
  · refine ⟨{a, m, b}, a, b, by simp, by simp, ne0 0 2 (by norm_num),
      fun ⟨_, _, _, p, R, hR, hda, hdb, hstr⟩ ↦ ?_⟩
    have hdm := hstr m (by simp) (ne0 1 0 (by norm_num)) (ne0 1 2 (by norm_num))
    have ha2 : p 0 ^ 2 + p 1 ^ 2 = R ^ 2 := by
      have : dist p a ^ 2 = R ^ 2 := by rw [hda]
      rw [r2_dist_sq] at this; simpa [a] using this
    have hb2 : (p 0 - 2) ^ 2 + p 1 ^ 2 = R ^ 2 := by
      have : dist p b ^ 2 = R ^ 2 := by rw [hdb]
      rw [r2_dist_sq] at this; simpa [b] using this
    have hm2 : R ^ 2 < (p 0 - 1) ^ 2 + p 1 ^ 2 := by
      have : R ^ 2 < dist p m ^ 2 := by nlinarith [dist_nonneg (x := p) (y := m)]
      rw [r2_dist_sq] at this; simpa [m] using this
    linarith

/-- Cocircular sharpness witness: the diagonal `{(1, 1), (-1, -1)}` of the square `fourDiskRing`
is not a strict Delaunay edge. -/
theorem not_isDelaunayEdge_fourDiskRing_diag :
    ¬ IsDelaunayEdge fourDiskRing
      (WithLp.toLp 2 ![(1 : ℝ), 1]) (WithLp.toLp 2 ![(-1 : ℝ), -1]) := by
  rintro ⟨_, _, _, p, R, hR, hd1, hd3, hstr⟩
  let c₁ : R2 := WithLp.toLp 2 ![1, 1]; let c₂ : R2 := WithLp.toLp 2 ![-1, 1]
  let c₃ : R2 := WithLp.toLp 2 ![-1, -1]; let c₄ : R2 := WithLp.toLp 2 ![1, -1]
  have ne0 : ∀ a b c d : ℝ, a ≠ c → (WithLp.toLp 2 ![a, b] : R2) ≠ WithLp.toLp 2 ![c, d] :=
    fun _ _ _ _ hac h ↦ hac (congrArg (fun x : R2 ↦ x 0) h)
  have ne1 : ∀ a b c d : ℝ, b ≠ d → (WithLp.toLp 2 ![a, b] : R2) ≠ WithLp.toLp 2 ![c, d] :=
    fun _ _ _ _ hbd h ↦ hbd (congrArg (fun x : R2 ↦ x 1) h)
  have hd2 := hstr c₂ (mem_fourDiskRing.mpr (Or.inr (Or.inl rfl)))
    (ne0 (-1) 1 1 1 (by norm_num)) (ne1 (-1) 1 (-1) (-1) (by norm_num))
  have hd4 := hstr c₄ (mem_fourDiskRing.mpr (Or.inr (Or.inr (Or.inr rfl))))
    (ne1 1 (-1) 1 1 (by norm_num)) (ne0 1 (-1) (-1) (-1) (by norm_num))
  have h1 : (p 0 - 1) ^ 2 + (p 1 - 1) ^ 2 = R ^ 2 := by
    have : dist p c₁ ^ 2 = R ^ 2 := by rw [hd1]
    rwa [r2_dist_sq] at this
  have h3 : (p 0 + 1) ^ 2 + (p 1 + 1) ^ 2 = R ^ 2 := by
    have : dist p c₃ ^ 2 = R ^ 2 := by rw [hd3]
    rw [r2_dist_sq] at this; simpa [c₃, sub_neg_eq_add] using this
  have h2 : R ^ 2 < (p 0 + 1) ^ 2 + (p 1 - 1) ^ 2 := by
    have : R ^ 2 < dist p c₂ ^ 2 := by nlinarith [dist_nonneg (x := p) (y := c₂)]
    rw [r2_dist_sq] at this; simpa [c₂, sub_neg_eq_add] using this
  have h4 : R ^ 2 < (p 0 - 1) ^ 2 + (p 1 + 1) ^ 2 := by
    have : R ^ 2 < dist p c₄ ^ 2 := by nlinarith [dist_nonneg (x := p) (y := c₄)]
    rw [r2_dist_sq] at this; simpa [c₄, sub_neg_eq_add] using this
  linarith

end Witnesses
