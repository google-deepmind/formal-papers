module

public import PaperLib.Combinatorics.SimpleGraph.SemiHomogeneousTree
public import PaperLib.Probability.TreeHeatKernel.Boundary

/-!
# Boundary Measures and Generalized Poisson Kernels on Semi-Homogeneous Trees

This module develops boundary measure theory, equidistributed harmonic measures, path-arc
decompositions, and generalized Poisson (Radon–Nikodym) kernels on semi-homogeneous trees
`G : SimpleGraph V` (`IsSemiHomogeneousTree G o qPlus qMinus` with `1 ≤ qPlus`, `1 ≤ qMinus`),
reusing `TreeBoundary`, `GeodesicRay`, `rayFrom`, `treeCylinder`, `rayConfluence`, `treeBusemann`,
and `harmonicMeasure` from `PaperLib.Probability.TreeHeatKernel.Boundary` and
`PaperLib.Combinatorics.SimpleGraph.SemiHomogeneousTree`:
1. **Cylinder π-system & uniqueness**: `Set.range (treeCylinder G o)` generates
   `instMeasurableSpaceTreeBoundary G` and gives measure uniqueness from root `o`.
2. **Equidistributed measure `semiHomogeneousMeasure G o`**: transported from `Measure.infinitePi`
   on `semiHomogeneousTree qPlus qMinus` with sphere-reciprocal laws, `RootedAut`-invariance,
   uniqueness, and equality with `harmonicMeasure` when `qPlus = qMinus`.
3. **Path arcs & Poisson kernel**: `treePathArc` measures, `semiHomogeneousPoissonKernel`,
   `withDensity_semiHomogeneousPoissonKernel`, absolute continuity, and Poisson integrals.
4. **Witnesses (`semiHomogeneousTree 2 5`, `pathGraph 3`)**: cylinder measures `1`, `1/3`, `1/15`,
   dissymmetrization `(3/6) * √(5/2) ≠ 1`, `semiHomogeneousMeasure ≠ harmonicMeasure`, and empty
   boundary on `pathGraph 3`.

## Main declarations

- **Cylinder π-system**: `isPiSystem_treeCylinder`, `treeCylinder_eq_of_dist_lt`,
  `generateFrom_treeCylinder_eq`, `measure_eq_of_forall_treeCylinder_eq`.
- **Equidistributed measure**: `SphericallySymmetricRayCode`, `sphericallySymmetricRay`,
  `sphericallySymmetricRayEquiv`, `semiHomogeneousModelEquiv`, `semiHomogeneousRayEquiv`,
  `IsNonemptySemiHomogeneousTree`, `semiHomogeneousMeasure`,
  `nonempty_treeBoundary_of_isSemiHomogeneousTree`,
  `nontrivial_treeBoundary_of_isSemiHomogeneousTree`,
  `isProbabilityMeasure_semiHomogeneousMeasure`, `semiHomogeneousMeasure_treeCylinder_root`,
  `semiHomogeneousMeasure_treeCylinder`, `semiHomogeneousMeasure_treeCylinder_odd`,
  `semiHomogeneousMeasure_treeCylinder_even`, `semiHomogeneousMeasure_map_rootedAut`,
  `semiHomogeneousMeasure_eq_harmonicMeasure`,
  `semiHomogeneousMeasure_unique_of_rootedAut_invariant`.
- **Path arcs & kernel**: `treePathArc`, `semiHomogeneousMeasure_treePathArc`,
  `semiHomogeneousPoissonKernel`, `measurable_semiHomogeneousPoissonKernel`,
  `semiHomogeneousPoissonKernel_nonneg`, `semiHomogeneousPoissonKernel_pos`,
  `semiHomogeneousPoissonKernel_self`, `semiHomogeneousPoissonKernel_congr_treeBusemann`,
  `semiHomogeneousPoissonKernel_eq_div_measure`, `withDensity_semiHomogeneousPoissonKernel`,
  `semiHomogeneousMeasure_absolutelyContinuous`, `integrable_semiHomogeneousPoissonKernel`,
  `integral_semiHomogeneousPoissonKernel`, `integral_map_semiHomogeneousPoissonKernel`,
  `semiHomogeneousPoissonKernel_map`.
- **Witnesses**: `semiHomogeneousMeasure_two_five_treeCylinder_root`,
  `semiHomogeneousMeasure_two_five_treeCylinder_one`,
  `semiHomogeneousMeasure_two_five_treeCylinder_two`,
  `dissymmetrizationFactor_two_five_ne_one`, `semiHomogeneousPoissonKernel_two_five_odd_mem`,
  `semiHomogeneousMeasure_two_five_ne_harmonicMeasure`,
  `not_isNonemptySemiHomogeneousTree_pathGraph_three`.

## References

* Enrico Casadio Tarabusi, Massimo A. Picardello, *Spherical functions and spectrum of the
  Laplacian on semi-homogeneous trees*, arXiv:2208.00910 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace SimpleGraph

open MeasureTheory
open scoped ProbabilityTheory ENNReal

/-! ### 1. Cylinder π-System, Basepoint Change, and Boundary Measure Uniqueness -/

section CylinderPiSystem

variable {V : Type*} {G : SimpleGraph V}

/-- The collection of rooted cylinders `{treeCylinder G o x | x : V}` is a π-system on
`TreeBoundary G`. -/
theorem isPiSystem_treeCylinder (hG : G.IsTree) (o : V) :
    IsPiSystem (Set.range (treeCylinder G o)) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ ⟨ω, hx, hy⟩
  rw [mem_treeCylinder_iff] at hx hy
  rcases le_total (G.dist o x) (G.dist o y) with hle | hle
  · have hanc : hG.IsAncestor o x y := by
      simpa [hx, hy] using (isDownray_rayFrom hG o ω).isAncestor_of_le hle
    exact ⟨y, (Set.inter_eq_right.mpr (treeCylinder_subset_of_isAncestor hG hanc)).symm⟩
  · have hanc : hG.IsAncestor o y x := by
      simpa [hx, hy] using (isDownray_rayFrom hG o ω).isAncestor_of_le hle
    exact ⟨x, (Set.inter_eq_left.mpr (treeCylinder_subset_of_isAncestor hG hanc)).symm⟩

private lemma treeCylinder_subset_of_confluent_lt (hG : G.IsTree) {a b y : V}
    (hlt : G.dist a (hG.confluent a b y) < G.dist a y) :
    treeCylinder G a y ⊆ treeCylinder G b y := by
  intro ω hω
  rw [mem_treeCylinder_iff] at hω ⊢
  set c := hG.confluent a b y
  let r := rayFrom G a ω
  have hca : hG.IsAncestor a c y := hG.confluent_isAncestor_right a b y
  have hcb : hG.IsAncestor a c b := hG.confluent_isAncestor_left a b y
  have hrc : r (G.dist a c) = c :=
    ((isDownray_rayFrom hG a ω).unique_at_dist hlt.le (by simpa [r, hω] using hca)
      (by rw [dist_self, zero_add])).symm
  have hconf_shift : ∀ m : ℕ, hG.confluent a b (r (G.dist a c + m)) = c := fun m ↦ by
    set z := r (G.dist a c + m)
    have hcz : hG.IsAncestor a c z := by
      simpa [r, hrc] using
        (isDownray_rayFrom hG a ω).isAncestor_of_le (Nat.le_add_right (G.dist a c) m)
    set u := hG.confluent a b z
    have hdc_le : G.dist a c ≤ G.dist a u := by
      simpa [vertexLength_def] using
        hG.vertexLength_le_of_isAncestor (hG.isAncestor_confluent_iff.mpr ⟨hcb, hcz⟩)
    have hub := hG.confluent_isAncestor_left a b z
    have hdu_le : G.dist a u ≤ G.dist a c := by
      by_contra hgt
      cases m with
      | zero =>
        have hzc : z = c := by simpa [z] using hrc
        have hu_eq : u = c := by simpa [u, hzc] using hG.confluent_eq_right_of_isAncestor hcb
        have hdu_c : G.dist a u = G.dist a c := congrArg (G.dist a) hu_eq
        omega
      | succ k =>
        set s := r (G.dist a c + 1)
        have hds : G.dist a s = G.dist a c + 1 := dist_rayFrom hG a ω (G.dist a c + 1)
        have hsu : hG.IsAncestor a s u := hG.isAncestor_of_isAncestor_of_dist_le
          ((isDownray_rayFrom hG a ω).isAncestor_of_le (by omega))
          (hG.confluent_isAncestor_right a b z) (by omega)
        have hsy : hG.IsAncestor a s y := by
          simpa [s, r, hω] using
            (isDownray_rayFrom hG a ω).isAncestor_of_le (by omega : G.dist a c + 1 ≤ G.dist a y)
        have hle_sc : G.dist a s ≤ G.dist a c := by
          simpa [vertexLength_def, c] using hG.vertexLength_le_of_isAncestor
            (hG.isAncestor_confluent_iff.mpr ⟨hG.isAncestor_trans hsu hub, hsy⟩)
        rw [hds] at hle_sc; omega
    exact hG.eq_of_isAncestor_of_dist_eq hub hcb (le_antisymm hdu_le hdc_le)
  have hdist_bc : G.dist b c + G.dist a c = G.dist a b := by
    have hm0 := hG.dist_add_two_mul_dist_confluent a b c
    rw [hG.confluent_eq_right_of_isAncestor hcb] at hm0; omega
  have hdist_shift : ∀ m : ℕ, G.dist b (r (G.dist a c + m)) = G.dist b c + m := fun m ↦ by
    have hm := hG.dist_add_two_mul_dist_confluent a b (r (G.dist a c + m))
    rw [hconf_shift m, dist_rayFrom hG a ω (G.dist a c + m)] at hm; omega
  have hdown : hG.IsDownrayFrom b c (r.shift (G.dist a c)) :=
    ⟨by simpa [GeodesicRay.shift_apply] using hrc, fun m ↦ by
      rw [hG.isChild_iff_adj_and_dist_eq]
      exact ⟨by simpa [GeodesicRay.shift_apply, Nat.add_assoc] using r.adj (G.dist a c + m),
        by simp [GeodesicRay.shift_apply, Nat.add_assoc, hdist_shift (m + 1), hdist_shift m]⟩⟩
  have hgm : Quotient.mk (geodesicRaySetoid G) hdown.prepend_uniquePath.toGeodesicRay = ω := by
    rw [← quotient_mk_rayFrom G a ω]
    refine Quotient.sound ((geodesicRaySetoid_rel_iff_of_connected hG.connected).mpr <|
      (geodesicRayEquiv_iff_exists_shift_eq hG).mpr ⟨G.dist b c + 1, G.dist a c + 1, fun j ↦ ?_⟩)
    have hgt : ¬ G.dist b c + 1 + j ≤ G.dist b c := by omega
    change (if G.dist b c + 1 + j ≤ G.dist b c then _ else _) = _
    simp only [hgt, ↓reduceIte, GeodesicRay.shift_apply]; congr 1; omega
  have hby : G.dist b y = G.dist b c + (G.dist a y - G.dist a c) := by
    have hmy := hG.dist_add_two_mul_dist_confluent a b y
    change G.dist b y + 2 * G.dist a c = G.dist a b + G.dist a y at hmy
    have hle_cy : G.dist a c ≤ G.dist a y := hlt.le; omega
  have hgt_y : ¬ G.dist b y ≤ G.dist b c := by rw [hby]; omega
  rw [← rayFrom_unique hG hdown.prepend_uniquePath.1 hgm]
  change (if G.dist b y ≤ G.dist b c then _ else _) = _
  simp only [hgt_y, ↓reduceIte, GeodesicRay.shift_apply]
  have hsum : G.dist a c + (G.dist b y - G.dist b c) = G.dist a y := by
    have hle_cy : G.dist a c ≤ G.dist a y := hlt.le; rw [hby]; omega
  simpa [r, hsum] using hω

/-- Basepoint-invariance of distant cylinders: whenever `G.dist v o < G.dist v y`, the cylinder
`treeCylinder G v y` coincides with `treeCylinder G o y`. -/
theorem treeCylinder_eq_of_dist_lt (hG : G.IsTree) {o v y : V}
    (hdist : G.dist v o < G.dist v y) : treeCylinder G v y = treeCylinder G o y := by
  let c := hG.confluent v o y
  have hcv : hG.IsAncestor v c o := hG.confluent_isAncestor_left v o y
  have hvc_le : G.dist v c ≤ G.dist v o := by
    simpa [vertexLength_def] using hG.vertexLength_le_of_isAncestor hcv
  have hlt_v : G.dist v c < G.dist v y := lt_of_le_of_lt hvc_le hdist
  have hc_ne : c ≠ y := fun h ↦ by rw [h] at hlt_v; exact (lt_irrefl _) hlt_v
  have hoc_v : hG.IsAncestor o c v := by
    rw [hG.isAncestor_def, ← hG.uniquePath_reverse v o, Walk.support_reverse, List.mem_reverse]
    exact hcv
  have hoc_y : hG.IsAncestor o c y := hG.confluent_mem_uniquePath_support v o y
  have hc_comm : hG.confluent o v y = c := by
    have hm₁ := hG.dist_add_two_mul_dist_confluent v o y
    have hm₂ := hG.dist_add_two_mul_dist_confluent o v y
    have hd₂ := hG.isAncestor_iff_dist_add_dist_eq.mp hoc_v
    change G.dist o y + 2 * G.dist v c = G.dist v o + G.dist v y at hm₁
    rw [dist_comm (u := v) (v := o)] at hm₁; rw [dist_comm (u := c) (v := v)] at hd₂
    exact hG.eq_of_isAncestor_of_dist_eq (hG.confluent_isAncestor_left o v y) hoc_v (by omega)
  have hlt_o : G.dist o (hG.confluent o v y) < G.dist o y := by
    rw [hc_comm]; simpa [vertexLength_def] using hG.vertexLength_lt_of_isAncestor_ne hoc_y hc_ne
  exact Set.Subset.antisymm (treeCylinder_subset_of_confluent_lt hG hlt_v)
    (treeCylinder_subset_of_confluent_lt hG hlt_o)

/-- For any locally finite tree `G` and fixed root `o`, the cylinders `treeCylinder G o x`
(`x : V`) generate `instMeasurableSpaceTreeBoundary G`. -/
theorem generateFrom_treeCylinder_eq (hG : G.IsTree) [G.LocallyFinite] (o : V) :
    instMeasurableSpaceTreeBoundary G =
      MeasurableSpace.generateFrom (Set.range (treeCylinder G o)) := by
  refine le_antisymm (MeasurableSpace.generateFrom_le ?_) (MeasurableSpace.generateFrom_le ?_)
  · rintro _ ⟨o', x', rfl⟩
    classical
    let R := G.dist o o' + G.dist o' x' + 1
    have hdecomp : treeCylinder G o' x' =
        ⋃ z ∈ (hG.levelFinset o R).filter (fun z ↦ hG.IsAncestor o' x' z),
          treeCylinder G o z := by
      ext ω; simp only [Set.mem_iUnion, Finset.mem_filter, hG.mem_levelFinset_iff]
      constructor
      · intro hω
        let z := rayFrom G o ω R
        have hz_dist : G.dist o z = R := dist_rayFrom hG o ω R
        have hωz : ω ∈ treeCylinder G o z := by simp [z, mem_treeCylinder_iff, hz_dist]
        have hωz' : ω ∈ treeCylinder G o' z :=
          (treeCylinder_eq_of_dist_lt hG (o := o') (v := o) (y := z) (by omega)) ▸ hωz
        have hle_z : G.dist o' x' ≤ G.dist o' z := by
          have htri := hG.connected.dist_triangle (u := o) (v := o') (w := z); omega
        have hanc : hG.IsAncestor o' x' z := by
          rw [mem_treeCylinder_iff] at hω hωz'
          simpa [hω, hωz'] using (isDownray_rayFrom hG o' ω).isAncestor_of_le hle_z
        exact ⟨z, ⟨hz_dist, hanc⟩, hωz⟩
      · rintro ⟨z, ⟨_, hanc⟩, hωz⟩
        exact treeCylinder_subset_of_isAncestor hG hanc
          ((treeCylinder_eq_of_dist_lt hG (o := o') (v := o) (y := z) (by omega)) ▸ hωz)
    rw [hdecomp]
    exact Finset.measurableSet_biUnion _ fun z _ ↦
      MeasurableSpace.measurableSet_generateFrom ⟨z, rfl⟩
  · rintro _ ⟨x, rfl⟩; exact measurableSet_treeCylinder G o x

/-- Two boundary measures on a locally finite tree `G`, at least one finite, coincide whenever they
agree on all cylinders rooted at a fixed vertex `o`. -/
theorem measure_eq_of_forall_treeCylinder_eq (hG : G.IsTree) [G.LocallyFinite] (o : V)
    {μ ν : Measure (TreeBoundary G)} [IsFiniteMeasure μ]
    (h : ∀ x : V, μ (treeCylinder G o x) = ν (treeCylinder G o x)) : μ = ν :=
  ext_of_generate_finite (Set.range (treeCylinder G o)) (generateFrom_treeCylinder_eq hG o)
    (isPiSystem_treeCylinder hG o) (by rintro _ ⟨x, rfl⟩; exact h x)
    (by simpa [treeCylinder_self hG o] using h o)

end CylinderPiSystem

/-! ### 2. Canonical Equidistributed Boundary Measure `semiHomogeneousMeasure` -/

section SemiHomogeneousMeasure

/-- Coordinate ray code for `sphericallySymmetricTree deg`: an infinite choice of child indices
`Fin (deg n)` at each depth `n : ℕ`. -/
abbrev SphericallySymmetricRayCode (deg : ℕ → ℕ) := ∀ n : ℕ, Fin (deg n)

/-- Vertex sequence along the coordinate sequence `p : SphericallySymmetricRayCode deg`. -/
def sphericallySymmetricRayVertex (deg : ℕ → ℕ) (p : SphericallySymmetricRayCode deg)
    (n : ℕ) : SphericallySymmetricVertex deg :=
  ⟨List.ofFn (fun k : Fin n ↦ (p k.val).val), fun i hi ↦ by
    simp only [List.length_ofFn] at hi; rw [List.getElem_ofFn]; exact (p i).isLt⟩

theorem sphericallySymmetricRayVertex_zero (deg : ℕ → ℕ) (p : SphericallySymmetricRayCode deg) :
    sphericallySymmetricRayVertex deg p 0 = .root deg :=
  Subtype.ext (by simp [sphericallySymmetricRayVertex])

theorem sphericallySymmetricRayVertex_succ (deg : ℕ → ℕ) (p : SphericallySymmetricRayCode deg)
    (n : ℕ) :
    sphericallySymmetricRayVertex deg p (n + 1) =
      (sphericallySymmetricRayVertex deg p n).snoc (p n).val
        (by simp only [sphericallySymmetricRayVertex, List.length_ofFn]; exact (p n).isLt) := by
  refine Subtype.ext (List.ext_getElem (by simp [sphericallySymmetricRayVertex]) fun i hi₁ hi₂ ↦ ?_)
  simp only [sphericallySymmetricRayVertex, SphericallySymmetricVertex.snoc_val,
    List.length_ofFn] at hi₁ ⊢
  rw [List.getElem_ofFn]
  by_cases hlt : i < n
  · rw [List.getElem_append_left (by simpa using hlt), List.getElem_ofFn]
  · have heq : i = n := by omega
    rw [List.getElem_append_right (by simp [heq])]; subst i; simp

/-- The coordinate ray vertex sequence forms a downray from the root. -/
theorem isDownray_sphericallySymmetricRayVertex (deg : ℕ → ℕ)
    (p : SphericallySymmetricRayCode deg) :
    (isTree_sphericallySymmetricTree deg).IsDownray (.root deg)
      (sphericallySymmetricRayVertex deg p) := by
  refine ⟨sphericallySymmetricRayVertex_zero deg p, fun n ↦ ?_⟩
  rw [isChild_sphericallySymmetricTree_iff]
  exact ⟨(p n).val, by simp [sphericallySymmetricRayVertex, (p n).isLt],
    sphericallySymmetricRayVertex_succ deg p n⟩

/-- The geodesic ray in `sphericallySymmetricTree deg` associated to `p`. -/
def sphericallySymmetricRay (deg : ℕ → ℕ) (p : SphericallySymmetricRayCode deg) :
    GeodesicRay (sphericallySymmetricTree deg) :=
  (isDownray_sphericallySymmetricRayVertex deg p).toGeodesicRay

theorem sphericallySymmetricRay_def (deg : ℕ → ℕ) (p : SphericallySymmetricRayCode deg) :
    (sphericallySymmetricRay deg p : ℕ → SphericallySymmetricVertex deg) =
      sphericallySymmetricRayVertex deg p := rfl

@[simp, grind =]
theorem sphericallySymmetricRay_apply (deg : ℕ → ℕ) (p : SphericallySymmetricRayCode deg) (n : ℕ) :
    sphericallySymmetricRay deg p n = sphericallySymmetricRayVertex deg p n := rfl

private lemma rayFrom_sphericallySymmetricRay (deg : ℕ → ℕ) (p : SphericallySymmetricRayCode deg) :
    rayFrom (sphericallySymmetricTree deg) (.root deg)
      (Quotient.mk (geodesicRaySetoid _) (sphericallySymmetricRay deg p)) =
      sphericallySymmetricRay deg p :=
  rayFrom_quotient_mk_of_zero_eq (isTree_sphericallySymmetricTree deg)
    (sphericallySymmetricRayVertex_zero deg p)

/-- Bijectivity of the coordinate ray encoding on `TreeBoundary (sphericallySymmetricTree deg)`. -/
theorem sphericallySymmetricRay_bijective (deg : ℕ → ℕ) :
    Function.Bijective (fun p : SphericallySymmetricRayCode deg ↦
      Quotient.mk (geodesicRaySetoid (sphericallySymmetricTree deg))
        (sphericallySymmetricRay deg p)) := by
  constructor
  · intro p₁ p₂ heq
    have hray : ∀ n : ℕ, sphericallySymmetricRayVertex deg p₁ n =
        sphericallySymmetricRayVertex deg p₂ n := fun n ↦ by
      have h := congrArg (rayFrom (sphericallySymmetricTree deg) (.root deg)) heq
      rw [rayFrom_sphericallySymmetricRay, rayFrom_sphericallySymmetricRay] at h
      exact congrArg (fun g : GeodesicRay _ ↦ g n) h
    ext n
    have h2 := congrArg (fun x : SphericallySymmetricVertex deg ↦ x.val) (hray (n + 1))
    rw [sphericallySymmetricRayVertex_succ, sphericallySymmetricRayVertex_succ] at h2
    simp only [SphericallySymmetricVertex.snoc_val,
      congrArg (fun x : SphericallySymmetricVertex deg ↦ x.val) (hray n),
      List.append_cancel_left_eq, List.cons.injEq] at h2
    exact h2.1
  · intro ω
    let hT := isTree_sphericallySymmetricTree deg
    let r := rayFrom (sphericallySymmetricTree deg) (.root deg) ω
    have hr_child : ∀ n : ℕ,
        ∃ (k : ℕ) (hk : k < deg (r n).val.length), r (n + 1) = (r n).snoc k hk := fun n ↦
      (isChild_sphericallySymmetricTree_iff deg).mp ((isDownray_rayFrom hT (.root deg) ω).2 n)
    have hr_len : ∀ n : ℕ, (r n).val.length = n := fun n ↦ by
      rw [← dist_root_sphericallySymmetricTree deg (r n), dist_rayFrom hT (.root deg) ω n]
    let p : SphericallySymmetricRayCode deg := fun n ↦
      ⟨Classical.choose (hr_child n),
        Nat.lt_of_lt_of_eq (Classical.choose_spec (hr_child n)).1 (congrArg deg (hr_len n))⟩
    refine ⟨p, ?_⟩
    have hr_eq : ∀ n : ℕ, sphericallySymmetricRay deg p n = r n := fun n ↦ by
      induction n with
      | zero =>
        rw [sphericallySymmetricRay_apply, sphericallySymmetricRayVertex_zero,
          (rayFrom_zero hT (.root deg) ω).symm]
      | succ n ih =>
        rw [sphericallySymmetricRay_apply, sphericallySymmetricRayVertex_succ]
        refine Subtype.ext ?_
        rw [(Classical.choose_spec (hr_child n)).2, SphericallySymmetricVertex.snoc_val,
          SphericallySymmetricVertex.snoc_val]
        congr 1; exact congrArg (fun x : SphericallySymmetricVertex deg ↦ x.val) ih
    exact (congrArg (Quotient.mk (geodesicRaySetoid _)) (GeodesicRay.ext (funext hr_eq))).trans
      (quotient_mk_rayFrom (sphericallySymmetricTree deg) (.root deg) ω)

/-- Canonical bijection between coordinate sequences `SphericallySymmetricRayCode deg` and
`TreeBoundary (sphericallySymmetricTree deg)`. -/
noncomputable def sphericallySymmetricRayEquiv (deg : ℕ → ℕ) :
    SphericallySymmetricRayCode deg ≃ TreeBoundary (sphericallySymmetricTree deg) :=
  Equiv.ofBijective _ (sphericallySymmetricRay_bijective deg)

theorem sphericallySymmetricRayEquiv_def (deg : ℕ → ℕ) :
    (sphericallySymmetricRayEquiv deg :
        SphericallySymmetricRayCode deg → TreeBoundary (sphericallySymmetricTree deg)) =
      fun p ↦ Quotient.mk (geodesicRaySetoid (sphericallySymmetricTree deg))
        (sphericallySymmetricRay deg p) := rfl

@[simp, grind =]
theorem sphericallySymmetricRayEquiv_apply (deg : ℕ → ℕ) (p : SphericallySymmetricRayCode deg) :
    sphericallySymmetricRayEquiv deg p =
      Quotient.mk (geodesicRaySetoid (sphericallySymmetricTree deg))
        (sphericallySymmetricRay deg p) := rfl

private lemma preimage_sphericallySymmetricRayEquiv_treeCylinder (deg : ℕ → ℕ)
    (u : SphericallySymmetricVertex deg) :
    sphericallySymmetricRayEquiv deg ⁻¹'
        treeCylinder (sphericallySymmetricTree deg) (.root deg) u =
      Set.pi (Finset.range u.val.length : Set ℕ)
        (fun k ↦ if hk : k < u.val.length then {⟨u.val[k], u.property k hk⟩} else Set.univ) := by
  ext p
  rw [Set.mem_preimage, mem_treeCylinder_iff, sphericallySymmetricRayEquiv_apply,
    rayFrom_sphericallySymmetricRay, dist_root_sphericallySymmetricTree,
    sphericallySymmetricRay_apply, Subtype.ext_iff, sphericallySymmetricRayVertex]
  simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_range]
  constructor
  · intro heq k hk
    simp only [hk, ↓reduceDIte, Set.mem_singleton_iff]
    have hget := congrArg (fun l : List ℕ ↦ l[k]?) heq
    rw [List.getElem?_eq_getElem (by simp only [List.length_ofFn]; exact hk),
      List.getElem?_eq_getElem hk, Option.some.injEq, List.getElem_ofFn] at hget
    exact Fin.ext hget
  · intro hall
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
    simp only [List.length_ofFn] at hk₁
    have hk := hall k hk₁; simp only [hk₁, ↓reduceDIte, Set.mem_singleton_iff] at hk
    rw [List.getElem_ofFn]; exact congrArg Fin.val hk

private lemma measurable_sphericallySymmetricRayEquiv (deg : ℕ → ℕ) :
    Measurable (sphericallySymmetricRayEquiv deg) := by
  rw [generateFrom_treeCylinder_eq (isTree_sphericallySymmetricTree deg) (.root deg)]
  refine measurable_generateFrom ?_
  rintro _ ⟨u, rfl⟩; rw [preimage_sphericallySymmetricRayEquiv_treeCylinder]
  refine MeasurableSet.pi (Finset.countable_toSet _) fun k _ ↦ ?_
  by_cases hk : k < u.val.length <;> simp [hk]

/-- Definitional graph isomorphism between
`sphericallySymmetricTree (semiHomogeneousDeg qPlus qMinus)` and
`semiHomogeneousTree qPlus qMinus`. -/
def semiHomogeneousModelEquiv (qPlus qMinus : ℕ) :
    sphericallySymmetricTree (semiHomogeneousDeg qPlus qMinus) ≃g
      semiHomogeneousTree qPlus qMinus where
  toEquiv := Equiv.refl _
  map_rel_iff' := by simp [semiHomogeneousTree_def]

theorem semiHomogeneousModelEquiv_root (qPlus qMinus : ℕ) :
    semiHomogeneousModelEquiv qPlus qMinus (.root _) = .root _ := rfl

/-- Coordinate ray equivalence into `TreeBoundary (semiHomogeneousTree qPlus qMinus)`. -/
noncomputable def semiHomogeneousRayEquiv (qPlus qMinus : ℕ) :
    SphericallySymmetricRayCode (semiHomogeneousDeg qPlus qMinus) ≃
      TreeBoundary (semiHomogeneousTree qPlus qMinus) :=
  (sphericallySymmetricRayEquiv (semiHomogeneousDeg qPlus qMinus)).trans
    (TreeBoundary.measurableEquiv (isTree_sphericallySymmetricTree _)
      (semiHomogeneousModelEquiv qPlus qMinus)).toEquiv

theorem semiHomogeneousRayEquiv_def (qPlus qMinus : ℕ) :
    (semiHomogeneousRayEquiv qPlus qMinus :
        SphericallySymmetricRayCode (semiHomogeneousDeg qPlus qMinus) →
          TreeBoundary (semiHomogeneousTree qPlus qMinus)) =
      fun p ↦ TreeBoundary.measurableEquiv (isTree_sphericallySymmetricTree _)
        (semiHomogeneousModelEquiv qPlus qMinus) (sphericallySymmetricRayEquiv _ p) := rfl

@[simp, grind =]
theorem semiHomogeneousRayEquiv_apply (qPlus qMinus : ℕ)
    (p : SphericallySymmetricRayCode (semiHomogeneousDeg qPlus qMinus)) :
    semiHomogeneousRayEquiv qPlus qMinus p =
      TreeBoundary.measurableEquiv (isTree_sphericallySymmetricTree _)
        (semiHomogeneousModelEquiv qPlus qMinus) (sphericallySymmetricRayEquiv _ p) := rfl

private lemma measurable_semiHomogeneousRayEquiv (qPlus qMinus : ℕ) :
    Measurable (semiHomogeneousRayEquiv qPlus qMinus) :=
  (TreeBoundary.measurableEquiv (isTree_sphericallySymmetricTree _)
    (semiHomogeneousModelEquiv qPlus qMinus)).measurable.comp
    (measurable_sphericallySymmetricRayEquiv _)

private lemma preimage_semiHomogeneousRayEquiv_treeCylinder (qPlus qMinus : ℕ)
    (u : SemiHomogeneousVertex qPlus qMinus) :
    semiHomogeneousRayEquiv qPlus qMinus ⁻¹'
        treeCylinder (semiHomogeneousTree qPlus qMinus)
          (.root (semiHomogeneousDeg qPlus qMinus)) u =
      Set.pi (Finset.range u.val.length : Set ℕ)
        (fun k ↦ if hk : k < u.val.length then {⟨u.val[k], u.property k hk⟩} else Set.univ) := by
  change (sphericallySymmetricRayEquiv _) ⁻¹'
      (TreeBoundary.map (semiHomogeneousModelEquiv qPlus qMinus) ⁻¹'
        treeCylinder (semiHomogeneousTree qPlus qMinus) (.root _) u) = _
  have hp := preimage_map_treeCylinder (isTree_semiHomogeneousTree qPlus qMinus)
    (semiHomogeneousModelEquiv qPlus qMinus) (.root _) u
  rw [semiHomogeneousModelEquiv_root,
    show semiHomogeneousModelEquiv qPlus qMinus u = u from rfl] at hp
  rw [hp, preimage_sphericallySymmetricRayEquiv_treeCylinder]

private lemma isProbabilityMeasure_uniformFin {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (((n : ℝ≥0∞)⁻¹) • (Measure.count : Measure (Fin n))) :=
  ⟨by simp only [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin, ENat.toENNReal_coe]
      exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top n)⟩

private lemma measure_univ_rayCodeMeasure {deg : ℕ → ℕ} (hdeg : ∀ n : ℕ, 0 < deg n) :
    (Measure.infinitePi fun n : ℕ ↦
      ((deg n : ℝ≥0∞)⁻¹) • (Measure.count : Measure (Fin (deg n)))) Set.univ = 1 := by
  have hprob_each : ∀ n : ℕ, IsProbabilityMeasure
      (((deg n : ℝ≥0∞)⁻¹) • (Measure.count : Measure (Fin (deg n)))) :=
    fun n ↦ isProbabilityMeasure_uniformFin (hdeg n)
  have h := @Measure.infinitePi_pi ℕ (fun n ↦ Fin (deg n)) _ _ hprob_each ∅
    (fun _ ↦ Set.univ) (fun _ h ↦ False.elim (Finset.notMem_empty _ h))
  rw [Finset.coe_empty, Set.empty_pi, Finset.prod_empty] at h; exact h

private lemma semiHomogeneousDeg_pos {qPlus qMinus : ℕ} (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus)
    (n : ℕ) : 0 < semiHomogeneousDeg qPlus qMinus n := by
  rw [semiHomogeneousDeg_def]; split_ifs <;> omega

/-- Predicate asserting that `(G, o)` is a locally finite semi-homogeneous tree with positive
branching parameters `qPlus, qMinus ≥ 1`. -/
abbrev IsNonemptySemiHomogeneousTree {V : Type*} (G : SimpleGraph V) (o : V) : Prop :=
  ∃ (qPlus qMinus : ℕ) (lf : G.LocallyFinite),
    1 ≤ qPlus ∧ 1 ≤ qMinus ∧ @IsSemiHomogeneousTree V G lf o qPlus qMinus

theorem isNonemptySemiHomogeneousTree_def {V : Type*} (G : SimpleGraph V) (o : V) :
    IsNonemptySemiHomogeneousTree G o ↔
      ∃ (qPlus qMinus : ℕ) (lf : G.LocallyFinite),
        1 ≤ qPlus ∧ 1 ≤ qMinus ∧ @IsSemiHomogeneousTree V G lf o qPlus qMinus := Iff.rfl

/-- Witness constructor for `IsNonemptySemiHomogeneousTree G o`. -/
theorem IsSemiHomogeneousTree.isNonemptySemiHomogeneousTree {V : Type*} {G : SimpleGraph V}
    [lf : G.LocallyFinite] {o : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) :
    IsNonemptySemiHomogeneousTree G o :=
  ⟨qPlus, qMinus, lf, hqPlus, hqMinus, h⟩

/-- Every semi-homogeneous tree with `1 ≤ qPlus` and `1 ≤ qMinus` has a nonempty boundary. -/
theorem nonempty_treeBoundary_of_isSemiHomogeneousTree {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) : Nonempty (TreeBoundary G) := by
  obtain ⟨φ, -⟩ := h.exists_iso_semiHomogeneousTree
  exact ⟨TreeBoundary.map φ.symm (sphericallySymmetricRayEquiv _
    fun n ↦ ⟨0, semiHomogeneousDeg_pos hqPlus hqMinus n⟩)⟩

/-- Every semi-homogeneous tree with `1 ≤ qPlus` and `1 ≤ qMinus` has a nontrivial boundary. -/
theorem nontrivial_treeBoundary_of_isSemiHomogeneousTree {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) : Nontrivial (TreeBoundary G) := by
  obtain ⟨φ, -⟩ := h.exists_iso_semiHomogeneousTree
  let p₀ : SphericallySymmetricRayCode (semiHomogeneousDeg qPlus qMinus) :=
    fun n ↦ ⟨0, semiHomogeneousDeg_pos hqPlus hqMinus n⟩
  let p₁ : SphericallySymmetricRayCode (semiHomogeneousDeg qPlus qMinus) := fun n ↦
    match n with
    | 0 => ⟨1, by rw [semiHomogeneousDeg_zero]; omega⟩
    | n + 1 => ⟨0, semiHomogeneousDeg_pos hqPlus hqMinus (n + 1)⟩
  have hp_ne : p₀ ≠ p₁ := fun heq ↦ by
    have h0 := congrArg (fun f : SphericallySymmetricRayCode _ ↦ (f 0).val) heq; simp [p₀, p₁] at h0
  exact ⟨⟨TreeBoundary.map φ.symm (sphericallySymmetricRayEquiv _ p₀),
    TreeBoundary.map φ.symm (sphericallySymmetricRayEquiv _ p₁), fun heq ↦
      hp_ne ((sphericallySymmetricRayEquiv _).injective ((TreeBoundary.map φ.symm).injective heq))⟩⟩

/-- Canonical equidistributed Borel probability measure `ν_o` on `TreeBoundary G` centered at
`o : V`, transported from `Measure.infinitePi` on `semiHomogeneousTree qPlus qMinus`. -/
noncomputable def semiHomogeneousMeasure {V : Type*} (G : SimpleGraph V) (o : V) :
    Measure (TreeBoundary G) :=
  @dite _ (IsNonemptySemiHomogeneousTree G o) (Classical.propDecidable _)
    (fun h ↦
      let qPlus := Classical.choose h
      let qMinus := Classical.choose (Classical.choose_spec h)
      let lf := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
      let hspec : 1 ≤ qPlus ∧ 1 ≤ qMinus ∧ @IsSemiHomogeneousTree V G lf o qPlus qMinus :=
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
      let φ := Classical.choose (@IsSemiHomogeneousTree.exists_iso_semiHomogeneousTree
        V G lf o qPlus qMinus hspec.2.2)
      ((Measure.infinitePi fun n : ℕ ↦
        ((semiHomogeneousDeg qPlus qMinus n : ℝ≥0∞)⁻¹) •
          (Measure.count : Measure (Fin (semiHomogeneousDeg qPlus qMinus n)))).map
        (semiHomogeneousRayEquiv qPlus qMinus)).map
        (TreeBoundary.measurableEquiv hspec.2.2.isTree φ.symm))
    (fun _ ↦ @dite _ (Nonempty (TreeBoundary G)) (Classical.propDecidable _)
      (fun hne ↦ Measure.dirac (Classical.choice hne)) (fun _ ↦ 0))

/-- Fallback characterization of `semiHomogeneousMeasure` when
`¬ IsNonemptySemiHomogeneousTree G o`. -/
theorem semiHomogeneousMeasure_def {V : Type*} (G : SimpleGraph V) (o : V)
    (hnot : ¬ IsNonemptySemiHomogeneousTree G o) :
    semiHomogeneousMeasure G o =
      @dite _ (Nonempty (TreeBoundary G)) (Classical.propDecidable _)
        (fun hne ↦ Measure.dirac (Classical.choice hne)) (fun _ ↦ 0) := by
  rw [semiHomogeneousMeasure, dite_eq_right_of_eq_false (eq_false hnot)]

/-- `semiHomogeneousMeasure G o` is a probability measure whenever `TreeBoundary G` is nonempty. -/
instance instIsProbabilityMeasureSemiHomogeneousMeasure {V : Type*} (G : SimpleGraph V) (o : V)
    [hne : Nonempty (TreeBoundary G)] : IsProbabilityMeasure (semiHomogeneousMeasure G o) := by
  by_cases hsh : IsNonemptySemiHomogeneousTree G o
  · rw [semiHomogeneousMeasure, dite_eq_left_of_eq_true (eq_true hsh)]; dsimp only
    let qPlus := Classical.choose hsh
    let qMinus := Classical.choose (Classical.choose_spec hsh)
    let lf := Classical.choose (Classical.choose_spec (Classical.choose_spec hsh))
    let hspec : 1 ≤ qPlus ∧ 1 ≤ qMinus ∧ @IsSemiHomogeneousTree V G lf o qPlus qMinus :=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hsh))
    let φ := Classical.choose (@IsSemiHomogeneousTree.exists_iso_semiHomogeneousTree
      V G lf o qPlus qMinus hspec.2.2)
    exact ⟨by
      rw [Measure.map_apply (TreeBoundary.measurableEquiv hspec.2.2.isTree φ.symm).measurable .univ,
        Set.preimage_univ, Measure.map_apply (measurable_semiHomogeneousRayEquiv _ _) .univ,
        Set.preimage_univ, measure_univ_rayCodeMeasure (semiHomogeneousDeg_pos hspec.1 hspec.2.1)]⟩
  · rw [semiHomogeneousMeasure, dite_eq_right_of_eq_false (eq_false hsh),
      dite_eq_left_of_eq_true (eq_true hne)]; infer_instance

/-- Explicit probability-measure theorem for `semiHomogeneousMeasure G o`. -/
theorem isProbabilityMeasure_semiHomogeneousMeasure {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) :
    IsProbabilityMeasure (semiHomogeneousMeasure G o) := by
  have hne := nonempty_treeBoundary_of_isSemiHomogeneousTree h hqPlus hqMinus; infer_instance

private lemma isProbabilityMeasure_semiHomogeneousMeasure_reroot {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) (v : V) :
    IsProbabilityMeasure (semiHomogeneousMeasure G v) :=
  isProbabilityMeasure_semiHomogeneousMeasure (h.reroot v)
    (by split_ifs <;> assumption) (by split_ifs <;> assumption)

/-- Root cylinder evaluation `semiHomogeneousMeasure G o (treeCylinder G o o) = 1`. -/
theorem semiHomogeneousMeasure_treeCylinder_root {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) :
    semiHomogeneousMeasure G o (treeCylinder G o o) = 1 := by
  have hprob := isProbabilityMeasure_semiHomogeneousMeasure h hqPlus hqMinus
  rw [treeCylinder_self h.isTree, measure_univ]

private lemma modelRayMeasure_treeCylinder {qPlus qMinus : ℕ} (hqPlus : 1 ≤ qPlus)
    (hqMinus : 1 ≤ qMinus) (u : SemiHomogeneousVertex qPlus qMinus) :
    ((Measure.infinitePi fun n : ℕ ↦
        ((semiHomogeneousDeg qPlus qMinus n : ℝ≥0∞)⁻¹) •
          (Measure.count : Measure (Fin (semiHomogeneousDeg qPlus qMinus n)))).map
        (semiHomogeneousRayEquiv qPlus qMinus))
        (treeCylinder (semiHomogeneousTree qPlus qMinus)
          (.root (semiHomogeneousDeg qPlus qMinus)) u) =
      (((isTree_semiHomogeneousTree qPlus qMinus).levelFinset
        (.root (semiHomogeneousDeg qPlus qMinus)) u.val.length).card : ℝ≥0∞)⁻¹ := by
  have hprob_each : ∀ n : ℕ, IsProbabilityMeasure
      (((semiHomogeneousDeg qPlus qMinus n : ℝ≥0∞)⁻¹) •
        (Measure.count : Measure (Fin (semiHomogeneousDeg qPlus qMinus n)))) :=
    fun n ↦ isProbabilityMeasure_uniformFin (semiHomogeneousDeg_pos hqPlus hqMinus n)
  have hpi : (Measure.infinitePi fun n : ℕ ↦
        ((semiHomogeneousDeg qPlus qMinus n : ℝ≥0∞)⁻¹) •
          (Measure.count : Measure (Fin (semiHomogeneousDeg qPlus qMinus n))))
      (Set.pi (Finset.range u.val.length : Set ℕ)
        (fun k ↦ if hk : k < u.val.length then {⟨u.val[k], u.property k hk⟩} else Set.univ)) =
      ∏ k ∈ Finset.range u.val.length,
        (((semiHomogeneousDeg qPlus qMinus k : ℝ≥0∞)⁻¹) •
          (Measure.count : Measure (Fin (semiHomogeneousDeg qPlus qMinus k))))
          (if hk : k < u.val.length then {⟨u.val[k], u.property k hk⟩} else Set.univ) :=
    @Measure.infinitePi_pi ℕ (fun n ↦ Fin (semiHomogeneousDeg qPlus qMinus n)) _
      (fun n ↦ ((semiHomogeneousDeg qPlus qMinus n : ℝ≥0∞)⁻¹) •
        (Measure.count : Measure (Fin (semiHomogeneousDeg qPlus qMinus n))))
      hprob_each (Finset.range u.val.length)
      (fun k ↦ if hk : k < u.val.length then {⟨u.val[k], u.property k hk⟩} else Set.univ)
      (fun k hk ↦ by simp [Finset.mem_range.mp hk])
  rw [Measure.map_apply (measurable_semiHomogeneousRayEquiv qPlus qMinus)
      (measurableSet_treeCylinder _ _ _),
    preimage_semiHomogeneousRayEquiv_treeCylinder, hpi]
  have hterm : ∀ k ∈ Finset.range u.val.length,
      (((semiHomogeneousDeg qPlus qMinus k : ℝ≥0∞)⁻¹) •
          (Measure.count : Measure (Fin (semiHomogeneousDeg qPlus qMinus k))))
          (if hk : k < u.val.length then {⟨u.val[k], u.property k hk⟩} else Set.univ) =
        (semiHomogeneousDeg qPlus qMinus k : ℝ≥0∞)⁻¹ := fun k hk ↦ by
    simp [Finset.mem_range.mp hk]
  rw [Finset.prod_congr rfl hterm,
    ← ENNReal.prod_inv_distrib (fun _ _ _ _ _ ↦ Or.inr (ENNReal.natCast_ne_top _))]
  have hcard : ((isTree_semiHomogeneousTree qPlus qMinus).levelFinset
      (.root (semiHomogeneousDeg qPlus qMinus)) u.val.length).card =
      ∏ k ∈ Finset.range u.val.length, semiHomogeneousDeg qPlus qMinus k := by
    simpa [semiHomogeneousTree_def] using
      card_levelFinset_sphericallySymmetricTree (semiHomogeneousDeg qPlus qMinus) u.val.length
  rw [hcard]; push_cast; rfl

/-- Exact sphere-reciprocal cylinder formula on any nonempty semi-homogeneous tree:
`semiHomogeneousMeasure G o (treeCylinder G o x) = |S_G(o, d(o, x))|⁻¹`. -/
theorem semiHomogeneousMeasure_treeCylinder {V : Type*} {G : SimpleGraph V}
    [lf : G.LocallyFinite] {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) (x : V) :
    semiHomogeneousMeasure G o (treeCylinder G o x) =
      ((h.isTree.levelFinset o (G.dist o x)).card : ℝ≥0∞)⁻¹ := by
  have hsh : IsNonemptySemiHomogeneousTree G o := ⟨qPlus, qMinus, lf, hqPlus, hqMinus, h⟩
  rw [semiHomogeneousMeasure, dite_eq_left_of_eq_true (eq_true hsh)]; dsimp only
  let qPlus' := Classical.choose hsh
  let qMinus' := Classical.choose (Classical.choose_spec hsh)
  let lf' := Classical.choose (Classical.choose_spec (Classical.choose_spec hsh))
  let hspec : 1 ≤ qPlus' ∧ 1 ≤ qMinus' ∧ @IsSemiHomogeneousTree V G lf' o qPlus' qMinus' :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hsh))
  let φ := Classical.choose (@IsSemiHomogeneousTree.exists_iso_semiHomogeneousTree
    V G lf' o qPlus' qMinus' hspec.2.2)
  have hφ_root : φ o = .root (semiHomogeneousDeg qPlus' qMinus') :=
    Classical.choose_spec (@IsSemiHomogeneousTree.exists_iso_semiHomogeneousTree
      V G lf' o qPlus' qMinus' hspec.2.2)
  rw [Measure.map_apply (TreeBoundary.measurableEquiv hspec.2.2.isTree φ.symm).measurable
    (measurableSet_treeCylinder G o x)]
  have hpre : TreeBoundary.measurableEquiv hspec.2.2.isTree φ.symm ⁻¹' treeCylinder G o x =
      treeCylinder (semiHomogeneousTree qPlus' qMinus')
        (.root (semiHomogeneousDeg qPlus' qMinus')) (φ x) := by
    change TreeBoundary.map φ.symm ⁻¹' treeCylinder G o x = _
    have hp := preimage_map_treeCylinder hspec.2.2.isTree φ.symm (φ o) (φ x)
    rwa [φ.symm_apply_apply o, φ.symm_apply_apply x, hφ_root] at hp
  rw [hpre, modelRayMeasure_treeCylinder hspec.1 hspec.2.1 (φ x)]
  have hlen : (φ x).val.length = G.dist o x := by
    have hd : (sphericallySymmetricTree (semiHomogeneousDeg qPlus' qMinus')).dist
        (.root _) (φ x) = G.dist o x := by rw [← hφ_root]; exact φ.dist_eq o x
    rwa [dist_root_sphericallySymmetricTree] at hd
  have hcard_iso : ((isTree_semiHomogeneousTree qPlus' qMinus').levelFinset
      (.root (semiHomogeneousDeg qPlus' qMinus')) (φ x).val.length).card =
      (h.isTree.levelFinset o (G.dist o x)).card := by
    rw [hlen]
    refine Finset.card_bij (fun y _ ↦ φ.symm y) (fun y hy ↦ ?_)
      (fun y₁ _ y₂ _ heq ↦ φ.symm.injective heq) (fun z hz ↦ ⟨φ z, ?_, φ.symm_apply_apply z⟩)
    · rw [h.isTree.mem_levelFinset_iff]
      rw [(isTree_semiHomogeneousTree qPlus' qMinus').mem_levelFinset_iff] at hy
      rw [← φ.dist_eq o (φ.symm y), hφ_root, φ.apply_symm_apply]; exact hy
    · rw [(isTree_semiHomogeneousTree qPlus' qMinus').mem_levelFinset_iff, ← hφ_root, φ.dist_eq]
      exact h.isTree.mem_levelFinset_iff.mp hz
  congr 1; exact congrArg (fun c : ℕ ↦ ((c : ℝ≥0∞))) hcard_iso

/-- Odd-distance closed form for `semiHomogeneousMeasure G o (treeCylinder G o x)`. -/
theorem semiHomogeneousMeasure_treeCylinder_odd {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) {x : V} (hx : Odd (G.dist o x)) :
    semiHomogeneousMeasure G o (treeCylinder G o x) =
      (((qPlus + 1) * (qPlus * qMinus) ^ ((G.dist o x - 1) / 2) : ℕ) : ℝ≥0∞)⁻¹ := by
  obtain ⟨k, hk⟩ := hx
  rw [semiHomogeneousMeasure_treeCylinder h hqPlus hqMinus x, hk,
    show 2 * k + 1 - 1 = 2 * k by omega, show (2 * k) / 2 = k by omega,
    h.card_levelFinset_two_mul_add_one k]

/-- Even positive-distance closed form for `semiHomogeneousMeasure G o (treeCylinder G o x)`. -/
theorem semiHomogeneousMeasure_treeCylinder_even {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) {x : V} (hx0 : x ≠ o)
    (hx : Even (G.dist o x)) :
    semiHomogeneousMeasure G o (treeCylinder G o x) =
      (((qPlus + 1) * (qPlus * qMinus) ^ (G.dist o x / 2 - 1) * qMinus : ℕ) : ℝ≥0∞)⁻¹ := by
  obtain ⟨k, hk⟩ := hx
  rcases k with _ | k
  · exfalso; rw [add_zero] at hk; exact hx0 (h.isTree.connected.dist_eq_zero_iff.mp hk).symm
  · have hdist : G.dist o x = 2 * (k + 1) := by omega
    rw [semiHomogeneousMeasure_treeCylinder h hqPlus hqMinus x, hdist,
      show 2 * (k + 1) / 2 - 1 = k by omega, h.card_levelFinset_two_mul_succ k]

/-- Invariance of `semiHomogeneousMeasure G o` under `ψ : G.RootedAut o`. -/
theorem semiHomogeneousMeasure_map_rootedAut {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) (ψ : G.RootedAut o) :
    (semiHomogeneousMeasure G o).map (TreeBoundary.measurableEquiv h.isTree ψ.val) =
      semiHomogeneousMeasure G o := by
  have hprob := isProbabilityMeasure_semiHomogeneousMeasure h hqPlus hqMinus
  refine (measure_eq_of_forall_treeCylinder_eq h.isTree o fun x ↦ ?_).symm
  rw [Measure.map_apply (TreeBoundary.measurableEquiv h.isTree ψ.val).measurable
    (measurableSet_treeCylinder G o x)]
  have hpre : TreeBoundary.measurableEquiv h.isTree ψ.val ⁻¹' treeCylinder G o x =
      treeCylinder G o (ψ.val.symm x) := by
    change TreeBoundary.map ψ.val ⁻¹' treeCylinder G o x = _
    have hp := preimage_map_treeCylinder h.isTree ψ.val o (ψ.val.symm x)
    rwa [ψ.property, ψ.val.apply_symm_apply x] at hp
  rw [hpre, semiHomogeneousMeasure_treeCylinder h hqPlus hqMinus (ψ.val.symm x),
    semiHomogeneousMeasure_treeCylinder h hqPlus hqMinus x, show G.dist o (ψ.val.symm x) =
      G.dist o x by simpa [ψ.symm.map_root] using ψ.symm.map_dist o x]

/-- On a homogeneous `(q + 1)`-regular tree (`1 ≤ q`), `semiHomogeneousMeasure G o` coincides
with `harmonicMeasure G o`. -/
theorem semiHomogeneousMeasure_eq_harmonicMeasure {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] {q : ℕ} (hq : 1 ≤ q) (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (q + 1)) (o : V) :
    semiHomogeneousMeasure G o = harmonicMeasure G o := by
  have hsh : G.IsSemiHomogeneousTree o q q :=
    IsSemiHomogeneousTree.of_isRegularOfDegree hTree hReg o
  have hprob := isProbabilityMeasure_semiHomogeneousMeasure hsh hq hq
  refine measure_eq_of_forall_treeCylinder_eq hTree o fun x ↦ ?_
  by_cases hxo : x = o
  · subst x
    rw [semiHomogeneousMeasure_treeCylinder_root hsh hq hq,
      harmonicMeasure_treeCylinder_root G hq hTree hReg o]
  · rw [harmonicMeasure_treeCylinder G hq hTree hReg o hxo]
    rcases Nat.even_or_odd (G.dist o x) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [semiHomogeneousMeasure_treeCylinder_even hsh hq hq hxo ⟨k, hk⟩]
      rcases k with _ | k
      · exfalso; rw [add_zero] at hk; exact hxo (hTree.connected.dist_eq_zero_iff.mp hk).symm
      · have hdist : G.dist o x = 2 * (k + 1) := by omega
        rw [hdist, show 2 * (k + 1) / 2 - 1 = k by omega, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
        congr 2; ring
    · rw [semiHomogeneousMeasure_treeCylinder_odd hsh hq hq ⟨k, hk⟩, hk,
        show (2 * k + 1 - 1) / 2 = k by omega, show 2 * k + 1 - 1 = 2 * k by omega]
      congr 2; ring

/-- Uniqueness of `semiHomogeneousMeasure G o`: any `RootedAut o`-invariant Borel probability
measure on `TreeBoundary G` coincides with `semiHomogeneousMeasure G o`. -/
theorem semiHomogeneousMeasure_unique_of_rootedAut_invariant {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) {μ : Measure (TreeBoundary G)}
    [IsProbabilityMeasure μ]
    (hinv : ∀ ψ : G.RootedAut o, μ.map (TreeBoundary.measurableEquiv h.isTree ψ.val) = μ) :
    μ = semiHomogeneousMeasure G o := by
  classical
  refine measure_eq_of_forall_treeCylinder_eq h.isTree o fun x ↦ ?_
  rw [semiHomogeneousMeasure_treeCylinder h hqPlus hqMinus x]
  let n := G.dist o x
  have heq_y : ∀ y ∈ h.isTree.levelFinset o n,
      μ (treeCylinder G o y) = μ (treeCylinder G o x) := fun y hy ↦ by
    obtain ⟨ψ, hψ⟩ := h.exists_rootedAut_map_eq (h.isTree.mem_levelFinset_iff.mp hy).symm
    have hpre : TreeBoundary.measurableEquiv h.isTree ψ.val ⁻¹' treeCylinder G o y =
        treeCylinder G o x := by
      change TreeBoundary.map ψ.val ⁻¹' treeCylinder G o y = _
      have hp := preimage_map_treeCylinder h.isTree ψ.val o x; rwa [ψ.property, hψ] at hp
    conv_lhs => rw [← hinv ψ]
    rw [Measure.map_apply (TreeBoundary.measurableEquiv h.isTree ψ.val).measurable
      (measurableSet_treeCylinder G o y), hpre]
  have hsum : ∑ y ∈ h.isTree.levelFinset o n, μ (treeCylinder G o y) = 1 := by
    rw [← measure_biUnion_finset (fun y₁ hy₁ y₂ hy₂ hne ↦ disjoint_treeCylinder_of_dist_eq_of_ne
        ((h.isTree.mem_levelFinset_iff.mp hy₁).trans (h.isTree.mem_levelFinset_iff.mp hy₂).symm)
        hne) (fun y _ ↦ measurableSet_treeCylinder G o y),
      biUnion_treeCylinder_levelFinset h.isTree o n, measure_univ]
  rw [Finset.sum_congr rfl heq_y, Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard_pos : 0 < (h.isTree.levelFinset o n).card := Finset.card_pos.mpr
    ⟨rayFrom G o
        (Classical.choice (nonempty_treeBoundary_of_isSemiHomogeneousTree h hqPlus hqMinus)) n,
      h.isTree.mem_levelFinset_iff.mpr (dist_rayFrom h.isTree o _ n)⟩
  have hmul := congrArg (((h.isTree.levelFinset o n).card : ℝ≥0∞)⁻¹ * ·) hsum
  rwa [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _),
    one_mul, mul_one] at hmul

end SemiHomogeneousMeasure

/-! ### 3. Boundary Path Arcs, Absolute Continuity, and Semi-Homogeneous Poisson Kernel -/

section PathArcsAndPoissonKernel

/-- Boundary path arc `Ω_k(o, v) = {ω | rayConfluence G o ω v = k}`. -/
def treePathArc {V : Type*} (G : SimpleGraph V) (o v : V) (k : ℕ) : Set (TreeBoundary G) :=
  {ω | rayConfluence G o ω v = k}

theorem treePathArc_def {V : Type*} (G : SimpleGraph V) (o v : V) (k : ℕ) :
    treePathArc G o v k = {ω | rayConfluence G o ω v = k} := rfl

@[simp, grind =]
theorem mem_treePathArc_iff {V : Type*} (G : SimpleGraph V) (o v : V) (k : ℕ)
    (ω : TreeBoundary G) : ω ∈ treePathArc G o v k ↔ rayConfluence G o ω v = k := Iff.rfl

@[measurability]
theorem measurableSet_treePathArc {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o v : V)
    (k : ℕ) : MeasurableSet (treePathArc G o v k) :=
  measurable_rayConfluence hG o v (MeasurableSet.singleton k)

private lemma dist_start_getVert_le {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u w : V} (q : G.Walk u w) (k : ℕ) : G.dist u (q.getVert k) ≤ k := by
  induction q generalizing k with
  | nil => simp
  | @cons x y z hadj q' ih =>
    cases k with
    | zero => simp
    | succ k =>
      have htri := hconn.dist_triangle (u := x) (v := y) (w := q'.getVert k)
      rw [dist_eq_one_iff_adj.mpr hadj] at htri
      simpa [Walk.getVert_cons] using htri.trans (Nat.add_le_add_left (ih k) 1) |>.trans_eq
        (add_comm 1 k)

private lemma dist_uniquePath_getVert_eq' {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    (o v : V) {m : ℕ} (hm : m ≤ G.dist o v) : G.dist o ((hG.uniquePath o v).getVert m) = m := by
  let p := hG.uniquePath o v
  have hlen : p.length = G.dist o v := hG.uniquePath_length_eq_dist o v
  have h1 := dist_start_getVert_le hG.connected p m
  have h2 : G.dist (p.getVert m) v ≤ p.length - m := by
    have hrev := dist_start_getVert_le hG.connected p.reverse (p.length - m)
    rwa [Walk.getVert_reverse, Nat.sub_sub_self (hlen.symm ▸ hm), dist_comm] at hrev
  have hadd := hG.dist_add_dist_eq_of_mem_uniquePath_support (p.getVert_mem_support m)
  change G.dist o (p.getVert m) = m; omega

private lemma setOf_le_rayConfluence_eq {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    (o v : V) {m : ℕ} (hm : m ≤ G.dist o v) :
    {ω : TreeBoundary G | m ≤ rayConfluence G o ω v} =
      treeCylinder G o ((hG.uniquePath o v).getVert m) := by
  let p := hG.uniquePath o v
  have hm_dist : G.dist o (p.getVert m) = m := dist_uniquePath_getVert_eq' hG o v hm
  have hm_anc : hG.IsAncestor o (p.getVert m) v :=
    (hG.isAncestor_def o (p.getVert m) v).mpr (p.getVert_mem_support m)
  ext ω; change m ≤ rayConfluence G o ω v ↔ ω ∈ treeCylinder G o (p.getVert m)
  rw [le_rayConfluence_iff_isAncestor hG, mem_treeCylinder_iff, hm_dist]
  exact ⟨fun hanc ↦ hG.eq_of_isAncestor_of_dist_eq hanc hm_anc (by rw [dist_rayFrom hG, hm_dist]),
    fun heq ↦ heq ▸ hm_anc⟩

private lemma treePathArc_eq_top {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o v : V) :
    treePathArc G o v (G.dist o v) = treeCylinder G o v := by
  ext ω; rw [mem_treePathArc_iff, mem_treeCylinder_iff_le_rayConfluence hG]
  exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (rayConfluence_le_dist G o ω v) h⟩

private lemma treePathArc_eq_sdiff {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o v : V)
    {k : ℕ} (hlt : k < G.dist o v) :
    treePathArc G o v k =
      treeCylinder G o ((hG.uniquePath o v).getVert k) \
        treeCylinder G o ((hG.uniquePath o v).getVert (k + 1)) := by
  rw [← setOf_le_rayConfluence_eq hG o v hlt.le, ← setOf_le_rayConfluence_eq hG o v hlt]
  ext ω
  change rayConfluence G o ω v = k ↔ k ≤ rayConfluence G o ω v ∧ ¬ k + 1 ≤ rayConfluence G o ω v
  omega

/-- The `k = 0` path arc `Ω_0(o, v)` coincides with the reversed cylinder `Ω(v, o)`. -/
theorem treePathArc_zero_eq_treeCylinder {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    (o v : V) : treePathArc G o v 0 = treeCylinder G v o := by
  ext ω; rw [mem_treePathArc_iff, mem_treeCylinder_iff]
  constructor
  · intro h0
    have hconf : ∀ m : ℕ, hG.confluent o (rayFrom G o ω m) v = o := fun m ↦ by
      have h := rayFrom_rayConfluence_eq_confluent hG o ω v (h0 ▸ Nat.zero_le m)
      rw [h0, rayFrom_zero hG] at h; exact h.symm
    have hdist_ray : ∀ m : ℕ, G.dist v (rayFrom G o ω m) = G.dist v o + m := fun m ↦ by
      have hm := hG.dist_add_two_mul_dist_confluent o (rayFrom G o ω m) v
      rw [hconf m, dist_self, mul_zero, add_zero, dist_rayFrom hG] at hm
      rw [dist_comm (u := v) (v := rayFrom G o ω m), dist_comm (u := v) (v := o)]; omega
    have hdown : hG.IsDownrayFrom v o (rayFrom G o ω) := ⟨rayFrom_zero hG o ω, fun m ↦ by
      rw [hG.isChild_iff_adj_and_dist_eq]
      exact ⟨(rayFrom G o ω).adj m, by rw [hdist_ray (m + 1), hdist_ray m]; omega⟩⟩
    have hgm : Quotient.mk (geodesicRaySetoid G) hdown.prepend_uniquePath.toGeodesicRay = ω := by
      conv_rhs => rw [← quotient_mk_rayFrom G o ω]
      refine Quotient.sound ((geodesicRaySetoid_rel_iff_of_connected hG.connected).mpr <|
        (geodesicRayEquiv_iff_exists_shift_eq hG).mpr ⟨G.dist v o + 1, 1, fun j ↦ ?_⟩)
      have hgt : ¬ G.dist v o + 1 + j ≤ G.dist v o := by omega
      change (if G.dist v o + 1 + j ≤ G.dist v o then _ else _) = _
      simp only [hgt, ↓reduceIte]; congr 1; omega
    have hdown' : hG.IsDownray v hdown.prepend_uniquePath.toGeodesicRay := hdown.prepend_uniquePath
    rw [← rayFrom_unique hG hdown'.1 hgm]
    change (if G.dist v o ≤ G.dist v o then _ else _) = _
    simp only [le_refl, ↓reduceIte]; rw [← hG.uniquePath_length_eq_dist v o, Walk.getVert_length]
  · intro hvo; by_contra hne0
    have hdv_c₁ : G.dist v (rayFrom G o ω 1) + 1 = G.dist v o := by
      have hadd := hG.isAncestor_iff_dist_add_dist_eq.mp
        ((le_rayConfluence_iff_isAncestor hG o ω v 1).mp (Nat.one_le_iff_ne_zero.mpr hne0))
      rw [dist_rayFrom hG o ω 1, dist_comm (u := o) (v := v),
        dist_comm (u := rayFrom G o ω 1) (v := v)] at hadd; omega
    have hshift_eq : (rayFrom G v ω).shift (G.dist v o) = rayFrom G o ω := by
      refine rayFrom_unique hG (by simpa [GeodesicRay.shift_apply] using hvo) ?_
      rw [← quotient_mk_rayFrom G v ω]
      exact Quotient.sound ((geodesicRaySetoid_rel_iff_of_connected hG.connected).mpr <|
        (geodesicRayEquiv_iff_exists_shift_eq hG).mpr ⟨0, G.dist v o, fun j ↦ by simp⟩)
    have hd_ray1 : G.dist v (rayFrom G o ω 1) = G.dist v o + 1 := by
      rw [← congrArg (fun g : GeodesicRay G ↦ g 1) hshift_eq, GeodesicRay.shift_apply]
      have hde := (rayFrom G v ω).dist_eq_of_le (Nat.zero_le (G.dist v o + 1))
      have hdist_eq : G.dist v (rayFrom G v ω (G.dist v o + 1)) =
          G.dist (rayFrom G v ω 0) (rayFrom G v ω (G.dist v o + 1)) := by rw [rayFrom_zero hG v ω]
      rw [hdist_eq, hde]; omega
    omega

private lemma sqrt_div_eq_sqrt_mul_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a / b) = Real.sqrt (a * b) / b := by
  have hpos : 0 < Real.sqrt (a * b) / b := by positivity
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) hpos.le, div_pow, Real.sq_sqrt (by positivity)]
  field_simp [hb.ne']

private lemma pow_sub_two_mul_sq {x : ℝ} {k : ℕ} (hk : 2 ≤ k) :
    x ^ k = x ^ (k - 2) * x ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hk]

private lemma pow_sub_one_mul {x : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    x ^ k = x ^ (k - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel hk]

private lemma ofReal_card_levelFinset_odd {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hqPlus : 1 ≤ qPlus)
    (hqMinus : 1 ≤ qMinus) {n : ℕ} (hn : Odd n) :
    (((h.isTree.levelFinset o n).card : ℝ≥0∞)⁻¹) =
      ENNReal.ofReal (((qMinus : ℝ) / ((qPlus : ℝ) + 1)) *
        ((Real.sqrt ((qPlus : ℝ) * qMinus)) ^ n)⁻¹ * Real.sqrt ((qPlus : ℝ) / qMinus)) := by
  have hreal : ((h.isTree.levelFinset o n).card : ℝ) =
      ((qPlus : ℝ) + 1) * (Real.sqrt ((qPlus : ℝ) * qMinus)) ^ (n - 1) := by
    rw [h.card_levelFinset_center_odd_real o hn, h.degAt_of_even (v := o) (by simp)]; push_cast; rfl
  have hqp : (0 : ℝ) < qPlus := by exact_mod_cast hqPlus
  have hqm : (0 : ℝ) < qMinus := by exact_mod_cast hqMinus
  rw [← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_inv_of_pos (by rw [hreal]; positivity :
      (0 : ℝ) < ((h.isTree.levelFinset o n).card : ℝ)), hreal]
  congr 1
  rw [pow_sub_one_mul (k := n) (by obtain ⟨k, rfl⟩ := hn; omega),
    sqrt_div_eq_sqrt_mul_div hqp hqm]
  have hQ_ne : Real.sqrt ((qPlus : ℝ) * qMinus) ≠ 0 := by positivity
  have hpow_ne : (Real.sqrt ((qPlus : ℝ) * qMinus)) ^ (n - 1) ≠ 0 := by positivity
  field_simp [hQ_ne, hpow_ne]

private lemma ofReal_card_levelFinset_even {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hqPlus : 1 ≤ qPlus)
    (hqMinus : 1 ≤ qMinus) {n : ℕ} (hpos : 0 < n) (hn : Even n) :
    (((h.isTree.levelFinset o n).card : ℝ≥0∞)⁻¹) =
      ENNReal.ofReal (((qPlus : ℝ) / ((qPlus : ℝ) + 1)) *
        ((Real.sqrt ((qPlus : ℝ) * qMinus)) ^ n)⁻¹) := by
  have hreal : ((h.isTree.levelFinset o n).card : ℝ) =
      ((qPlus : ℝ) + 1) * (Real.sqrt ((qPlus : ℝ) * qMinus)) ^ (n - 2) * (qMinus : ℝ) := by
    rw [h.card_levelFinset_center_even_real o hpos hn, h.degAt_of_even (v := o) (by simp),
      h.oppDegAt_of_even (v := o) (by simp)]; push_cast; rfl
  have hqp : (0 : ℝ) < qPlus := by exact_mod_cast hqPlus
  have hqm : (0 : ℝ) < qMinus := by exact_mod_cast hqMinus
  rw [← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_inv_of_pos (by rw [hreal]; positivity :
      (0 : ℝ) < ((h.isTree.levelFinset o n).card : ℝ)), hreal]
  congr 1; obtain ⟨m, hm⟩ := hn
  rw [pow_sub_two_mul_sq (by omega : 2 ≤ n), Real.sq_sqrt (by positivity)]
  have hpow_ne : (Real.sqrt ((qPlus : ℝ) * qMinus)) ^ (n - 2) ≠ 0 := by positivity
  field_simp [hpow_ne]

/-- Exact 6-case formula for `semiHomogeneousMeasure G o (treePathArc G o v k)`
. -/
theorem semiHomogeneousMeasure_treePathArc {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) (v : V) {k : ℕ} (hk : k ≤ G.dist o v) :
    semiHomogeneousMeasure G o (treePathArc G o v k) =
      ENNReal.ofReal
        (let n := G.dist o v
         let qmean := Real.sqrt ((qPlus : ℝ) * qMinus)
         if k = 0 ∧ n = 0 then 1
         else if k = 0 then (qPlus : ℝ) / ((qPlus : ℝ) + 1)
         else if k < n then
           if Even k then ((qPlus : ℝ) - 1) / ((qPlus : ℝ) + 1) * (qmean ^ k)⁻¹
           else ((qMinus : ℝ) - 1) / ((qPlus : ℝ) + 1) * (qmean ^ k)⁻¹ *
             Real.sqrt ((qPlus : ℝ) / qMinus)
         else if Even n then ((qPlus : ℝ) / ((qPlus : ℝ) + 1)) * (qmean ^ n)⁻¹
         else ((qMinus : ℝ) / ((qPlus : ℝ) + 1)) * (qmean ^ n)⁻¹ *
           Real.sqrt ((qPlus : ℝ) / qMinus)) := by
  have hprob := isProbabilityMeasure_semiHomogeneousMeasure h hqPlus hqMinus
  let n := G.dist o v
  let p := h.isTree.uniquePath o v
  have hqp : (0 : ℝ) < qPlus := by exact_mod_cast hqPlus
  have hqm : (0 : ℝ) < qMinus := by exact_mod_cast hqMinus
  by_cases hn0 : n = 0
  · have hvo : v = o := (h.isTree.connected.dist_eq_zero_iff.mp hn0).symm
    subst v; have hk0 : k = 0 := by omega
    subst hk0; rw [show treePathArc G o o 0 = Set.univ from by ext ω; simp,
      measure_univ, G.dist_self]; simp
  · by_cases hkn : k = n
    · rw [hkn, treePathArc_eq_top h.isTree, semiHomogeneousMeasure_treeCylinder h hqPlus hqMinus v]
      rcases Nat.even_or_odd n with hev | hod
      · rw [ofReal_card_levelFinset_even h hqPlus hqMinus (Nat.pos_of_ne_zero hn0) hev]
        change ENNReal.ofReal _ = ENNReal.ofReal _
        simp only [n, hn0, and_false, ↓reduceIte, lt_self_iff_false, hev]
      · rw [ofReal_card_levelFinset_odd h hqPlus hqMinus hod]
        change ENNReal.ofReal _ = ENNReal.ofReal _
        simp only [n, hn0, and_false, ↓reduceIte, lt_self_iff_false, Nat.not_even_iff_odd.mpr hod]
    · have hlt : k < n := by omega
      have hsub : treeCylinder G o (p.getVert (k + 1)) ⊆ treeCylinder G o (p.getVert k) := by
        rw [← setOf_le_rayConfluence_eq h.isTree o v hlt,
          ← setOf_le_rayConfluence_eq h.isTree o v hk]
        exact fun _ hω ↦ Nat.le_of_succ_le hω
      rw [treePathArc_eq_sdiff h.isTree o v hlt,
        measure_sdiff hsub (measurableSet_treeCylinder G o _).nullMeasurableSet
          (measure_ne_top _ _),
        semiHomogeneousMeasure_treeCylinder h hqPlus hqMinus (p.getVert (k + 1)),
        dist_uniquePath_getVert_eq' h.isTree o v hlt]
      simp only [Nat.succ_eq_add_one]
      have hQ_ne : Real.sqrt ((qPlus : ℝ) * qMinus) ≠ 0 := by positivity
      by_cases hk0 : k = 0
      · subst hk0
        rw [Walk.getVert_zero, semiHomogeneousMeasure_treeCylinder_root h hqPlus hqMinus,
          show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp,
          ofReal_card_levelFinset_odd h hqPlus hqMinus (by decide : Odd (0 + 1)),
          ← ENNReal.ofReal_sub _ (by positivity)]
        change ENNReal.ofReal _ = ENNReal.ofReal _; simp only [n, hn0, and_false, ↓reduceIte]
        congr 1; rw [pow_one, sqrt_div_eq_sqrt_mul_div hqp hqm]; field_simp [hQ_ne]; ring
      · rw [semiHomogeneousMeasure_treeCylinder h hqPlus hqMinus (p.getVert k),
          dist_uniquePath_getVert_eq' h.isTree o v hk]
        have hpow_ne : (Real.sqrt ((qPlus : ℝ) * qMinus)) ^ k ≠ 0 := by positivity
        rcases Nat.even_or_odd k with hev | hod
        · rw [ofReal_card_levelFinset_even h hqPlus hqMinus (Nat.pos_of_ne_zero hk0) hev,
            ofReal_card_levelFinset_odd h hqPlus hqMinus (Even.add_one hev),
            ← ENNReal.ofReal_sub _ (by positivity)]
          change ENNReal.ofReal _ = ENNReal.ofReal _
          simp only [n, hk0, false_and, ↓reduceIte, hlt, hev]; congr 1
          rw [pow_succ, sqrt_div_eq_sqrt_mul_div hqp hqm]; field_simp [hpow_ne, hQ_ne]
        · rw [ofReal_card_levelFinset_odd h hqPlus hqMinus hod,
            ofReal_card_levelFinset_even h hqPlus hqMinus (Nat.succ_pos k) (Odd.add_one hod),
            ← ENNReal.ofReal_sub _ (by positivity)]
          change ENNReal.ofReal _ = ENNReal.ofReal _
          simp only [n, hk0, false_and, ↓reduceIte, hlt, Nat.not_even_iff_odd.mpr hod]; congr 1
          rw [pow_succ, sqrt_div_eq_sqrt_mul_div hqp hqm]; field_simp [hpow_ne, hQ_ne]
          rw [show Real.sqrt ((qMinus : ℝ) * qPlus) ^ 2 = qMinus * qPlus from
            Real.sq_sqrt (by positivity)]; ring

/-- The generalized semi-homogeneous Poisson kernel `K(v, o, ω)` relative to root `o` (where the
homogeneity is `qPlus`) and target vertex `v`. -/
noncomputable def semiHomogeneousPoissonKernel (qPlus qMinus : ℕ) {V : Type*}
    (G : SimpleGraph V) (o v : V) (ω : TreeBoundary G) : ℝ :=
  let base : ℝ := ((qPlus : ℝ) * (qMinus : ℝ)) ^ ((treeBusemann G o ω v : ℝ) / 2)
  if Even (G.dist o v) then base
  else (((qPlus : ℝ) + 1) / ((qMinus : ℝ) + 1)) * Real.sqrt ((qMinus : ℝ) / (qPlus : ℝ)) * base

theorem semiHomogeneousPoissonKernel_def (qPlus qMinus : ℕ) {V : Type*} (G : SimpleGraph V)
    (o v : V) (ω : TreeBoundary G) :
    semiHomogeneousPoissonKernel qPlus qMinus G o v ω =
      let base : ℝ := ((qPlus : ℝ) * (qMinus : ℝ)) ^ ((treeBusemann G o ω v : ℝ) / 2)
      if Even (G.dist o v) then base
      else
        (((qPlus : ℝ) + 1) / ((qMinus : ℝ) + 1)) * Real.sqrt ((qMinus : ℝ) / (qPlus : ℝ)) * base :=
  rfl

@[simp]
theorem semiHomogeneousPoissonKernel_even (qPlus qMinus : ℕ) {V : Type*} (G : SimpleGraph V)
    {o v : V} (hv : Even (G.dist o v)) (ω : TreeBoundary G) :
    semiHomogeneousPoissonKernel qPlus qMinus G o v ω =
      ((qPlus : ℝ) * (qMinus : ℝ)) ^ ((treeBusemann G o ω v : ℝ) / 2) := by
  simp only [semiHomogeneousPoissonKernel_def, hv, ↓reduceIte]

@[simp]
theorem semiHomogeneousPoissonKernel_odd (qPlus qMinus : ℕ) {V : Type*} (G : SimpleGraph V)
    {o v : V} (hv : Odd (G.dist o v)) (ω : TreeBoundary G) :
    semiHomogeneousPoissonKernel qPlus qMinus G o v ω =
      (((qPlus : ℝ) + 1) / ((qMinus : ℝ) + 1)) * Real.sqrt ((qMinus : ℝ) / (qPlus : ℝ)) *
        ((qPlus : ℝ) * (qMinus : ℝ)) ^ ((treeBusemann G o ω v : ℝ) / 2) := by
  simp only [semiHomogeneousPoissonKernel_def, Nat.not_even_iff_odd.mpr hv, ↓reduceIte]

@[fun_prop]
theorem measurable_semiHomogeneousPoissonKernel (qPlus qMinus : ℕ) {V : Type*}
    {G : SimpleGraph V} (hG : G.IsTree) (o v : V) :
    Measurable (semiHomogeneousPoissonKernel qPlus qMinus G o v) := by
  have hbase : Measurable (fun ω : TreeBoundary G ↦
      ((qPlus : ℝ) * (qMinus : ℝ)) ^ ((treeBusemann G o ω v : ℝ) / 2)) :=
    (measurable_of_countable (fun z : ℤ ↦ ((qPlus : ℝ) * (qMinus : ℝ)) ^ ((z : ℝ) / 2))).comp
      (measurable_treeBusemann hG o v)
  change Measurable (fun ω ↦ _)
  simp_rw [semiHomogeneousPoissonKernel_def]
  split_ifs <;> [exact hbase; exact hbase.const_mul _]

/-- Nonnegativity of `semiHomogeneousPoissonKernel`. -/
theorem semiHomogeneousPoissonKernel_nonneg (qPlus qMinus : ℕ) {V : Type*}
    (G : SimpleGraph V) (o v : V) (ω : TreeBoundary G) :
    0 ≤ semiHomogeneousPoissonKernel qPlus qMinus G o v ω := by
  rw [semiHomogeneousPoissonKernel_def]; split_ifs <;> positivity

/-- Strict positivity of `semiHomogeneousPoissonKernel` when `1 ≤ qPlus` and `1 ≤ qMinus`. -/
theorem semiHomogeneousPoissonKernel_pos {qPlus qMinus : ℕ} (hqPlus : 1 ≤ qPlus)
    (hqMinus : 1 ≤ qMinus) {V : Type*} (G : SimpleGraph V) (o v : V) (ω : TreeBoundary G) :
    0 < semiHomogeneousPoissonKernel qPlus qMinus G o v ω := by
  rw [semiHomogeneousPoissonKernel_def]
  have hqp : (0 : ℝ) < qPlus := by exact_mod_cast hqPlus
  have hqm : (0 : ℝ) < qMinus := by exact_mod_cast hqMinus
  split_ifs <;> positivity

theorem semiHomogeneousPoissonKernel_self (qPlus qMinus : ℕ) {V : Type*}
    (G : SimpleGraph V) (o : V) (ω : TreeBoundary G) :
    semiHomogeneousPoissonKernel qPlus qMinus G o o ω = 1 := by
  rw [semiHomogeneousPoissonKernel_even qPlus qMinus G (by simp), treeBusemann_self]; simp

/-- Horosphere invariance: `semiHomogeneousPoissonKernel` depends only on `treeBusemann G o ω v`. -/
theorem semiHomogeneousPoissonKernel_congr_treeBusemann (qPlus qMinus : ℕ) {V : Type*}
    (G : SimpleGraph V) (o : V) {v₁ v₂ : V} {ω₁ ω₂ : TreeBoundary G}
    (hbus : treeBusemann G o ω₁ v₁ = treeBusemann G o ω₂ v₂) :
    semiHomogeneousPoissonKernel qPlus qMinus G o v₁ ω₁ =
      semiHomogeneousPoissonKernel qPlus qMinus G o v₂ ω₂ := by
  have hpar : Even (G.dist o v₁) ↔ Even (G.dist o v₂) := by
    have hdef := hbus; rw [treeBusemann_def, treeBusemann_def] at hdef
    simp only [Nat.even_iff]; omega
  rw [semiHomogeneousPoissonKernel_def, semiHomogeneousPoissonKernel_def, hbus]
  by_cases hv₁ : Even (G.dist o v₁)
  · simp [hv₁, hpar.mp hv₁]
  · simp [hv₁, (not_congr hpar).mp hv₁]

/-- Isomorphism invariance of `semiHomogeneousPoissonKernel`. -/
theorem semiHomogeneousPoissonKernel_map (qPlus qMinus : ℕ) {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (hH : H.IsTree) (φ : G ≃g H) (o v : V)
    (ω : TreeBoundary G) :
    semiHomogeneousPoissonKernel qPlus qMinus H (φ o) (φ v) (TreeBoundary.map φ ω) =
      semiHomogeneousPoissonKernel qPlus qMinus G o v ω := by
  rw [semiHomogeneousPoissonKernel_def, semiHomogeneousPoissonKernel_def,
    treeBusemann_map hH φ o ω v, φ.dist_eq]

private lemma card_levelFinset_center_real_gt_zero {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hqPlus : 1 ≤ qPlus)
    (hqMinus : 1 ≤ qMinus) (v : V) {m : ℕ} (hm : 0 < m) :
    (0 : ℝ) < ((h.isTree.levelFinset v m).card : ℝ) := by
  have hqp : (0 : ℝ) < qPlus := by exact_mod_cast hqPlus
  have hqm : (0 : ℝ) < qMinus := by exact_mod_cast hqMinus
  rcases Nat.even_or_odd m with hev | hod
  · rw [h.card_levelFinset_center_even_real v hm hev]
    have ho_pos : (0 : ℝ) < h.oppDegAt v := by
      rcases Nat.even_or_odd (G.dist o v) with hd | hd
      · rw [h.oppDegAt_of_even hd]; exact hqm
      · rw [h.oppDegAt_of_odd hd]; exact hqp
    positivity
  · rw [h.card_levelFinset_center_odd_real v hod]; positivity

private lemma poissonKernel_eval_busemann_eq {qPlus qMinus : ℕ} (hqPlus : 1 ≤ qPlus)
    (hqMinus : 1 ≤ qMinus) {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o v y : V} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hyn : 0 < G.dist o y) (hym : 0 < G.dist v y)
    {ω : TreeBoundary G} (hbus : treeBusemann G o ω v = (G.dist o y : ℤ) - (G.dist v y : ℤ)) :
    ENNReal.ofReal (semiHomogeneousPoissonKernel qPlus qMinus G o v ω) *
        ((h.isTree.levelFinset o (G.dist o y)).card : ℝ≥0∞)⁻¹ =
      ((h.isTree.levelFinset v (G.dist v y)).card : ℝ≥0∞)⁻¹ := by
  set n := G.dist o y; set m := G.dist v y; set d := G.dist o v
  have hqp : (0 : ℝ) < qPlus := by exact_mod_cast hqPlus
  have hqm : (0 : ℝ) < qMinus := by exact_mod_cast hqMinus
  have hQ_pos : 0 < Real.sqrt ((qPlus : ℝ) * qMinus) := Real.sqrt_pos.mpr (mul_pos hqp hqm)
  have hpar_sum : (m : ℤ) % 2 = ((d : ℤ) + (n : ℤ)) % 2 := by
    have hm_id := h.isTree.dist_add_two_mul_dist_confluent o v y
    change m + 2 * G.dist o (h.isTree.confluent o v y) = d + n at hm_id; omega
  have hrpow : ((qPlus : ℝ) * qMinus) ^ ((treeBusemann G o ω v : ℝ) / 2) =
      (Real.sqrt ((qPlus : ℝ) * qMinus)) ^ n / (Real.sqrt ((qPlus : ℝ) * qMinus)) ^ m := by
    rw [hbus]
    conv_lhs =>
      rw [(Real.sq_sqrt (by positivity) : Real.sqrt ((qPlus : ℝ) * qMinus) ^ 2 = _).symm,
        ← Real.rpow_natCast (Real.sqrt _) 2, ← Real.rpow_mul hQ_pos.le]
    have hexp : (2 : ℝ) * ((↑((n : ℤ) - (m : ℤ)) : ℝ) / 2) = (n : ℝ) - (m : ℝ) := by
      push_cast; ring
    rw [Nat.cast_ofNat, hexp, Real.rpow_sub hQ_pos, Real.rpow_natCast, Real.rpow_natCast]
  have hcard_o_pos := card_levelFinset_center_real_gt_zero h hqPlus hqMinus o hyn
  have hcard_v_pos := card_levelFinset_center_real_gt_zero h hqPlus hqMinus v hym
  have hmul_real : semiHomogeneousPoissonKernel qPlus qMinus G o v ω *
      ((h.isTree.levelFinset o n).card : ℝ)⁻¹ = ((h.isTree.levelFinset v m).card : ℝ)⁻¹ := by
    refine (mul_inv_eq_iff_eq_mul₀ hcard_o_pos.ne').mpr
      ((eq_inv_mul_iff_mul_eq₀ hcard_v_pos.ne').mpr ?_)
    have hsqrt_div : Real.sqrt ((qMinus : ℝ) / qPlus) = Real.sqrt ((qPlus : ℝ) * qMinus) / qPlus :=
      by rw [mul_comm (qPlus : ℝ) qMinus]; exact sqrt_div_eq_sqrt_mul_div hqm hqp
    have hQ_ne : Real.sqrt ((qPlus : ℝ) * qMinus) ≠ 0 := hQ_pos.ne'
    rcases Nat.even_or_odd d with hd | hd
    · rw [semiHomogeneousPoissonKernel_even qPlus qMinus G hd ω, hrpow]
      have hpar_nm : Even n ↔ Even m := by simp only [Nat.even_iff] at hd ⊢; omega
      rcases Nat.even_or_odd n with hn | hn
      · have hm := hpar_nm.mp hn
        rw [h.card_levelFinset_center_even_real o hyn hn, h.card_levelFinset_center_even_real v hym
            hm, h.degAt_of_even (v := o) (by simp), h.oppDegAt_of_even (v := o) (by simp),
          h.degAt_of_even hd, h.oppDegAt_of_even hd,
          pow_sub_two_mul_sq (by obtain ⟨k, hk⟩ := hn; omega : 2 ≤ n),
          pow_sub_two_mul_sq (by obtain ⟨k, hk⟩ := hm; omega : 2 ≤ m)]
        push_cast; have hQm2 : Real.sqrt ((qPlus : ℝ) * qMinus) ^ (m - 2) ≠ 0 := by positivity
        field_simp [hQm2, hQ_ne]
      · have hm : Odd m :=
          Nat.not_even_iff_odd.mp ((not_congr hpar_nm).mp (Nat.not_even_iff_odd.mpr hn))
        rw [h.card_levelFinset_center_odd_real o hn, h.card_levelFinset_center_odd_real v hm,
          h.degAt_of_even (v := o) (by simp), h.degAt_of_even hd,
          pow_sub_one_mul (by omega : 1 ≤ n), pow_sub_one_mul (by omega : 1 ≤ m)]
        push_cast; have hQm1 : Real.sqrt ((qPlus : ℝ) * qMinus) ^ (m - 1) ≠ 0 := by positivity
        field_simp [hQm1, hQ_ne]
    · rw [semiHomogeneousPoissonKernel_odd qPlus qMinus G hd ω, hrpow, hsqrt_div]
      have hpar_nm : Even n ↔ Odd m := by simp only [Nat.even_iff, Nat.odd_iff] at hd ⊢; omega
      rcases Nat.even_or_odd n with hn | hn
      · have hm := hpar_nm.mp hn
        rw [h.card_levelFinset_center_even_real o hyn hn, h.card_levelFinset_center_odd_real v hm,
          h.degAt_of_even (v := o) (by simp), h.oppDegAt_of_even (v := o) (by simp),
          h.degAt_of_odd hd, pow_sub_two_mul_sq (by obtain ⟨k, hk⟩ := hn; omega : 2 ≤ n),
          pow_sub_one_mul (by omega : 1 ≤ m)]
        push_cast; have hQm1 : Real.sqrt ((qPlus : ℝ) * qMinus) ^ (m - 1) ≠ 0 := by positivity
        field_simp [hQm1, hQ_ne]
        rw [show Real.sqrt ((qMinus : ℝ) * qPlus) ^ 2 = qMinus * qPlus from Real.sq_sqrt
          (by positivity)]
      · have hm : Even m := Nat.not_odd_iff_even.mp (hpar_nm.not.mp (Nat.not_even_iff_odd.mpr hn))
        rw [h.card_levelFinset_center_odd_real o hn, h.card_levelFinset_center_even_real v hym hm,
          h.degAt_of_even (v := o) (by simp), h.degAt_of_odd hd, h.oppDegAt_of_odd hd,
          pow_sub_one_mul (by omega : 1 ≤ n),
          pow_sub_two_mul_sq (by obtain ⟨k, hk⟩ := hm; omega : 2 ≤ m)]
        push_cast; have hQm2 : Real.sqrt ((qPlus : ℝ) * qMinus) ^ (m - 2) ≠ 0 := by positivity
        field_simp [hQm2]
  have hof := congrArg ENNReal.ofReal hmul_real
  rw [ENNReal.ofReal_mul (semiHomogeneousPoissonKernel_nonneg qPlus qMinus G o v ω),
    ENNReal.ofReal_inv_of_pos hcard_o_pos, ENNReal.ofReal_inv_of_pos hcard_v_pos,
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast] at hof
  exact hof

/-- Radon–Nikodym density theorem: for every vertex `v`, `semiHomogeneousMeasure G v` equals
`semiHomogeneousMeasure G o` weighted by `semiHomogeneousPoissonKernel qPlus qMinus G o v`. -/
theorem withDensity_semiHomogeneousPoissonKernel {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) (v : V) :
    semiHomogeneousMeasure G v =
      (semiHomogeneousMeasure G o).withDensity
        (fun ω ↦ ENNReal.ofReal (semiHomogeneousPoissonKernel qPlus qMinus G o v ω)) := by
  classical
  have hprob_o := isProbabilityMeasure_semiHomogeneousMeasure h hqPlus hqMinus
  have hprob_v := isProbabilityMeasure_semiHomogeneousMeasure_reroot h hqPlus hqMinus v
  refine measure_eq_of_forall_treeCylinder_eq h.isTree v fun x ↦ ?_
  let R := G.dist v x + 2 * G.dist o v + 1
  let S := (h.isTree.levelFinset v R).filter (fun y ↦ h.isTree.IsAncestor v x y)
  have hdecomp : treeCylinder G v x = ⋃ y ∈ S, treeCylinder G v y := by
    ext ω; simp only [Set.mem_iUnion, Finset.mem_filter, S, h.isTree.mem_levelFinset_iff]
    constructor
    · intro hω
      let y := rayFrom G v ω R
      have hy_dist : G.dist v y = R := dist_rayFrom h.isTree v ω R
      have hanc : h.isTree.IsAncestor v x y := by
        rw [mem_treeCylinder_iff] at hω
        simpa [y, hω] using (isDownray_rayFrom h.isTree v ω).isAncestor_of_le
          (show G.dist v x ≤ R by dsimp [R]; omega)
      exact ⟨y, ⟨hy_dist, hanc⟩, by simp [y, mem_treeCylinder_iff, hy_dist]⟩
    · rintro ⟨y, ⟨_, hanc⟩, hωy⟩; exact treeCylinder_subset_of_isAncestor h.isTree hanc hωy
  have hdisj : (S : Set V).PairwiseDisjoint (treeCylinder G v) := fun y₁ hy₁ y₂ hy₂ hne ↦ by
    have hd₁ := h.isTree.mem_levelFinset_iff.mp (Finset.mem_filter.mp hy₁).1
    have hd₂ := h.isTree.mem_levelFinset_iff.mp (Finset.mem_filter.mp hy₂).1
    exact disjoint_treeCylinder_of_dist_eq_of_ne (hd₁.trans hd₂.symm) hne
  rw [hdecomp, measure_biUnion_finset hdisj (fun y _ ↦ measurableSet_treeCylinder G v y),
    measure_biUnion_finset hdisj (fun y _ ↦ measurableSet_treeCylinder G v y)]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hy_dist : G.dist v y = R := h.isTree.mem_levelFinset_iff.mp (Finset.mem_filter.mp hy).1
  have hlt_vo : G.dist v o < G.dist v y := by rw [hy_dist, dist_comm]; dsimp [R]; omega
  have hle_ov : G.dist o v ≤ G.dist o y := by
    have htri := h.isTree.connected.dist_triangle (u := v) (v := o) (w := y)
    rw [hy_dist, dist_comm (u := v) (v := o)] at htri; dsimp [R] at htri; omega
  have hcy_eq : treeCylinder G v y = treeCylinder G o y :=
    treeCylinder_eq_of_dist_lt h.isTree hlt_vo
  have hy_nonempty : (treeCylinder G o y).Nonempty := by
    obtain ⟨φ, hφ⟩ := h.exists_iso_semiHomogeneousTree
    let u := φ y
    let p : SphericallySymmetricRayCode (semiHomogeneousDeg qPlus qMinus) := fun k ↦
      if hk : k < u.val.length then ⟨u.val[k], u.property k hk⟩
      else ⟨0, semiHomogeneousDeg_pos hqPlus hqMinus k⟩
    have hp_mem : semiHomogeneousRayEquiv qPlus qMinus p ∈
        treeCylinder (semiHomogeneousTree qPlus qMinus) (.root _) u := by
      rw [← Set.mem_preimage, preimage_semiHomogeneousRayEquiv_treeCylinder]
      intro k hk; simp [p, Finset.mem_range.mp hk]
    have hpre : TreeBoundary.map φ.symm ⁻¹' treeCylinder G o y =
        treeCylinder (semiHomogeneousTree qPlus qMinus) (.root _) u := by
      have hp := preimage_map_treeCylinder h.isTree φ.symm (φ o) (φ y)
      rwa [φ.symm_apply_apply o, φ.symm_apply_apply y, hφ] at hp
    exact ⟨TreeBoundary.map φ.symm (semiHomogeneousRayEquiv qPlus qMinus p),
      Set.mem_preimage.mp (hpre.symm ▸ hp_mem)⟩
  obtain ⟨ω₀, hω₀⟩ := hy_nonempty
  have hq1 : 1 ≤ if Even (G.dist o v) then qPlus else qMinus := by split_ifs <;> assumption
  have hq2 : 1 ≤ if Even (G.dist o v) then qMinus else qPlus := by split_ifs <;> assumption
  rw [semiHomogeneousMeasure_treeCylinder (h.reroot v) hq1 hq2 y, hcy_eq,
    withDensity_apply _ (measurableSet_treeCylinder G o y)]
  have hlin : ∫⁻ ω in treeCylinder G o y,
      ENNReal.ofReal (semiHomogeneousPoissonKernel qPlus qMinus G o v ω)
        ∂semiHomogeneousMeasure G o =
      ∫⁻ _ in treeCylinder G o y,
        ENNReal.ofReal (semiHomogeneousPoissonKernel qPlus qMinus G o v ω₀)
          ∂semiHomogeneousMeasure G o :=
    setLIntegral_congr_fun (measurableSet_treeCylinder G o y) fun ω hω ↦
      congrArg ENNReal.ofReal (semiHomogeneousPoissonKernel_congr_treeBusemann qPlus qMinus G o
        ((treeBusemann_eq_of_mem_treeCylinder h.isTree hle_ov hω).trans
          (treeBusemann_eq_of_mem_treeCylinder h.isTree hle_ov hω₀).symm))
  rw [hlin, setLIntegral_const, semiHomogeneousMeasure_treeCylinder h hqPlus hqMinus y]
  have hyn : 0 < G.dist o y := by
    have htri := h.isTree.connected.dist_triangle (u := v) (v := o) (w := y)
    rw [hy_dist, dist_comm (u := v) (v := o)] at htri; dsimp [R] at htri; omega
  exact (poissonKernel_eval_busemann_eq hqPlus hqMinus h hyn
    (by rw [hy_dist]; dsimp [R]; omega)
    (treeBusemann_eq_of_mem_treeCylinder h.isTree hle_ov hω₀)).symm

/-- Absolute continuity `semiHomogeneousMeasure G v ≪ semiHomogeneousMeasure G o`. -/
theorem semiHomogeneousMeasure_absolutelyContinuous {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) (v : V) :
    semiHomogeneousMeasure G v ≪ semiHomogeneousMeasure G o := by
  rw [withDensity_semiHomogeneousPoissonKernel h hqPlus hqMinus v]
  exact withDensity_absolutelyContinuous _ _

/-- Exact Radon–Nikodym quotient formula for `semiHomogeneousPoissonKernel` on any path arc
`treePathArc G o v k` of positive `ν_o`-measure. -/
theorem semiHomogeneousPoissonKernel_eq_div_measure {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) (v : V) (k : ℕ) {ω : TreeBoundary G}
    (hω : ω ∈ treePathArc G o v k)
    (hne : semiHomogeneousMeasure G o (treePathArc G o v k) ≠ 0) :
    semiHomogeneousPoissonKernel qPlus qMinus G o v ω =
      (semiHomogeneousMeasure G v).real (treePathArc G o v k) /
        (semiHomogeneousMeasure G o).real (treePathArc G o v k) := by
  have hprob_o := isProbabilityMeasure_semiHomogeneousMeasure h hqPlus hqMinus
  have hprob_v := isProbabilityMeasure_semiHomogeneousMeasure_reroot h hqPlus hqMinus v
  have hmeas_arc : MeasurableSet (treePathArc G o v k) := measurableSet_treePathArc h.isTree o v k
  have hconst : ∀ ω' ∈ treePathArc G o v k,
      ENNReal.ofReal (semiHomogeneousPoissonKernel qPlus qMinus G o v ω') =
        ENNReal.ofReal (semiHomogeneousPoissonKernel qPlus qMinus G o v ω) := fun ω' hω' ↦
    congrArg ENNReal.ofReal (semiHomogeneousPoissonKernel_congr_treeBusemann qPlus qMinus G o (by
      rw [mem_treePathArc_iff] at hω hω'; simp only [treeBusemann_def, hω, hω']))
  have hmv : semiHomogeneousMeasure G v (treePathArc G o v k) =
      ENNReal.ofReal (semiHomogeneousPoissonKernel qPlus qMinus G o v ω) *
        semiHomogeneousMeasure G o (treePathArc G o v k) := by
    rw [withDensity_semiHomogeneousPoissonKernel h hqPlus hqMinus v,
      withDensity_apply _ hmeas_arc, setLIntegral_congr_fun hmeas_arc hconst, setLIntegral_const]
  have hreal_eq : (semiHomogeneousMeasure G v).real (treePathArc G o v k) =
      semiHomogeneousPoissonKernel qPlus qMinus G o v ω *
        (semiHomogeneousMeasure G o).real (treePathArc G o v k) := by
    rw [Measure.real, Measure.real, hmv, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (semiHomogeneousPoissonKernel_nonneg qPlus qMinus G o v ω)]
  exact (eq_div_iff (by
    rw [Measure.real]; exact ENNReal.toReal_ne_zero.mpr ⟨hne, measure_ne_top _ _⟩)).mpr
    hreal_eq.symm

private lemma lintegral_semiHomogeneousPoissonKernel_univ {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) (v : V) :
    ∫⁻ ω, ENNReal.ofReal (semiHomogeneousPoissonKernel qPlus qMinus G o v ω)
        ∂semiHomogeneousMeasure G o = 1 := by
  have hprob_v := isProbabilityMeasure_semiHomogeneousMeasure_reroot h hqPlus hqMinus v
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← withDensity_semiHomogeneousPoissonKernel h hqPlus hqMinus v, measure_univ]

/-- Integrability of `semiHomogeneousPoissonKernel qPlus qMinus G o v`. -/
theorem integrable_semiHomogeneousPoissonKernel {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) (v : V) :
    Integrable (semiHomogeneousPoissonKernel qPlus qMinus G o v) (semiHomogeneousMeasure G o) := by
  refine ⟨(measurable_semiHomogeneousPoissonKernel qPlus qMinus h.isTree o v).aestronglyMeasurable,
    ?_⟩
  rw [hasFiniteIntegral_iff_eNorm,
    show (fun ω ↦ ‖semiHomogeneousPoissonKernel qPlus qMinus G o v ω‖ₑ) =
      (fun ω ↦ ENNReal.ofReal (semiHomogeneousPoissonKernel qPlus qMinus G o v ω)) from
      funext fun ω ↦ by rw [Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (semiHomogeneousPoissonKernel_nonneg _ _ _ _ _ _)],
    lintegral_semiHomogeneousPoissonKernel_univ h hqPlus hqMinus v]
  exact ENNReal.one_lt_top

/-- Total mass identity: `∫ ω, semiHomogeneousPoissonKernel qPlus qMinus G o v ω ∂ν_o = 1`. -/
theorem integral_semiHomogeneousPoissonKernel {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) (v : V) :
    ∫ ω, semiHomogeneousPoissonKernel qPlus qMinus G o v ω ∂(semiHomogeneousMeasure G o) = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (semiHomogeneousPoissonKernel_nonneg qPlus qMinus G o v))
      (measurable_semiHomogeneousPoissonKernel qPlus qMinus h.isTree o v).aestronglyMeasurable,
    lintegral_semiHomogeneousPoissonKernel_univ h hqPlus hqMinus v]; simp

/-- Poisson transform integral identity:
`∫ ω, f ω ∂ν_v = ∫ ω, K(v, o, ω) • f ω ∂ν_o`. -/
theorem integral_map_semiHomogeneousPoissonKernel {V E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : SimpleGraph V} [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus)
    (v : V) (f : TreeBoundary G → E) :
    ∫ ω, f ω ∂(semiHomogeneousMeasure G v) =
      ∫ ω, semiHomogeneousPoissonKernel qPlus qMinus G o v ω • f ω
        ∂(semiHomogeneousMeasure G o) := by
  rw [withDensity_semiHomogeneousPoissonKernel h hqPlus hqMinus v,
    integral_withDensity_eq_integral_toReal_smul
      ((measurable_semiHomogeneousPoissonKernel qPlus qMinus h.isTree o v).ennreal_ofReal)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (semiHomogeneousPoissonKernel_nonneg _ _ _ _ _ _)])

end PathArcsAndPoissonKernel

/-! ### 4. Concrete Witnesses on `semiHomogeneousTree 2 5` and `pathGraph 3` -/

section Witnesses

/-- Canonical root of `semiHomogeneousTree 2 5`. -/
abbrev shRoot25 : SemiHomogeneousVertex 2 5 := SphericallySymmetricVertex.root _

/-- Canonical depth-`1` child of `shRoot25` in `semiHomogeneousTree 2 5`. -/
def shChildOne25 : SemiHomogeneousVertex 2 5 := shRoot25.snoc 0 (by decide)

theorem shChildOne25_def : shChildOne25 = shRoot25.snoc 0 (by decide) := rfl

/-- Canonical depth-`2` child of `shChildOne25` in `semiHomogeneousTree 2 5`. -/
def shChildTwo25 : SemiHomogeneousVertex 2 5 := shChildOne25.snoc 0 (by decide)

theorem shChildTwo25_def : shChildTwo25 = shChildOne25.snoc 0 (by decide) := rfl

private lemma dist_shChildOne25 : (semiHomogeneousTree 2 5).dist shRoot25 shChildOne25 = 1 := by
  rw [semiHomogeneousTree_def, dist_root_sphericallySymmetricTree]; rfl

/-- On `semiHomogeneousTree 2 5`, the root cylinder has measure `1`. -/
theorem semiHomogeneousMeasure_two_five_treeCylinder_root :
    semiHomogeneousMeasure (semiHomogeneousTree 2 5) shRoot25
      (treeCylinder (semiHomogeneousTree 2 5) shRoot25 shRoot25) = 1 :=
  semiHomogeneousMeasure_treeCylinder_root isSemiHomogeneousTree_two_five (by omega) (by omega)

/-- On `semiHomogeneousTree 2 5`, a depth-`1` cylinder has measure `1 / 3`. -/
theorem semiHomogeneousMeasure_two_five_treeCylinder_one :
    semiHomogeneousMeasure (semiHomogeneousTree 2 5) shRoot25
      (treeCylinder (semiHomogeneousTree 2 5) shRoot25 shChildOne25) = (3 : ℝ≥0∞)⁻¹ := by
  rw [semiHomogeneousMeasure_treeCylinder_odd isSemiHomogeneousTree_two_five (by omega) (by omega)
    (by rw [dist_shChildOne25]; exact odd_one), dist_shChildOne25]; norm_num

/-- On `semiHomogeneousTree 2 5`, a depth-`2` cylinder has measure `1 / 15`. -/
theorem semiHomogeneousMeasure_two_five_treeCylinder_two :
    semiHomogeneousMeasure (semiHomogeneousTree 2 5) shRoot25
      (treeCylinder (semiHomogeneousTree 2 5) shRoot25 shChildTwo25) = (15 : ℝ≥0∞)⁻¹ := by
  have hd : (semiHomogeneousTree 2 5).dist shRoot25 shChildTwo25 = 2 := by
    rw [semiHomogeneousTree_def, dist_root_sphericallySymmetricTree]; rfl
  rw [semiHomogeneousMeasure_treeCylinder_even isSemiHomogeneousTree_two_five (by omega) (by omega)
    (fun heq ↦ by rw [heq, dist_self] at hd; omega) (by rw [hd]; exact even_two), hd]; norm_num

/-- Dissymmetrization witness: on `(2, 5)` the odd-layer
prefactor `(2 + 1) / (5 + 1) * √(5 / 2)` is not `1`. -/
theorem dissymmetrizationFactor_two_five_ne_one :
    (((2 : ℝ) + 1) / ((5 : ℝ) + 1)) * Real.sqrt ((5 : ℝ) / 2) ≠ 1 := by
  intro heq; have hsq := congrArg (fun x : ℝ ↦ x ^ 2) heq
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

/-- Exact odd-neighbor Poisson kernel evaluation on `semiHomogeneousTree 2 5`: on
`treeCylinder _ shRoot25 shChildOne25`, the kernel equals `5 / 2` (different from `√10`). -/
theorem semiHomogeneousPoissonKernel_two_five_odd_mem {ω : TreeBoundary (semiHomogeneousTree 2 5)}
    (hω : ω ∈ treeCylinder (semiHomogeneousTree 2 5) shRoot25 shChildOne25) :
    semiHomogeneousPoissonKernel 2 5 (semiHomogeneousTree 2 5) shRoot25 shChildOne25 ω = 5 / 2 := by
  rw [semiHomogeneousPoissonKernel_odd 2 5 _ (by rw [dist_shChildOne25]; exact odd_one),
    show treeBusemann (semiHomogeneousTree 2 5) shRoot25 ω shChildOne25 = 1 by
      rw [treeBusemann_eq_of_mem_treeCylinder (isTree_semiHomogeneousTree 2 5) le_rfl hω,
        dist_self, dist_shChildOne25]; omega,
    show (((2 : ℕ) : ℝ) * ((5 : ℕ) : ℝ)) ^ (((1 : ℤ) : ℝ) / 2) = Real.sqrt (10 : ℝ) by
      norm_num [Real.sqrt_eq_rpow], sqrt_div_eq_sqrt_mul_div (by norm_num) (by norm_num),
    show ((5 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) = 10 by norm_num]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]

/-- Separation witness: on `semiHomogeneousTree 2 5`, `semiHomogeneousMeasure` differs from the
homogeneous fallback `harmonicMeasure`. -/
theorem semiHomogeneousMeasure_two_five_ne_harmonicMeasure :
    semiHomogeneousMeasure (semiHomogeneousTree 2 5) shRoot25 ≠
      harmonicMeasure (semiHomogeneousTree 2 5) shRoot25 := by
  have hnot_hom : ¬ IsHomogeneousRegularTree (semiHomogeneousTree 2 5) := by
    rintro ⟨q, lf, _, _, hreg⟩
    refine not_isRegularOfDegree_semiHomogeneousTree_two_five (q + 1) fun v ↦ ?_
    have hdeq : @degree _ (semiHomogeneousTree 2 5) v (lf v) =
        @degree _ (semiHomogeneousTree 2 5) v ((instLocallyFiniteSemiHomogeneousTree 2 5) v) := by
      rw [← @ncard_neighborSet _ (semiHomogeneousTree 2 5) v (lf v),
        ← @ncard_neighborSet _ (semiHomogeneousTree 2 5) v
          ((instLocallyFiniteSemiHomogeneousTree 2 5) v)]
    exact hdeq.symm.trans (hreg v)
  have hne := nonempty_treeBoundary_of_isSemiHomogeneousTree isSemiHomogeneousTree_two_five
    (by omega) (by omega)
  have hharm : harmonicMeasure (semiHomogeneousTree 2 5) shRoot25 =
      Measure.dirac (Classical.choice hne) := by rw [harmonicMeasure_def _ _ hnot_hom]; simp [hne]
  intro heq
  have hcyl := congrArg (fun μ : Measure (TreeBoundary (semiHomogeneousTree 2 5)) ↦
      μ (treeCylinder (semiHomogeneousTree 2 5) shRoot25 shChildOne25)) heq
  rw [semiHomogeneousMeasure_two_five_treeCylinder_one, hharm,
    Measure.dirac_apply' _ (measurableSet_treeCylinder _ _ _)] at hcyl
  have h3 := congrArg (· * 3) hcyl
  rw [ENNReal.inv_mul_cancel (by positivity) (by simp)] at h3
  by_cases hmem :
      Classical.choice hne ∈ treeCylinder (semiHomogeneousTree 2 5) shRoot25 shChildOne25
  · simp only [Set.indicator_of_mem hmem, Pi.one_apply, one_mul] at h3; norm_num at h3
  · simp only [Set.indicator_of_notMem hmem, zero_mul] at h3; exact one_ne_zero h3

/-- Negative sharpness witness: on `pathGraph 3` (`(0, 1)`-semi-homogeneous at `0`),
the boundary is empty and `IsNonemptySemiHomogeneousTree (pathGraph 3) 0` fails. -/
theorem not_isNonemptySemiHomogeneousTree_pathGraph_three :
    IsEmpty (TreeBoundary (pathGraph 3)) ∧ ¬ IsNonemptySemiHomogeneousTree (pathGraph 3) 0 :=
  ⟨⟨fun ω ↦ Quotient.inductionOn ω fun r ↦
      not_finite_iff_infinite.mpr (Infinite.of_injective r r.injective) inferInstance⟩,
    fun ⟨qPlus, qMinus, lf, hqPlus, hqMinus, hsh⟩ ↦ not_finite_iff_infinite.mpr
      (@IsSemiHomogeneousTree.infinite (Fin 3) (pathGraph 3) lf 0 qPlus qMinus hsh hqPlus hqMinus)
      inferInstance⟩

end Witnesses
end SimpleGraph
end
