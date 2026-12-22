module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.Tactic

@[expose] public section

namespace PaperLib.Geometry.Convex.VenkovMcMullenFdn.SymmetryBelts

open scoped RealInnerProductSpace Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Convex Polytopes and Central Symmetry -/

/-- Central reflection of a point `x` through a center `c`: `x ↦ 2 • c - x`. -/
def reflectPoint (c x : E) : E := (2 : ℝ) • c - x

/-- A compact convex polytope in `E`, defined as the convex hull of a finite set of points. -/
def IsConvexPolytope (P : Set E) : Prop :=
  ∃ s : Finset E, P = convexHull ℝ (s : Set E)

/-- A full-dimensional convex polytope is a convex polytope with nonempty interior. -/
def IsFullDimPolytope (P : Set E) : Prop :=
  IsConvexPolytope P ∧ (interior P).Nonempty

/-- Every convex polytope is compact. -/
theorem IsConvexPolytope.isCompact (P : Set E) (hP : IsConvexPolytope P) : IsCompact P := by
  rcases hP with ⟨s, rfl⟩
  exact s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)

/-- Every convex polytope is convex. -/
theorem IsConvexPolytope.convex (P : Set E) (hP : IsConvexPolytope P) : Convex ℝ P := by
  rcases hP with ⟨s, rfl⟩
  exact convex_convexHull ℝ (s : Set E)

/-- A set `S` is centrally symmetric about a center `c` if it is invariant under
`x ↦ 2 • c - x`. -/
def IsCentrallySymmetricAt (S : Set E) (c : E) : Prop :=
  ∀ x, x ∈ S ↔ reflectPoint c x ∈ S

/-- A set `S` is centrally symmetric if it is centrally symmetric about some center `c`. -/
def IsCentrallySymmetric (S : Set E) : Prop :=
  ∃ c : E, IsCentrallySymmetricAt S c

private lemma reflectPoint_involutive (c x : E) :
    reflectPoint c (reflectPoint c x) = x := by
  simp only [reflectPoint]
  abel

private lemma reflectPoint_image_eq_self {S : Set E} {c : E}
    (hS : IsCentrallySymmetricAt S c) : reflectPoint c '' S = S := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hS x).mp hx
  · intro hy
    exact ⟨reflectPoint c y, (hS y).mp hy, reflectPoint_involutive c y⟩

private lemma vectorSpan_reflectPoint (c : E) (S : Set E) :
    vectorSpan ℝ (reflectPoint c '' S) = vectorSpan ℝ S := by
  rw [vectorSpan_def, vectorSpan_def]
  congr 1
  ext v
  simp only [Set.mem_vsub, Set.mem_image, vsub_eq_sub, reflectPoint]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, x, hx, by abel⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, _, ⟨x, hx, rfl⟩, by abel⟩

/-- A nonempty bounded centrally symmetric set has a unique center of symmetry. -/
theorem existsUnique_isCentrallySymmetricAt (S : Set E)
    (hne : S.Nonempty) (hbdd : Bornology.IsBounded S)
    (hsym : IsCentrallySymmetric S) :
    ∃! c : E, IsCentrallySymmetricAt S c := by
  rcases hsym with ⟨c₁, hc₁⟩
  refine ⟨c₁, hc₁, fun c₂ hc₂ => ?_⟩
  by_contra hne_c
  rcases hne with ⟨x, hx⟩
  set v : E := (2 : ℝ) • (c₂ - c₁)
  have hv : v ≠ 0 := by
    intro h0
    rcases smul_eq_zero.mp h0 with h2 | hsub
    · norm_num at h2
    · exact hne_c (sub_eq_zero.mp hsub)
  have hstep : ∀ y ∈ S, y + v ∈ S := by
    intro y hy
    have h1 : reflectPoint c₁ y ∈ S := (hc₁ y).mp hy
    have h2 : reflectPoint c₂ (reflectPoint c₁ y) ∈ S := (hc₂ _).mp h1
    have heq : reflectPoint c₂ (reflectPoint c₁ y) = y + v := by
      simp only [reflectPoint, v, smul_sub]
      abel
    rwa [heq] at h2
  have hmem : ∀ n : ℕ, x + (n : ℝ) • v ∈ S := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      have hnext := hstep _ ih
      have heq : (x + (n : ℝ) • v) + v = x + ((n + 1 : ℕ) : ℝ) • v := by
        push_cast
        rw [add_smul, one_smul, add_assoc]
      rwa [heq] at hnext
  rw [Metric.isBounded_iff_subset_closedBall (0 : E)] at hbdd
  rcases hbdd with ⟨R, hR⟩
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rcases exists_nat_gt ((R + ‖x‖) / ‖v‖) with ⟨n, hn⟩
  have hle : ‖x + (n : ℝ) • v‖ ≤ R := by
    have h := Metric.mem_closedBall.mp (hR (hmem n))
    rwa [dist_zero_right] at h
  have htri : ‖(n : ℝ) • v‖ ≤ ‖x + (n : ℝ) • v‖ + ‖x‖ := by
    have h := norm_sub_le (x + (n : ℝ) • v) x
    rwa [add_sub_cancel_left] at h
  rw [norm_smul, Real.norm_natCast] at htri
  have hlt : R + ‖x‖ < (n : ℝ) * ‖v‖ := (div_lt_iff₀ hvn).mp hn
  linarith

/-- If a convex set with nonempty interior is centrally symmetric about `c`, then
`c` lies in its interior. -/
theorem isCentrallySymmetricAt_mem_interior (S : Set E) (c : E)
    (hconv : Convex ℝ S) (hint : (interior S).Nonempty)
    (hsym : IsCentrallySymmetricAt S c) :
    c ∈ interior S := by
  rcases hint with ⟨x, hx⟩
  have hrx : reflectPoint c x ∈ interior S := by
    rw [mem_interior] at hx ⊢
    rcases hx with ⟨U, hUS, hUopen, hxU⟩
    refine ⟨reflectPoint c ⁻¹' U, ?_, hUopen.preimage (continuous_const.sub continuous_id), ?_⟩
    · intro y hy
      exact (hsym y).mpr (hUS hy)
    · simpa only [Set.mem_preimage, reflectPoint_involutive] using hxU
  have hc : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • reflectPoint c x = c := by
    simp only [reflectPoint, smul_sub, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
    abel
  rw [← hc]
  exact hconv.interior hx hrx (by norm_num) (by norm_num) (by norm_num)

/-! ### Supporting Hyperplanes, Exposed Faces, Facets, and Ridges -/

/-- A nonzero vector `u` and threshold `α` define a supporting hyperplane of `P` if
`⟪u, x⟫ ≤ α` for all `x ∈ P` and equality is attained at some point of `P`. -/
def IsSupportingHyperplane (P : Set E) (u : E) (α : ℝ) : Prop :=
  u ≠ 0 ∧ (∀ x ∈ P, ⟪u, x⟫ ≤ α) ∧ ∃ x ∈ P, ⟪u, x⟫ = α

/-- The exposed face of `P` defined by the hyperplane `{x | ⟪u, x⟫ = α}`. -/
def exposedFace (P : Set E) (u : E) (α : ℝ) : Set E :=
  {x ∈ P | ⟪u, x⟫ = α}

/-- A proper exposed face of `P` is the intersection of `P` with a supporting hyperplane. -/
def IsProperExposedFace (P F : Set E) : Prop :=
  ∃ (u : E) (α : ℝ), IsSupportingHyperplane P u α ∧ F = exposedFace P u α

/-- A facet of `P` is a proper exposed face of codimension `1` in `E`. -/
def IsFacet (P F : Set E) : Prop :=
  IsProperExposedFace P F ∧ Module.finrank ℝ (vectorSpan ℝ F) + 1 = Module.finrank ℝ E

/-- A ridge (or `(d - 2)`-face) of `P` is a proper exposed face of codimension `2` in `E`. -/
def IsRidge (P G : Set E) : Prop :=
  IsProperExposedFace P G ∧ Module.finrank ℝ (vectorSpan ℝ G) + 2 = Module.finrank ℝ E

private lemma exposedFace_convexHull_filter {s : Finset E} {u : E} {α : ℝ}
    (hle : ∀ x ∈ convexHull ℝ (s : Set E), ⟪u, x⟫ ≤ α) :
    exposedFace (convexHull ℝ (s : Set E)) u α =
      convexHull ℝ ((s.filter (fun v => ⟪u, v⟫ = α) : Finset E) : Set E) := by
  apply Set.Subset.antisymm
  · intro x ⟨hxP, hux⟩
    rw [convexHull_eq] at hxP
    rcases hxP with ⟨ι, t, w, z, hw, hsum, hz, rfl⟩
    have hcm : t.centerMass w z = ∑ i ∈ t, w i • z i := by
      simp only [Finset.centerMass, hsum, inv_one, one_smul]
    rw [hcm] at hux ⊢
    have hle_i : ∀ i ∈ t, w i * ⟪u, z i⟫ ≤ w i * α := fun i hi =>
      mul_le_mul_of_nonneg_left (hle (z i) (subset_convexHull ℝ (s : Set E) (hz i hi))) (hw i hi)
    have hsum_eq : ∑ i ∈ t, w i * ⟪u, z i⟫ = ∑ i ∈ t, w i * α := by
      rw [← Finset.sum_mul, hsum, one_mul, ← hux]
      simp only [inner_sum, inner_smul_right]
    have heq_i : ∀ i ∈ t, w i * ⟪u, z i⟫ = w i * α :=
      (Finset.sum_eq_sum_iff_of_le hle_i).mp hsum_eq
    classical
    let t' := t.filter (fun i => w i ≠ 0)
    have hsum' : ∑ i ∈ t', w i = 1 := by
      rw [← hsum]
      exact Finset.sum_filter_of_ne (fun _ _ h => h)
    have hcm' : t'.centerMass w z = ∑ i ∈ t, w i • z i := by
      simp only [Finset.centerMass, hsum', inv_one, one_smul]
      exact Finset.sum_filter_of_ne (fun i _ hne h0 => hne (by simp [h0]))
    rw [← hcm']
    refine t'.centerMass_mem_convexHull (fun i hi => hw i (Finset.mem_of_mem_filter i hi))
      (by linarith) (fun i hi => ?_)
    have hit : i ∈ t := Finset.mem_of_mem_filter i hi
    have hwi : w i ≠ 0 := (Finset.mem_filter.mp hi).2
    simp only [Finset.mem_coe, Finset.mem_filter]
    exact ⟨hz i hit, mul_left_cancel₀ hwi (heq_i i hit)⟩
  · refine convexHull_min ?_ ?_
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter] at hv
      exact ⟨subset_convexHull ℝ (s : Set E) hv.1, hv.2⟩
    · intro x hx y hy a b ha hb hab
      refine ⟨(convex_convexHull ℝ (s : Set E)) hx.1 hy.1 ha hb hab, ?_⟩
      simp only [inner_add_right, inner_smul_right, hx.2, hy.2]
      calc a * α + b * α = (a + b) * α := (add_mul a b α).symm
        _ = α := by rw [hab, one_mul]

/-- Every proper exposed face of a convex polytope is itself a convex polytope. -/
theorem IsProperExposedFace.isConvexPolytope (P F : Set E)
    (hP : IsConvexPolytope P) (hF : IsProperExposedFace P F) :
    IsConvexPolytope F := by
  rcases hP with ⟨s, rfl⟩
  rcases hF with ⟨u, α, ⟨_, hle, _⟩, rfl⟩
  exact ⟨s.filter (fun v => ⟪u, v⟫ = α), exposedFace_convexHull_filter hle⟩

/-- Every proper exposed face of `P` is disjoint from `interior P`. -/
theorem IsProperExposedFace.disjoint_interior (P F : Set E)
    (hF : IsProperExposedFace P F) :
    Disjoint F (interior P) := by
  rcases hF with ⟨u, α, ⟨hu, hle, _⟩, rfl⟩
  rw [Set.disjoint_left]
  intro x hxF hxint
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxint) with ⟨ε, hε, hball⟩
  have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set t : ℝ := ε / (2 * ‖u‖)
  have ht : 0 < t := by positivity
  have hy_ball : x + t • u ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    have hmul : t * ‖u‖ = ε / 2 := by
      dsimp [t]
      field_simp
    linarith
  have hy_le : ⟪u, x + t • u⟫ ≤ α := hle _ (hball hy_ball)
  have hy_eq : ⟪u, x + t • u⟫ = α + t * ‖u‖ ^ 2 := by
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hxF.2]
  have hpos : 0 < t * ‖u‖ ^ 2 := by positivity
  linarith

/-- The direction subspace of a facet equals the orthogonal complement of any of its
supporting outward normals. -/
theorem IsFacet.vectorSpan_eq_orthogonal [FiniteDimensional ℝ E] (P F : Set E)
    (u : E) (α : ℝ) (hF : IsFacet P F)
    (hsup : IsSupportingHyperplane P u α) (hFeq : F = exposedFace P u α) :
    vectorSpan ℝ F = (ℝ ∙ u)ᗮ := by
  have hle : vectorSpan ℝ F ≤ (ℝ ∙ u)ᗮ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨x, hx, y, hy, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, vsub_eq_sub,
      inner_sub_right]
    rw [hFeq] at hx hy
    linarith [hx.2, hy.2]
  have hfr : Module.finrank ℝ (vectorSpan ℝ F) = Module.finrank ℝ (ℝ ∙ u)ᗮ := by
    have h1 : Module.finrank ℝ (ℝ ∙ u) = 1 := finrank_span_singleton hsup.1
    have h2 : Module.finrank ℝ (ℝ ∙ u) + Module.finrank ℝ (ℝ ∙ u)ᗮ = Module.finrank ℝ E :=
      Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    have h3 : Module.finrank ℝ (vectorSpan ℝ F) + 1 = Module.finrank ℝ E := hF.2
    omega
  exact Submodule.eq_of_le_of_finrank_eq hle hfr

/-- Central reflection of a centrally symmetric set `P` maps facets of `P` to facets of `P`. -/
theorem IsFacet.reflect (P F : Set E) (c : E)
    (hsym : IsCentrallySymmetricAt P c) (hF : IsFacet P F) :
    IsFacet P (reflectPoint c '' F) := by
  rcases hF with ⟨⟨u, α, ⟨hu, hle, ⟨x₀, hx₀P, hx₀eq⟩⟩, rfl⟩, hdim⟩
  refine ⟨⟨-u, α - 2 * ⟪u, c⟫, ⟨neg_ne_zero.mpr hu, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro x hxP
    have h := hle (reflectPoint c x) ((hsym x).mp hxP)
    simp only [reflectPoint, inner_sub_right, inner_smul_right] at h
    rw [inner_neg_left]
    linarith
  · refine ⟨reflectPoint c x₀, (hsym x₀).mp hx₀P, ?_⟩
    simp only [reflectPoint, inner_neg_left, inner_sub_right, inner_smul_right]
    linarith
  · ext y
    constructor
    · rintro ⟨x, ⟨hxP, hxeq⟩, rfl⟩
      refine ⟨(hsym x).mp hxP, ?_⟩
      simp only [reflectPoint, inner_neg_left, inner_sub_right, inner_smul_right]
      linarith
    · rintro ⟨hyP, hyeq⟩
      refine ⟨reflectPoint c y, ⟨(hsym y).mp hyP, ?_⟩, reflectPoint_involutive c y⟩
      simp only [reflectPoint, inner_sub_right, inner_smul_right]
      rw [inner_neg_left] at hyeq
      linarith
  · rw [vectorSpan_reflectPoint]
    exact hdim

/-- In a convex set with nonempty interior that is centrally symmetric about `c`, no facet
is fixed by central reflection about `c`. -/
theorem IsFacet.reflect_ne_self (P F : Set E) (c : E)
    (hconv : Convex ℝ P) (hint : (interior P).Nonempty)
    (hsym : IsCentrallySymmetricAt P c) (hF : IsFacet P F) :
    reflectPoint c '' F ≠ F := by
  intro heq
  have hc_int : c ∈ interior P :=
    isCentrallySymmetricAt_mem_interior P c hconv hint hsym
  have hdisj : Disjoint F (interior P) :=
    IsProperExposedFace.disjoint_interior P F hF.1
  rcases hF.1 with ⟨u, α, ⟨_, _, x, hxP, hxu⟩, rfl⟩
  have hxF : x ∈ exposedFace P u α := ⟨hxP, hxu⟩
  have hrxF : reflectPoint c x ∈ exposedFace P u α :=
    heq ▸ Set.mem_image_of_mem (reflectPoint c) hxF
  have hrxu : ⟪u, (2 : ℝ) • c - x⟫ = α := hrxF.2
  rw [inner_sub_right, inner_smul_right, hxu] at hrxu
  have hcu : ⟪u, c⟫ = α := by linarith
  have hcF : c ∈ exposedFace P u α := ⟨interior_subset hc_int, hcu⟩
  exact Set.disjoint_left.mp hdisj hcF hc_int

/-- A convex polytope has only finitely many proper exposed faces. -/
theorem finite_properExposedFaces (P : Set E) (hP : IsConvexPolytope P) :
    {F : Set E | IsProperExposedFace P F}.Finite := by
  rcases hP with ⟨s, rfl⟩
  refine ((s.powerset.finite_toSet).image (fun t : Finset E => convexHull ℝ (t : Set E))).subset ?_
  rintro F ⟨u, α, ⟨_, hle, _⟩, rfl⟩
  exact ⟨s.filter (fun v => ⟪u, v⟫ = α),
    Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.filter_subset _ _)),
    (exposedFace_convexHull_filter hle).symm⟩

/-! ### Parallel Belts and the Venkov-McMullen Conditions -/

/-- The belt of facets of `P` parallel to a ridge `G`: all facets `F` of `P` whose direction
subspace contains `vectorSpan ℝ G`. -/
def parallelBelt (P G : Set E) : Set (Set E) :=
  {F : Set E | IsFacet P F ∧ vectorSpan ℝ G ≤ vectorSpan ℝ F}

/-- Every facet of `P` is centrally symmetric. -/
def HasCentrallySymmetricFacets (P : Set E) : Prop :=
  ∀ F : Set E, IsFacet P F → IsCentrallySymmetric F

/-- The Venkov-McMullen belt condition: every `(d - 2)`-face belongs to a belt of
`4` or `6` parallel facets. -/
def SatisfiesBeltCondition (P : Set E) : Prop :=
  ∀ G : Set E, IsRidge P G →
    (parallelBelt P G).ncard = 4 ∨ (parallelBelt P G).ncard = 6

/-- The combined Venkov-McMullen conditions on a full-dimensional convex polytope:
central symmetry of `P`, central symmetry of every facet, and the `4`/`6`-facet belt
condition for every `(d - 2)`-face. -/
def SatisfiesVenkovMcMullenConditions (P : Set E) : Prop :=
  IsFullDimPolytope P ∧ IsCentrallySymmetric P ∧
    HasCentrallySymmetricFacets P ∧ SatisfiesBeltCondition P

private lemma exists_orthonormal_pair_of_finrank_two [FiniteDimensional ℝ E]
    {W : Submodule ℝ E} (hW : Module.finrank ℝ W = 2) {u₀ : E}
    (hu₀W : u₀ ∈ W) (hu₀ : u₀ ≠ 0) :
    ∃ e₁ e₂ : E, e₁ = ‖u₀‖⁻¹ • u₀ ∧ e₁ ∈ W ∧ e₂ ∈ W ∧
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 := by
  let e₁ : E := ‖u₀‖⁻¹ • u₀
  have he₁W : e₁ ∈ W := W.smul_mem _ hu₀W
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀)]
  have he₁_ne : (⟨e₁, he₁W⟩ : W) ≠ 0 := by
    intro h
    have h0 : e₁ = 0 := congrArg Subtype.val h
    rw [h0, norm_zero] at he₁_norm
    norm_num at he₁_norm
  let K : Submodule ℝ W := ℝ ∙ (⟨e₁, he₁W⟩ : W)
  have hK : Module.finrank ℝ K = 1 := finrank_span_singleton he₁_ne
  have hKorth_add := Submodule.finrank_add_finrank_orthogonal K
  have hKorth : Module.finrank ℝ Kᗮ = 1 := by omega
  have hKorth_ne : Kᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hKorth
    omega
  obtain ⟨v, hvK, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKorth_ne
  have hw0 : (v : E) ≠ 0 := by
    intro h
    exact hv0 (Subtype.ext h)
  have h_inner : ⟪e₁, (v : E)⟫ = 0 :=
    (Submodule.mem_orthogonal K v).mp hvK ⟨e₁, he₁W⟩ (Submodule.mem_span_singleton_self _)
  let e₂ : E := ‖(v : E)‖⁻¹ • (v : E)
  refine ⟨e₁, e₂, rfl, he₁W, W.smul_mem _ v.property, he₁_norm, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  · rw [inner_smul_right, h_inner, mul_zero]

private lemma ridge_slope_strict_lt {s : Finset E} {G : Set E} {u₀ e₁ e₂ g₀ : E} {α₀ : ℝ}
    (hint : (interior (convexHull ℝ (s : Set E))).Nonempty)
    (hsup : IsSupportingHyperplane (convexHull ℝ (s : Set E)) u₀ α₀)
    (hGeq : G = exposedFace (convexHull ℝ (s : Set E)) u₀ α₀)
    (hg₀ : g₀ ∈ G)
    (he₁_eq : e₁ = ‖u₀‖⁻¹ • u₀)
    (_he₁W : e₁ ∈ (vectorSpan ℝ G)ᗮ) (he₂W : e₂ ∈ (vectorSpan ℝ G)ᗮ)
    (he₁_norm : ‖e₁‖ = 1) (he₂_norm : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0) :
    ∃ v_min v_max : E,
      v_min ∈ s ∧ v_max ∈ s ∧
      ⟪e₁, v_min - g₀⟫ < 0 ∧ ⟪e₁, v_max - g₀⟫ < 0 ∧
      ⟪e₂, v_min - g₀⟫ / (-⟪e₁, v_min - g₀⟫) <
        ⟪e₂, v_max - g₀⟫ / (-⟪e₁, v_max - g₀⟫) ∧
      (∀ v ∈ s, ⟪e₁, v - g₀⟫ < 0 →
        ⟪e₂, v_min - g₀⟫ / (-⟪e₁, v_min - g₀⟫) ≤
          ⟪e₂, v - g₀⟫ / (-⟪e₁, v - g₀⟫)) ∧
      (∀ v ∈ s, ⟪e₁, v - g₀⟫ < 0 →
        ⟪e₂, v - g₀⟫ / (-⟪e₁, v - g₀⟫) ≤
          ⟪e₂, v_max - g₀⟫ / (-⟪e₁, v_max - g₀⟫)) := by
  classical
  rcases hsup with ⟨hu₀, hle, _⟩
  have hg₀_mem : g₀ ∈ exposedFace (convexHull ℝ (s : Set E)) u₀ α₀ := hGeq ▸ hg₀
  have hg₀_eq : ⟪u₀, g₀⟫ = α₀ := hg₀_mem.2
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀
  have hnot_hyperplane : ∀ w : E, w ≠ 0 → ¬ (∀ v ∈ s, ⟪w, v - g₀⟫ = 0) := by
    intro w hw hzero
    have hsub : convexHull ℝ (s : Set E) ⊆ {x : E | ⟪w, x - g₀⟫ = 0} := by
      refine convexHull_min (fun v hv => hzero v hv) ?_
      intro x hx y hy a b _ _ hab
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      have hlin : a • x + b • y - g₀ = a • (x - g₀) + b • (y - g₀) := by
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
      rw [hlin, inner_add_right, inner_smul_right, inner_smul_right, hx, hy]
      ring
    rcases hint with ⟨x₀, hx₀⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx₀
    rcases hx₀ with ⟨r, hr, hball⟩
    have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hx₀_eq : ⟪w, x₀ - g₀⟫ = 0 := hsub (hball (Metric.mem_ball_self hr))
    let t : ℝ := r / (2 * ‖w‖)
    have ht : 0 < t := by positivity
    have hx₁_ball : x₀ + t • w ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.le]
      have ht_mul : t * ‖w‖ = r / 2 := by
        dsimp [t]
        field_simp
      linarith
    have hx₁_eq : ⟪w, (x₀ + t • w) - g₀⟫ = 0 := hsub (hball hx₁_ball)
    have hsub_eq : (x₀ + t • w) - g₀ = (x₀ - g₀) + t • w := by abel
    rw [hsub_eq, inner_add_right, inner_smul_right, hx₀_eq, zero_add,
      real_inner_self_eq_norm_sq] at hx₁_eq
    have hpos : 0 < t * ‖w‖ ^ 2 := by positivity
    linarith
  have he₁_val : ∀ x : E, ⟪e₁, x - g₀⟫ = ‖u₀‖⁻¹ * (⟪u₀, x⟫ - α₀) := by
    intro x
    rw [he₁_eq, real_inner_smul_left, inner_sub_right, hg₀_eq]
  have he₁_le : ∀ v ∈ s, ⟪e₁, v - g₀⟫ ≤ 0 := by
    intro v hv
    rw [he₁_val]
    have hvu : ⟪u₀, v⟫ ≤ α₀ := hle v (subset_convexHull ℝ (s : Set E) hv)
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hu₀_pos.le) (sub_nonpos.mpr hvu)
  let s' : Finset E := s.filter (fun v => ⟪e₁, v - g₀⟫ < 0)
  have hs' : s'.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have he₁_ne : e₁ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at he₁_norm
      linarith
    apply hnot_hyperplane e₁ he₁_ne
    intro v hv
    have hnotlt : ¬ (⟪e₁, v - g₀⟫ < 0) := by
      intro hlt
      have hmem : v ∈ s' := Finset.mem_filter.mpr ⟨hv, hlt⟩
      simp [hne] at hmem
    linarith [he₁_le v hv]
  let f : E → ℝ := fun v => ⟪e₂, v - g₀⟫ / (-⟪e₁, v - g₀⟫)
  obtain ⟨v_min, hv_min_mem, hv_min_le⟩ := s'.exists_min_image f hs'
  obtain ⟨v_max, hv_max_mem, hv_max_ge⟩ := s'.exists_max_image f hs'
  have hv_min_s : v_min ∈ s := (Finset.mem_filter.mp hv_min_mem).1
  have hv_min_lt : ⟪e₁, v_min - g₀⟫ < 0 := (Finset.mem_filter.mp hv_min_mem).2
  have hv_max_s : v_max ∈ s := (Finset.mem_filter.mp hv_max_mem).1
  have hv_max_lt : ⟪e₁, v_max - g₀⟫ < 0 := (Finset.mem_filter.mp hv_max_mem).2
  have hlt_slope : f v_min < f v_max := by
    refine lt_of_le_of_ne (hv_min_le v_max hv_max_mem) ?_
    intro heq
    set m : ℝ := f v_min
    let w : E := m • e₁ + e₂
    have hw_ne : w ≠ 0 := by
      intro hw0
      have h0 : ⟪e₂, w⟫ = 0 := by rw [hw0, inner_zero_right]
      dsimp [w] at h0
      rw [inner_add_right, real_inner_smul_right, real_inner_comm, horth,
        real_inner_self_eq_norm_sq, he₂_norm] at h0
      norm_num at h0
    apply hnot_hyperplane w hw_ne
    intro v hv
    dsimp [w]
    rw [inner_add_left, real_inner_smul_left]
    by_cases hlt : ⟪e₁, v - g₀⟫ < 0
    · have hv' : v ∈ s' := Finset.mem_filter.mpr ⟨hv, hlt⟩
      have hfv : f v = m := le_antisymm (heq ▸ hv_max_ge v hv') (hv_min_le v hv')
      dsimp [f] at hfv
      have hden : -⟪e₁, v - g₀⟫ ≠ 0 := by linarith
      have hmul : ⟪e₂, v - g₀⟫ = m * (-⟪e₁, v - g₀⟫) := (div_eq_iff hden).mp hfv
      linarith
    · have he₁_zero : ⟪e₁, v - g₀⟫ = 0 := le_antisymm (he₁_le v hv) (not_lt.mp hlt)
      have hvG : v ∈ G := by
        rw [hGeq]
        refine ⟨subset_convexHull ℝ (s : Set E) hv, ?_⟩
        rw [he₁_val] at he₁_zero
        have hsub0 : ⟪u₀, v⟫ - α₀ = 0 :=
          (mul_eq_zero.mp he₁_zero).resolve_left (inv_ne_zero hu₀_pos.ne')
        linarith
      have hmem : v - g₀ ∈ vectorSpan ℝ G := vsub_mem_vectorSpan ℝ hvG hg₀
      have he₂_zero : ⟪e₂, v - g₀⟫ = 0 := by
        rw [real_inner_comm]
        exact he₂W (v - g₀) hmem
      rw [he₁_zero, he₂_zero]
      ring
  exact ⟨v_min, v_max, hv_min_s, hv_max_s, hv_min_lt, hv_max_lt, hlt_slope,
    fun v hv hlt => hv_min_le v (Finset.mem_filter.mpr ⟨hv, hlt⟩),
    fun v hv hlt => hv_max_ge v (Finset.mem_filter.mpr ⟨hv, hlt⟩)⟩

private lemma ridge_facet_of_extreme_normal [FiniteDimensional ℝ E]
    {P G : Set E} {u g₀ v : E}
    (hG : IsRidge P G) (hg₀ : g₀ ∈ G) (hvP : v ∈ P)
    (hu : u ≠ 0) (huW : u ∈ (vectorSpan ℝ G)ᗮ)
    (hle : ∀ x ∈ P, ⟪u, x⟫ ≤ ⟪u, g₀⟫)
    (hv_eq : ⟪u, v⟫ = ⟪u, g₀⟫)
    (hv_not_mem : v - g₀ ∉ vectorSpan ℝ G) :
    IsFacet P (exposedFace P u ⟪u, g₀⟫) ∧ G ⊆ exposedFace P u ⟪u, g₀⟫ := by
  set F := exposedFace P u ⟪u, g₀⟫
  have hGP : G ⊆ P := by
    rcases hG.1 with ⟨u', α', _, rfl⟩
    exact fun x hx => hx.1
  have hGF : G ⊆ F := by
    intro g hg
    refine ⟨hGP hg, ?_⟩
    have hmem : g - g₀ ∈ vectorSpan ℝ G := vsub_mem_vectorSpan ℝ hg hg₀
    have horth : ⟪g - g₀, u⟫ = 0
        := (Submodule.mem_orthogonal (vectorSpan ℝ G) u).mp huW (g - g₀) hmem
    rw [inner_sub_left] at horth
    linarith [real_inner_comm u g, real_inner_comm u g₀]
  have hvF : v ∈ F := ⟨hvP, hv_eq⟩
  have hg₀F : g₀ ∈ F := hGF hg₀
  have hproper : IsProperExposedFace P F :=
    ⟨u, ⟪u, g₀⟫, ⟨hu, hle, ⟨g₀, hGP hg₀, rfl⟩⟩, rfl⟩
  have hlt : vectorSpan ℝ G < vectorSpan ℝ F := by
    refine lt_of_le_of_ne (vectorSpan_mono ℝ hGF) ?_
    intro heq
    exact hv_not_mem (heq ▸ vsub_mem_vectorSpan ℝ hvF hg₀F)
  have hle_orth : vectorSpan ℝ F ≤ (ℝ ∙ u)ᗮ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal]
    intro y hy
    rcases Submodule.mem_span_singleton.mp hy with ⟨r, rfl⟩
    dsimp only
    rw [vsub_eq_sub, inner_smul_left, inner_sub_right]
    simp only [ha.2, hb.2, sub_self, mul_zero]
  have hfin_lt : Module.finrank ℝ (vectorSpan ℝ G) < Module.finrank ℝ (vectorSpan ℝ F) :=
    Submodule.finrank_lt_finrank_of_lt hlt
  have hfin_le : Module.finrank ℝ (vectorSpan ℝ F) ≤ Module.finrank ℝ (ℝ ∙ u)ᗮ :=
    Submodule.finrank_mono hle_orth
  have hfin_orth : Module.finrank ℝ (ℝ ∙ u) + Module.finrank ℝ (ℝ ∙ u)ᗮ = Module.finrank ℝ E :=
    Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
  have hfin_u : Module.finrank ℝ (ℝ ∙ u) = 1 := finrank_span_singleton hu
  have hfin_G : Module.finrank ℝ (vectorSpan ℝ G) + 2 = Module.finrank ℝ E := hG.2
  exact ⟨⟨hproper, by omega⟩, hGF⟩

/-- Every `(d - 2)`-face of a full-dimensional convex polytope is contained in at least two
non-parallel facets. -/
theorem IsRidge.exists_two_nonparallel_facets [FiniteDimensional ℝ E] (P G : Set E)
    (hP : IsFullDimPolytope P) (hG : IsRidge P G) :
    ∃ F₁ F₂ : Set E, IsFacet P F₁ ∧ IsFacet P F₂ ∧
      G ⊆ F₁ ∧ G ⊆ F₂ ∧ vectorSpan ℝ F₁ ≠ vectorSpan ℝ F₂ := by
  rcases hP with ⟨⟨s, rfl⟩, hint⟩
  have ⟨⟨u₀, α₀, hsup, hGeq⟩, hdimG⟩ := hG
  obtain ⟨hu₀, hsup_le, g₀, hg₀P, hg₀_eq⟩ := hsup
  have hg₀ : g₀ ∈ G := by rw [hGeq]; exact ⟨hg₀P, hg₀_eq⟩
  have hW_dim : Module.finrank ℝ (vectorSpan ℝ G)ᗮ = 2 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (vectorSpan ℝ G)
    omega
  have hu₀W : u₀ ∈ (vectorSpan ℝ G)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [vectorSpan_def] at hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [hGeq] at hx hy
      dsimp only
      rw [vsub_eq_sub, inner_sub_left, real_inner_comm u₀ x, real_inner_comm u₀ y,
        hx.2, hy.2, sub_self]
    · simp
    · intro x y _ _ hx hy
      rw [inner_add_left, hx, hy, add_zero]
    · intro a x _ hx
      rw [inner_smul_left, hx, mul_zero]
  obtain ⟨e₁, e₂, he₁_eq, he₁W, he₂W, he₁_norm, he₂_norm, horth⟩ :=
    exists_orthonormal_pair_of_finrank_two hW_dim hu₀W hu₀
  obtain ⟨v_min, v_max, hv_min_s, hv_max_s, hv_min_lt, hv_max_lt, hslope_lt, hmin_le, hle_max⟩ :=
    ridge_slope_strict_lt hint ⟨hu₀, hsup_le, g₀, hg₀P, hg₀_eq⟩ hGeq hg₀ he₁_eq he₁W he₂W
      he₁_norm he₂_norm horth
  set m_min := ⟪e₂, v_min - g₀⟫ / (-⟪e₁, v_min - g₀⟫)
  set m_max := ⟪e₂, v_max - g₀⟫ / (-⟪e₁, v_max - g₀⟫)
  have hlt : m_min < m_max := hslope_lt
  set u₁ := m_max • e₁ + e₂
  set u₂ := -(m_min • e₁ + e₂)
  have he₁e₁ : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁_norm]; norm_num
  have he₂e₂ : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₂_norm]; norm_num
  have horth' : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, horth]
  have hu₁_e₂ : ⟪u₁, e₂⟫ = 1 := by
    simp only [u₁, inner_add_left, inner_smul_left, RCLike.conj_to_real, horth, he₂e₂, mul_zero,
      zero_add]
  have hu₂_e₂ : ⟪u₂, e₂⟫ = -1 := by
    simp only [u₂, inner_neg_left, inner_add_left, inner_smul_left, RCLike.conj_to_real, horth,
      he₂e₂, mul_zero, zero_add]
  have hu₁_ne : u₁ ≠ 0 := by
    intro h
    have : ⟪u₁, e₂⟫ = 0 := by rw [h, inner_zero_left]
    linarith
  have hu₂_ne : u₂ ≠ 0 := by
    intro h
    have : ⟪u₂, e₂⟫ = 0 := by rw [h, inner_zero_left]
    linarith
  have hu₁W : u₁ ∈ (vectorSpan ℝ G)ᗮ :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ he₁W) he₂W
  have hu₂W : u₂ ∈ (vectorSpan ℝ G)ᗮ :=
    Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ he₁W) he₂W)
  have hconv_le : ∀ u : E, (∀ v ∈ s, ⟪u, v⟫ ≤ ⟪u, g₀⟫) →
      ∀ x ∈ convexHull ℝ (s : Set E), ⟪u, x⟫ ≤ ⟪u, g₀⟫ := by
    intro u hu
    have hsub : convexHull ℝ (s : Set E) ⊆ {x : E | ⟪u, x⟫ ≤ ⟪u, g₀⟫} := by
      refine convexHull_min (fun v hv => hu v hv) ?_
      intro x hx y hy a b ha hb hab
      change ⟪u, a • x + b • y⟫ ≤ ⟪u, g₀⟫
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have hx' : ⟪u, x⟫ ≤ ⟪u, g₀⟫ := hx
      have hy' : ⟪u, y⟫ ≤ ⟪u, g₀⟫ := hy
      calc a * ⟪u, x⟫ + b * ⟪u, y⟫
          ≤ a * ⟪u, g₀⟫ + b * ⟪u, g₀⟫ :=
            add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
        _ = (a + b) * ⟪u, g₀⟫ := by ring
        _ = ⟪u, g₀⟫ := by rw [hab, one_mul]
    exact fun x hx => hsub hx
  have he₁_le : ∀ v ∈ s, ⟪e₁, v - g₀⟫ ≤ 0 := by
    intro v hv
    have hvP : v ∈ convexHull ℝ (s : Set E) := subset_convexHull ℝ (s : Set E) hv
    have h1 : ⟪u₀, v⟫ ≤ α₀ := hsup_le v hvP
    rw [he₁_eq, inner_smul_left, RCLike.conj_to_real, inner_sub_right, hg₀_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg u₀)) (sub_nonpos.mpr h1)
  have hmem_G_of_eq : ∀ v ∈ s, ⟪e₁, v - g₀⟫ = 0 → v - g₀ ∈ vectorSpan ℝ G := by
    intro v hv h0
    have hvP : v ∈ convexHull ℝ (s : Set E) := subset_convexHull ℝ (s : Set E) hv
    rw [he₁_eq, inner_smul_left, RCLike.conj_to_real, inner_sub_right, hg₀_eq] at h0
    have hinv : ‖u₀‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hu₀)
    have hv_eq : ⟪u₀, v⟫ = α₀ := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hinv)
    have hvG : v ∈ G := by rw [hGeq]; exact ⟨hvP, hv_eq⟩
    exact vsub_mem_vectorSpan ℝ hvG hg₀
  have hu₁_le : ∀ x ∈ convexHull ℝ (s : Set E), ⟪u₁, x⟫ ≤ ⟪u₁, g₀⟫ := by
    refine hconv_le u₁ (fun v hv => ?_)
    have hle0 := he₁_le v hv
    rcases hle0.lt_or_eq with hlt' | heq
    · have ha : 0 < -⟪e₁, v - g₀⟫ := neg_pos.mpr hlt'
      have hm := hle_max v hv hlt'
      have hmul : ⟪e₂, v - g₀⟫ ≤ m_max * (-⟪e₁, v - g₀⟫) := (div_le_iff₀ ha).mp hm
      have hdiff : ⟪u₁, v - g₀⟫ ≤ 0 := by
        simp only [u₁, inner_add_left, inner_smul_left, RCLike.conj_to_real]
        linarith
      rw [inner_sub_right] at hdiff
      linarith
    · have hvG := hmem_G_of_eq v hv heq
      have h0 : ⟪u₁, v - g₀⟫ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal _ _).mp hu₁W _ hvG
      rw [inner_sub_right] at h0
      linarith
  have hu₂_le : ∀ x ∈ convexHull ℝ (s : Set E), ⟪u₂, x⟫ ≤ ⟪u₂, g₀⟫ := by
    refine hconv_le u₂ (fun v hv => ?_)
    have hle0 := he₁_le v hv
    rcases hle0.lt_or_eq with hlt' | heq
    · have ha : 0 < -⟪e₁, v - g₀⟫ := neg_pos.mpr hlt'
      have hm := hmin_le v hv hlt'
      have hmul : m_min * (-⟪e₁, v - g₀⟫) ≤ ⟪e₂, v - g₀⟫ := (le_div_iff₀ ha).mp hm
      have hdiff : ⟪u₂, v - g₀⟫ ≤ 0 := by
        simp only [u₂, inner_neg_left, inner_add_left, inner_smul_left, RCLike.conj_to_real]
        linarith
      rw [inner_sub_right] at hdiff
      linarith
    · have hvG := hmem_G_of_eq v hv heq
      have h0 : ⟪u₂, v - g₀⟫ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal _ _).mp hu₂W _ hvG
      rw [inner_sub_right] at h0
      linarith
  have hu₁_vmax : ⟪u₁, v_max⟫ = ⟪u₁, g₀⟫ := by
    have hdiff : ⟪u₁, v_max - g₀⟫ = 0 := by
      simp only [u₁, m_max, inner_add_left, inner_smul_left, RCLike.conj_to_real]
      have hne : ⟪e₁, v_max - g₀⟫ ≠ 0 := ne_of_lt hv_max_lt
      field_simp [hne]
      ring
    rw [inner_sub_right] at hdiff
    linarith
  have hu₂_vmin : ⟪u₂, v_min⟫ = ⟪u₂, g₀⟫ := by
    have hdiff : ⟪u₂, v_min - g₀⟫ = 0 := by
      simp only [u₂, m_min, inner_neg_left, inner_add_left, inner_smul_left, RCLike.conj_to_real]
      have hne : ⟪e₁, v_min - g₀⟫ ≠ 0 := ne_of_lt hv_min_lt
      field_simp [hne]
      ring
    rw [inner_sub_right] at hdiff
    linarith
  have hv_max_not : v_max - g₀ ∉ vectorSpan ℝ G := by
    intro hmem
    have h0 : ⟪e₁, v_max - g₀⟫ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp he₁W _ hmem
    linarith
  have hv_min_not : v_min - g₀ ∉ vectorSpan ℝ G := by
    intro hmem
    have h0 : ⟪e₁, v_min - g₀⟫ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp he₁W _ hmem
    linarith
  have hF₁ := ridge_facet_of_extreme_normal hG hg₀ (subset_convexHull ℝ (s : Set E) hv_max_s)
    hu₁_ne hu₁W hu₁_le hu₁_vmax hv_max_not
  have hF₂ := ridge_facet_of_extreme_normal hG hg₀ (subset_convexHull ℝ (s : Set E) hv_min_s)
    hu₂_ne hu₂W hu₂_le hu₂_vmin hv_min_not
  refine ⟨exposedFace (convexHull ℝ (s : Set E)) u₁ ⟪u₁, g₀⟫,
    exposedFace (convexHull ℝ (s : Set E)) u₂ ⟪u₂, g₀⟫,
    hF₁.1, hF₂.1, hF₁.2, hF₂.2, ?_⟩
  have hsup₁ : IsSupportingHyperplane (convexHull ℝ (s : Set E)) u₁ ⟪u₁, g₀⟫ :=
    ⟨hu₁_ne, hu₁_le, g₀, hg₀P, rfl⟩
  have hsup₂ : IsSupportingHyperplane (convexHull ℝ (s : Set E)) u₂ ⟪u₂, g₀⟫ :=
    ⟨hu₂_ne, hu₂_le, g₀, hg₀P, rfl⟩
  rw [hF₁.1.vectorSpan_eq_orthogonal _ _ u₁ ⟪u₁, g₀⟫ hsup₁ rfl,
    hF₂.1.vectorSpan_eq_orthogonal _ _ u₂ ⟪u₂, g₀⟫ hsup₂ rfl]
  intro heq
  set w := e₁ - m_max • e₂
  have hw₁ : w ∈ (ℝ ∙ u₁)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp only [u₁, w, inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, he₁e₁, he₂e₂, horth, horth']
    ring
  rw [heq, Submodule.mem_orthogonal_singleton_iff_inner_right] at hw₁
  have hw₂ : ⟪u₂, w⟫ = m_max - m_min := by
    simp only [u₂, w, inner_neg_left, inner_add_left, inner_sub_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, he₁e₁, he₂e₂, horth, horth']
    ring
  linarith

/-- The belt of facets parallel to any set `G` in a convex polytope `P` is finite. -/
theorem parallelBelt_finite (P G : Set E) (hP : IsConvexPolytope P) :
    (parallelBelt P G).Finite := by
  exact (finite_properExposedFaces P hP).subset (fun _ hF => hF.1.1)

private lemma even_ncard_of_fixedPointFree_involution {α : Type*} {A : Set α}
    (hfin : A.Finite) {f : α → α}
    (hmaps : ∀ x ∈ A, f x ∈ A)
    (hinv : ∀ x ∈ A, f (f x) = x)
    (hne : ∀ x ∈ A, f x ≠ x) :
    Even A.ncard := by
  suffices ∀ n : ℕ, ∀ A : Set α, A.Finite → A.ncard = n →
      (∀ x ∈ A, f x ∈ A) → (∀ x ∈ A, f (f x) = x) → (∀ x ∈ A, f x ≠ x) → Even n from
    this A.ncard A hfin rfl hmaps hinv hne
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hfin hcard hmaps hinv hne
    rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [Set.ncard_empty] at hcard
      subst hcard
      exact ⟨0, rfl⟩
    · let B : Set α := A \ {x, f x}
      have hsub : ({x, f x} : Set α) ⊆ A := by
        intro y hy
        rcases hy with rfl | rfl
        · exact hx
        · exact hmaps x hx
      have hpair : ({x, f x} : Set α).ncard = 2 := Set.ncard_pair (hne x hx).symm
      have hsum : B.ncard + 2 = n := by
        rw [← hpair, Set.ncard_sdiff_add_ncard_of_subset hsub hfin, hcard]
      have hB_maps : ∀ y ∈ B, f y ∈ B := by
        intro y hy
        refine ⟨hmaps y hy.1, ?_⟩
        intro hfy
        apply hy.2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hfy ⊢
        rcases hfy with h1 | h2
        · right
          rw [← hinv y hy.1, h1]
        · left
          rw [← hinv y hy.1, h2, hinv x hx]
      have hB_even : Even B.ncard :=
        ih B.ncard (by omega) B hfin.sdiff rfl hB_maps
          (fun y hy => hinv y hy.1) (fun y hy => hne y hy.1)
      rcases hB_even with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩

/-- For every `(d - 2)`-face `G` of a centrally symmetric full-dimensional convex polytope,
the parallel belt `parallelBelt P G` has even cardinality at least `4`. -/
theorem parallelBelt_ncard_even_ge_four [FiniteDimensional ℝ E] (P G : Set E)
    (hP : IsFullDimPolytope P) (hsym : IsCentrallySymmetric P) (hG : IsRidge P G) :
    ∃ m : ℕ, 2 ≤ m ∧ (parallelBelt P G).ncard = 2 * m := by
  classical
  rcases hsym with ⟨c, hc⟩
  have hfin : (parallelBelt P G).Finite := parallelBelt_finite P G hP.1
  have hmaps : ∀ F ∈ parallelBelt P G, reflectPoint c '' F ∈ parallelBelt P G := by
    intro F hF
    refine ⟨IsFacet.reflect P F c hc hF.1, ?_⟩
    rw [vectorSpan_reflectPoint]
    exact hF.2
  have hinv : ∀ F ∈ parallelBelt P G,
      reflectPoint c '' (reflectPoint c '' F) = F := by
    intro F _
    rw [← Set.image_comp]
    simp only [Function.comp_def, reflectPoint_involutive, Set.image_id']
  have hne : ∀ F ∈ parallelBelt P G, reflectPoint c '' F ≠ F := by
    intro F hF
    exact IsFacet.reflect_ne_self P F c (hP.1.convex) hP.2 hc hF.1
  have heven : Even (parallelBelt P G).ncard :=
    even_ncard_of_fixedPointFree_involution hfin hmaps hinv hne
  rcases heven with ⟨m, hm⟩
  rcases IsRidge.exists_two_nonparallel_facets P G hP hG with
    ⟨F₁, F₂, hF₁, hF₂, hGF₁, hGF₂, hne_span⟩
  have hF₁_mem : F₁ ∈ parallelBelt P G := ⟨hF₁, vectorSpan_mono ℝ hGF₁⟩
  have hF₂_mem : F₂ ∈ parallelBelt P G := ⟨hF₂, vectorSpan_mono ℝ hGF₂⟩
  have hF₁'_mem : reflectPoint c '' F₁ ∈ parallelBelt P G := hmaps F₁ hF₁_mem
  have hF₂'_mem : reflectPoint c '' F₂ ∈ parallelBelt P G := hmaps F₂ hF₂_mem
  have h12 : F₁ ≠ F₂ := fun h => hne_span (congrArg (vectorSpan ℝ) h)
  have h11' : F₁ ≠ reflectPoint c '' F₁ := (hne F₁ hF₁_mem).symm
  have h12' : F₁ ≠ reflectPoint c '' F₂ := fun h => by
    apply hne_span
    rw [h, vectorSpan_reflectPoint]
  have h21' : F₂ ≠ reflectPoint c '' F₁ := fun h => by
    apply hne_span
    rw [h, vectorSpan_reflectPoint]
  have h22' : F₂ ≠ reflectPoint c '' F₂ := (hne F₂ hF₂_mem).symm
  have h1'2' : reflectPoint c '' F₁ ≠ reflectPoint c '' F₂ := fun h => by
    apply hne_span
    have := congrArg (vectorSpan ℝ) h
    simpa only [vectorSpan_reflectPoint] using this
  have hsub :
      (({F₁, F₂, reflectPoint c '' F₁, reflectPoint c '' F₂} : Finset (Set E)) : Set (Set E)) ⊆
        parallelBelt P G := by
    intro F hF
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hF
    rcases hF with rfl | rfl | rfl | rfl
    · exact hF₁_mem
    · exact hF₂_mem
    · exact hF₁'_mem
    · exact hF₂'_mem
  have hcard :
      ({F₁, F₂, reflectPoint c '' F₁, reflectPoint c '' F₂} : Finset (Set E)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, h1'2', not_false_eq_true]
    · simp only [Finset.mem_insert, Finset.mem_singleton, h21', h22', or_self, not_false_eq_true]
    · simp only [Finset.mem_insert, Finset.mem_singleton, h12, h11', h12', or_self,
        not_false_eq_true]
  have h4 : 4 ≤ (parallelBelt P G).ncard := by
    rw [← hcard, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub hfin
  exact ⟨m, by omega, by omega⟩

/-- For a centrally symmetric full-dimensional convex polytope and any `(d - 2)`-face `G`,
the belt has `4` or `6` facets if and only if it has at most `6` facets. -/
theorem parallelBelt_ncard_eq_four_or_six_iff [FiniteDimensional ℝ E] (P G : Set E)
    (hP : IsFullDimPolytope P) (hsym : IsCentrallySymmetric P) (hG : IsRidge P G) :
    ((parallelBelt P G).ncard = 4 ∨ (parallelBelt P G).ncard = 6) ↔
      (parallelBelt P G).ncard ≤ 6 := by
  rcases parallelBelt_ncard_even_ge_four P G hP hsym hG with ⟨m, hm, hcard⟩
  omega

/-- In dimension `2`, the parallel belt of every ridge (vertex) consists of all facets (edges)
of the polytope. -/
theorem parallelBelt_eq_facets_of_finrank_two [FiniteDimensional ℝ E]
    (P G : Set E) (hd : Module.finrank ℝ E = 2) (hG : IsRidge P G) :
    parallelBelt P G = {F : Set E | IsFacet P F} := by
  have h0 : Module.finrank ℝ (vectorSpan ℝ G) = 0 := by
    have := hG.2
    omega
  have hbot : vectorSpan ℝ G = ⊥ := Submodule.finrank_eq_zero.mp h0
  ext F
  simp only [parallelBelt, Set.mem_ofPred_eq, hbot, bot_le, and_true]

private lemma vectorSpan_vadd_set (v : E) (S : Set E) :
    vectorSpan ℝ (v +ᵥ S) = vectorSpan ℝ S := by
  simp

private lemma isProperExposedFace_vadd {P F : Set E} (v : E) :
    IsProperExposedFace (v +ᵥ P) (v +ᵥ F) ↔ IsProperExposedFace P F := by
  have h : ∀ (A B : Set E) (w : E),
      IsProperExposedFace A B → IsProperExposedFace (w +ᵥ A) (w +ᵥ B) := by
    rintro A B w ⟨u, α, ⟨hu, hle, x₀, hx₀, hx₀eq⟩, rfl⟩
    refine ⟨u, ⟪u, w⟫ + α, ⟨hu, ?_, ⟨w +ᵥ x₀, ⟨x₀, hx₀, rfl⟩, ?_⟩⟩, ?_⟩
    · rintro y ⟨x, hx, rfl⟩
      simp only [vadd_eq_add, inner_add_right]
      linarith [hle x hx]
    · simp only [vadd_eq_add, inner_add_right, hx₀eq]
    · ext y
      simp only [Set.mem_vadd_set, exposedFace, Set.mem_ofPred_eq, vadd_eq_add]
      constructor
      · rintro ⟨x, ⟨hx, hxeq⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, by rw [inner_add_right, hxeq]⟩
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩
        rw [inner_add_right] at hy
        exact ⟨x, ⟨hx, by linarith⟩, rfl⟩
  refine ⟨fun h1 => ?_, h P F v⟩
  simpa only [neg_vadd_vadd] using h (v +ᵥ P) (v +ᵥ F) (-v) h1

private lemma isFacet_vadd {P F : Set E} (v : E) :
    IsFacet (v +ᵥ P) (v +ᵥ F) ↔ IsFacet P F := by
  rw [IsFacet, IsFacet, isProperExposedFace_vadd, vectorSpan_vadd_set]

private lemma isRidge_vadd {P G : Set E} (v : E) :
    IsRidge (v +ᵥ P) (v +ᵥ G) ↔ IsRidge P G := by
  rw [IsRidge, IsRidge, isProperExposedFace_vadd, vectorSpan_vadd_set]

private lemma parallelBelt_vadd_ncard (P G : Set E) (v : E) :
    (parallelBelt (v +ᵥ P) (v +ᵥ G)).ncard = (parallelBelt P G).ncard := by
  have himg : parallelBelt (v +ᵥ P) (v +ᵥ G) = (fun F : Set E => v +ᵥ F) '' parallelBelt P G := by
    ext F'
    constructor
    · rintro ⟨hfac, hspan⟩
      refine ⟨-v +ᵥ F', ⟨?_, ?_⟩, vadd_neg_vadd v F'⟩
      · rw [← isFacet_vadd v, vadd_neg_vadd]
        exact hfac
      · rw [vectorSpan_vadd_set]
        rwa [vectorSpan_vadd_set] at hspan
    · rintro ⟨F, ⟨hfac, hspan⟩, rfl⟩
      exact ⟨(isFacet_vadd v).mpr hfac, by simpa only [vectorSpan_vadd_set] using hspan⟩
  rw [himg, Set.ncard_image_of_injective]
  intro F₁ F₂ h
  simpa only [neg_vadd_vadd] using congrArg ((-v) +ᵥ ·) h

/-- The Venkov-McMullen conditions are invariant under translation. -/
theorem satisfiesVenkovMcMullenConditions_translate (P : Set E) (v : E)
    (hP : SatisfiesVenkovMcMullenConditions P) :
    SatisfiesVenkovMcMullenConditions (v +ᵥ P) := by
  classical
  have hsym_vadd : ∀ {S : Set E}, IsCentrallySymmetric S → IsCentrallySymmetric (v +ᵥ S) := by
    rintro S ⟨c, hc⟩
    refine ⟨v + c, fun x => ?_⟩
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, Set.mem_vadd_set_iff_neg_vadd_mem, hc (-v +ᵥ x)]
    have hpt : -v +ᵥ reflectPoint (v + c) x = reflectPoint c (-v +ᵥ x) := by
      simp only [reflectPoint, vadd_eq_add, smul_add, two_smul]
      abel
    rw [hpt]
  rcases hP with ⟨⟨⟨s, hs⟩, hint⟩, hsym, hfacets, hbelts⟩
  refine ⟨⟨?_, ?_⟩, hsym_vadd hsym, ?_, ?_⟩
  · let f := (AffineEquiv.constVAdd ℝ E v).toAffineMap
    refine ⟨s.image f, ?_⟩
    have hf : ∀ T : Set E, v +ᵥ T = f '' T := fun T => by
      ext y
      simp [f, Set.mem_vadd_set_iff_neg_vadd_mem]
    rw [hs, hf, AffineMap.image_convexHull, Finset.coe_image]
  · rcases hint with ⟨x, hx⟩
    have hEq : (Homeomorph.addLeft v) '' P = v +ᵥ P := by
      ext y
      simp [Set.mem_vadd_set_iff_neg_vadd_mem]
    refine ⟨v + x, ?_⟩
    rw [← hEq, ← (Homeomorph.addLeft v).image_interior]
    exact ⟨x, hx, rfl⟩
  · intro F hF
    have hF' : IsFacet P (-v +ᵥ F) := (isFacet_vadd v).mp (by simpa [vadd_neg_vadd] using hF)
    simpa [vadd_neg_vadd] using hsym_vadd (hfacets (-v +ᵥ F) hF')
  · intro G hG
    have hG' : IsRidge P (-v +ᵥ G) := (isRidge_vadd v).mp (by simpa [vadd_neg_vadd] using hG)
    have hcard := parallelBelt_vadd_ncard P (-v +ᵥ G) v
    rw [vadd_neg_vadd] at hcard
    rw [hcard]
    exact hbelts (-v +ᵥ G) hG'

end PaperLib.Geometry.Convex.VenkovMcMullenFdn.SymmetryBelts
