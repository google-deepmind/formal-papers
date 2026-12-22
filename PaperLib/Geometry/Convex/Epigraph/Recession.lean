module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Analysis.Convex.Recession.Basic

import Mathlib.Analysis.Convex.Cone.InnerDual
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Lineality Spaces, Orthogonal Decompositions, and Soltan's Dual-Cone Interior Lemma

Lineality spaces of convex sets, ray and unboundedness characterizations of recession cones,
lineality and relative interior orthogonal decompositions (`K = S_K ⊕ lin(K)` and
`rint(K) = rint(S_K) ⊕ lin(K)`), the subspace criterion for pointed cones, and Soltan's dual-cone
interior lemma for nontrivial salient closed convex cones.

## Main declarations

- `Convex.linealitySpace`: the lineality subspace `rec(K) ∩ (-rec(K))` of `K`, with
  `linealitySpace_def`, `mem_linealitySpace`, `mem_linealitySpace_iff_forall`,
  `linealitySpace_recessionCone`, `linealitySpace_empty`, `linealitySpace_univ`,
  `coe_linealitySpace_pointedCone`, and `linealitySpace_eq_bot_iff_inter_neg`.
- `Convex.mem_recessionCone_of_ray_mem`, `Convex.exists_nonzero_mem_recessionCone_of_not_isBounded`:
  closed convex ray membership and unboundedness extraction of nonzero recession directions.
- `Convex.mem_iff_starProjection_orthogonal_linealitySpace`,
  `Convex.recessionCone_inter_orthogonal_linealitySpace`,
  `Convex.linealitySpace_inter_orthogonal_eq_bot`: lineality decomposition `K = S_K ⊕ lin(K)`.
- `Convex.mem_intrinsicInterior_iff_starProjection_orthogonal_linealitySpace`,
  `Convex.intrinsicInterior_inter_linealitySpace_nonempty_iff`: relative interior decomposition
  `rint(K) = rint(S_K) ⊕ lin(K)` and subspace criterion `rint(C) ∩ lin(C) ≠ ∅ ↔ C = lin(C)`.
- `Convex.dualCone`, `Convex.exists_mem_intrinsicInterior_inter_intrinsicInterior_dualCone`:
  relative dual cone and Soltan's dual-cone interior lemma for nontrivial salient closed cones.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace Convex

/-! ### Lineality space -/

section LinealitySpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The lineality space of `K ⊆ E`, consisting of all `v` such that both `v` and `-v` belong to
`Set.recessionCone ℝ K`. Equivalently, `v ∈ linealitySpace K` iff every full line
`x + ℝ • v` starting at `x ∈ K` remains in `K`. -/
def linealitySpace (K : Set E) : Submodule ℝ E where
  carrier := (Set.recessionCone ℝ K : Set E) ∩ -(Set.recessionCone ℝ K : Set E)
  zero_mem' := ⟨(Set.recessionCone ℝ K).zero_mem, by simp⟩
  add_mem' := by
    rintro u v ⟨hu, hnu⟩ ⟨hv, hnv⟩
    refine ⟨(Set.recessionCone ℝ K).add_mem hu hv, ?_⟩
    rw [Set.mem_neg] at hnu hnv ⊢; rw [neg_add]; exact (Set.recessionCone ℝ K).add_mem hnu hnv
  smul_mem' := by
    rintro c v ⟨hv, hnv⟩
    rw [Set.mem_neg] at hnv
    rcases le_total 0 c with hc | hc
    · refine ⟨PointedCone.smul_mem _ hc hv, ?_⟩
      rw [Set.mem_neg, ← smul_neg]; exact PointedCone.smul_mem _ hc hnv
    · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
      refine ⟨?_, ?_⟩
      · rw [show c • v = (-c) • (-v) by simp]; exact PointedCone.smul_mem _ hnc hnv
      · rw [Set.mem_neg, ← neg_smul]; exact PointedCone.smul_mem _ hnc hv

/-- Definitional unfolding of the carrier of `Convex.linealitySpace`. -/
theorem linealitySpace_def (K : Set E) :
    (linealitySpace K : Set E) =
      (Set.recessionCone ℝ K : Set E) ∩ -(Set.recessionCone ℝ K : Set E) := by ext v; rfl

/-- Membership in `Convex.linealitySpace K` means both `v` and `-v` are recession directions. -/
@[simp, grind =]
theorem mem_linealitySpace {K : Set E} {v : E} :
    v ∈ linealitySpace K ↔
      v ∈ Set.recessionCone ℝ K ∧ -v ∈ Set.recessionCone ℝ K :=
  Iff.rfl

/-- A vector belongs to `Convex.linealitySpace K` iff every full line through any point of `K` in
that direction remains inside `K`. -/
theorem mem_linealitySpace_iff_forall {K : Set E} {v : E} :
    v ∈ linealitySpace K ↔ ∀ x ∈ K, ∀ t : ℝ, x + t • v ∈ K := by
  refine ⟨fun ⟨hv, hnv⟩ x hx t ↦ ?_, fun h ↦
    ⟨Set.mem_recessionCone.mpr fun x hx t _ ↦ h x hx t,
      Set.mem_recessionCone.mpr fun x hx t _ ↦ by
        simpa [smul_neg, neg_smul] using h x hx (-t)⟩⟩
  rcases le_total 0 t with ht | ht
  · exact Set.mem_recessionCone.mp hv x hx t ht
  · simpa [smul_neg, neg_smul] using Set.mem_recessionCone.mp hnv x hx (-t) (neg_nonneg.mpr ht)

@[simp]
theorem linealitySpace_recessionCone (K : Set E) :
    linealitySpace (Set.recessionCone ℝ K : Set E) = linealitySpace K := by
  ext v; simp [PointedCone.recessionCone_coe]

@[simp] theorem linealitySpace_empty : linealitySpace (∅ : Set E) = ⊤ := by ext v; simp

@[simp] theorem linealitySpace_univ : linealitySpace (Set.univ : Set E) = ⊤ := by ext v; simp

/-- The lineality space of a pointed cone `C` has carrier `C ∩ (-C)`. -/
theorem coe_linealitySpace_pointedCone (C : PointedCone ℝ E) :
    (linealitySpace (C : Set E) : Set E) = (C : Set E) ∩ -(C : Set E) := by
  ext v; simp [PointedCone.recessionCone_coe]

/-- The lineality space is trivial iff the recession cone contains no nonzero opposite pair. -/
theorem linealitySpace_eq_bot_iff_inter_neg (K : Set E) :
    linealitySpace K = ⊥ ↔
      (Set.recessionCone ℝ K : Set E) ∩ -(Set.recessionCone ℝ K : Set E) = {0} := by
  rw [← linealitySpace_def, ← Submodule.bot_coe (R := ℝ) (M := E), SetLike.coe_set_eq]

end LinealitySpace

/-! ### Recession rays and unboundedness -/

section RecessionRays

/-- For a closed convex set `K`, any direction `w` admitting a ray `x₀ + [0, ∞) • w ⊆ K` from
some `x₀ ∈ K` lies in `Set.recessionCone ℝ K`. -/
theorem mem_recessionCone_of_ray_mem {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set F} (hconv : Convex ℝ K) (hclosed : IsClosed K) {x₀ w : F} (hx₀ : x₀ ∈ K)
    (hray : ∀ t : ℝ, 0 ≤ t → x₀ + t • w ∈ K) : w ∈ Set.recessionCone ℝ K := by
  change w ∈ (Set.recessionCone ℝ K : Set F)
  rw [hconv.recessionCone_eq_asymptoticCone hclosed ⟨x₀, hx₀⟩, mem_asymptoticCone_iff]
  refine (tendsto_id.atTop_smul_const_tendsto_asymptoticNhds w).asymptoticNhds_vadd_const x₀
    |>.frequently (Eventually.frequently ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa [vadd_eq_add, add_comm] using hray t ht

/-- Every nonempty unbounded closed convex set in a finite-dimensional real normed space has a
nonzero recession direction. -/
theorem exists_nonzero_mem_recessionCone_of_not_isBounded {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : Set F} (hconv : Convex ℝ K)
    (hclosed : IsClosed K) (hne : K.Nonempty) (hunbdd : ¬ Bornology.IsBounded K) :
    ∃ w ∈ Set.recessionCone ℝ K, w ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hex : ∀ k : ℕ, ∃ x ∈ K, (k : ℝ) + 1 ≤ ‖x - x₀‖ := fun k ↦ by
    by_contra h; push Not at h; apply hunbdd
    exact (Metric.isBounded_closedBall (x := x₀) (r := (k : ℝ) + 1)).subset fun x hx ↦
      by rw [Metric.mem_closedBall, dist_eq_norm]; exact (h x hx).le
  choose seq hseqK hseqNorm using hex
  let u : ℕ → F := fun k ↦ ‖seq k - x₀‖⁻¹ • (seq k - x₀)
  have hu_mem : ∀ k, u k ∈ Metric.sphere (0 : F) 1 := fun k ↦ by
    have hpos : 0 < ‖seq k - x₀‖ := lt_of_lt_of_le (by positivity) (hseqNorm k)
    rw [Metric.mem_sphere, dist_zero_right]; dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  obtain ⟨w, hwSphere, φ, hφmono, hφtend⟩ := (isCompact_sphere (0 : F) 1).isSeqCompact hu_mem
  refine ⟨w, mem_recessionCone_of_ray_mem hconv hclosed hx₀ fun t ht ↦ ?_,
    fun h0 ↦ by simp [h0] at hwSphere⟩
  refine hclosed.mem_of_tendsto (tendsto_const_nhds.add (hφtend.const_smul t)) ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil t)] with k hk
  have htk : t ≤ ‖seq (φ k) - x₀‖ := by
    have h1 : t ≤ (Nat.ceil t : ℝ) := Nat.le_ceil t
    have h2 : (Nat.ceil t : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have h3 : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hφmono.id_le k)
    linarith [hseqNorm (φ k)]
  have hpos : 0 < ‖seq (φ k) - x₀‖ := lt_of_lt_of_le (by positivity) (hseqNorm (φ k))
  set α : ℝ := t / ‖seq (φ k) - x₀‖
  change x₀ + t • u (φ k) ∈ K
  rw [show x₀ + t • u (φ k) = (1 - α) • x₀ + α • seq (φ k) by
    dsimp [u, α]; rw [smul_smul, div_eq_mul_inv]; module]
  exact hconv hx₀ (hseqK (φ k)) (by linarith [(div_le_one hpos).mpr htk])
    (div_nonneg ht hpos.le) (by ring)

end RecessionRays

/-! ### Lineality decomposition and relative interior decomposition -/

section Decompositions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Lineality decomposition** (`K = S_K ⊕ lin(K)`): membership in `K` depends only on the
orthogonal projection onto `(linealitySpace K)ᗮ`. -/
theorem mem_iff_starProjection_orthogonal_linealitySpace (K : Set E) (x : E) :
    x ∈ K ↔ (linealitySpace K)ᗮ.starProjection x ∈ K := by
  set M := linealitySpace K
  have hsplit : x = Mᗮ.starProjection x + M.starProjection x := by
    rw [Submodule.starProjection_orthogonal_val, sub_add_cancel]
  have hM := M.starProjection_apply_mem x
  constructor
  · intro hx; rw [Submodule.starProjection_orthogonal_val]
    simpa [sub_eq_add_neg] using (mem_linealitySpace_iff_forall.mp hM) x hx (-1)
  · intro hp
    simpa [← hsplit] using (mem_linealitySpace_iff_forall.mp hM) (Mᗮ.starProjection x) hp 1

/-- For any nonempty set `K`, the recession cone of `K ∩ (linealitySpace K)ᗮ` equals
`Set.recessionCone ℝ K ∩ (linealitySpace K)ᗮ`. -/
theorem recessionCone_inter_orthogonal_linealitySpace {K : Set E} (hK : K.Nonempty) :
    (Set.recessionCone ℝ (K ∩ ((linealitySpace K)ᗮ : Set E)) : Set E) =
      (Set.recessionCone ℝ K : Set E) ∩ ((linealitySpace K)ᗮ : Set E) := by
  set M := linealitySpace K; ext v; simp only [SetLike.mem_coe, Set.mem_inter_iff]
  constructor
  · intro hv; obtain ⟨x₀, hx₀⟩ := hK
    have hp₀ : Mᗮ.starProjection x₀ ∈ K ∩ (Mᗮ : Set E) :=
      ⟨(mem_iff_starProjection_orthogonal_linealitySpace K x₀).mp hx₀,
        Mᗮ.starProjection_apply_mem x₀⟩
    have hvL : v ∈ Mᗮ := by
      have h1 := Set.mem_recessionCone.mp hv _ hp₀ 1 zero_le_one
      rw [show v = Mᗮ.starProjection x₀ + (1 : ℝ) • v - Mᗮ.starProjection x₀ by simp]
      exact Mᗮ.sub_mem h1.2 hp₀.2
    refine ⟨Set.mem_recessionCone.mpr fun x hx t ht ↦ ?_, hvL⟩
    have hstep : Mᗮ.starProjection x + t • v ∈ K := (Set.mem_recessionCone.mp hv _
      ⟨(mem_iff_starProjection_orthogonal_linealitySpace K x).mp hx,
        Mᗮ.starProjection_apply_mem x⟩ t ht).1
    rw [show x + t • v = (Mᗮ.starProjection x + t • v) + M.starProjection x by
      rw [Submodule.starProjection_orthogonal_val]; abel]
    simpa using (mem_linealitySpace_iff_forall.mp (M.starProjection_apply_mem x)) _ hstep 1
  · rintro ⟨hvK, hvL⟩; exact Set.mem_recessionCone.mpr fun x hx t ht ↦
      ⟨Set.mem_recessionCone.mp hvK x hx.1 t ht, Mᗮ.add_mem hx.2 (Mᗮ.smul_mem t hvL)⟩

/-- For any nonempty set `K`, the orthogonal section `K ∩ (linealitySpace K)ᗮ` has trivial
lineality space. -/
theorem linealitySpace_inter_orthogonal_eq_bot {K : Set E} (hK : K.Nonempty) :
    linealitySpace (K ∩ ((linealitySpace K)ᗮ : Set E)) = ⊥ := by
  rw [linealitySpace_eq_bot_iff_inter_neg, recessionCone_inter_orthogonal_linealitySpace hK]
  ext v; simp only [Set.mem_inter_iff, Set.mem_neg, Set.mem_singleton_iff]
  exact ⟨fun ⟨⟨hv, hvL⟩, ⟨hnv, _⟩⟩ ↦ inner_self_eq_zero.mp
    ((Submodule.mem_orthogonal (linealitySpace K) v).mp hvL v ⟨hv, hnv⟩),
    fun h ↦ by simp [h]⟩

/-- **Relative interior decomposition** (`rint(K) = rint(S_K) ⊕ lin(K)`): membership in the
intrinsic interior of `K` depends only on the orthogonal projection onto `(linealitySpace K)ᗮ`. -/
theorem mem_intrinsicInterior_iff_starProjection_orthogonal_linealitySpace (K : Set E) (x : E) :
    x ∈ intrinsicInterior ℝ K ↔
      (linealitySpace K)ᗮ.starProjection x ∈
        intrinsicInterior ℝ (K ∩ ((linealitySpace K)ᗮ : Set E)) := by
  set M := linealitySpace K
  let φ : (Mᗮ × M) ≃ₗ[ℝ] E :=
    { toFun := fun p ↦ (p.1 : E) + (p.2 : E)
      invFun := fun y ↦ (Mᗮ.orthogonalProjectionOnto y, M.orthogonalProjectionOnto y)
      map_add' := fun p q ↦ by simp [add_add_add_comm]
      map_smul' := fun c p ↦ by simp [smul_add]
      left_inv := fun p ↦ by
        ext1 <;> ext <;> rw [Submodule.coe_orthogonalProjectionOnto_apply]
        · exact Submodule.eq_starProjection_of_mem_orthogonal' p.1.property
            (M.le_orthogonal_orthogonal p.2.property) rfl
        · exact Submodule.eq_starProjection_of_mem_orthogonal' p.2.property p.1.property
            (add_comm _ _)
      right_inv := fun y ↦ by
        simp [Submodule.coe_orthogonalProjectionOnto_apply,
          Submodule.starProjection_orthogonal_val] }
  let S : Set Mᗮ := ((↑) : Mᗮ → E) ⁻¹' K
  have himg : (φ : Mᗮ × M → E) '' (S ×ˢ (Set.univ : Set M)) = K := by
    ext y; constructor
    · rintro ⟨⟨p, q⟩, ⟨hp, -⟩, rfl⟩
      rw [show (φ : Mᗮ × M → E) (p, q) = (p : E) + (q : E) from rfl,
        mem_iff_starProjection_orthogonal_linealitySpace,
        Submodule.eq_starProjection_of_mem_orthogonal' p.property
          (M.le_orthogonal_orthogonal q.property) rfl]
      exact hp
    · intro hy
      refine ⟨(Mᗮ.orthogonalProjectionOnto y, M.orthogonalProjectionOnto y), ⟨?_, trivial⟩,
        φ.right_inv y⟩
      change (Mᗮ.orthogonalProjectionOnto y : E) ∈ K
      rw [Submodule.coe_orthogonalProjectionOnto_apply]
      exact (mem_iff_starProjection_orthogonal_linealitySpace K y).mp hy
  have hriK : intrinsicInterior ℝ K =
      (φ : Mᗮ × M → E) '' (intrinsicInterior ℝ S ×ˢ (Set.univ : Set M)) := by
    rw [← himg]
    have himg' := φ.toAffineEquiv.intrinsicInterior_image (S ×ˢ (Set.univ : Set M))
    rwa [intrinsicInterior_prod_eq, TauCeti.intrinsicInterior_univ] at himg'
  have hriS : intrinsicInterior ℝ (K ∩ (Mᗮ : Set E)) =
      ((↑) : Mᗮ → E) '' intrinsicInterior ℝ S := by
    rw [← show ((↑) : Mᗮ → E) '' S = K ∩ (Mᗮ : Set E) by ext y; simp [S, and_comm]]
    exact Mᗮ.subtypeₗᵢ.toAffineIsometry.intrinsicInterior_image S
  rw [hriK, hriS]
  constructor
  · rintro ⟨⟨p, q⟩, ⟨hp, -⟩, rfl⟩
    exact ⟨p, hp, (Submodule.eq_starProjection_of_mem_orthogonal' p.property
      (M.le_orthogonal_orthogonal q.property) rfl).symm⟩
  · rintro ⟨p, hp, hpq⟩
    refine ⟨(p, M.orthogonalProjectionOnto x), ⟨hp, trivial⟩, ?_⟩
    simp [φ, Submodule.coe_orthogonalProjectionOnto_apply, hpq,
      Submodule.starProjection_orthogonal_val]

/-- **Subspace criterion for convex cones**: the intrinsic interior of a pointed cone `C` meets
its lineality space iff `C` coincides with its lineality space (i.e. `C` is a linear subspace). -/
theorem intrinsicInterior_inter_linealitySpace_nonempty_iff (C : PointedCone ℝ E) :
    (intrinsicInterior ℝ (C : Set E) ∩ (linealitySpace (C : Set E) : Set E)).Nonempty ↔
      (C : Set E) = (linealitySpace (C : Set E) : Set E) := by
  set M := linealitySpace (C : Set E); set S : Set E := (C : Set E) ∩ (Mᗮ : Set E)
  constructor
  · rintro ⟨x, hxri, hxM⟩
    have h0S : (0 : E) ∈ intrinsicInterior ℝ S := by
      have h := (mem_intrinsicInterior_iff_starProjection_orthogonal_linealitySpace
        (C : Set E) x).mp hxri
      rwa [show Mᗮ.starProjection x = 0 by
        rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_eq_self_iff.mpr hxM,
          sub_self]] at h
    have hS0 : S = {0} := by
      refine subset_antisymm ?_ (Set.singleton_subset_iff.mpr ⟨C.zero_mem, Mᗮ.zero_mem⟩)
      intro y hy; rw [Set.mem_singleton_iff]
      have hy_dir : y ∈ (affineSpan ℝ S).direction := by
        rw [direction_affineSpan]
        simpa using vsub_mem_vectorSpan ℝ hy ⟨C.zero_mem, Mᗮ.zero_mem⟩
      obtain ⟨ε, hεS, hεlt⟩ :=
        (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior h0S hy_dir).filter_mono
          nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Iio (0 : ℝ)))).exists
      have hnyC : -y ∈ C := by
        have h2 := PointedCone.smul_mem C (inv_pos.mpr (neg_pos.mpr hεlt)).le
          (show ε • y ∈ C by simpa using hεS.1)
        rwa [smul_smul, inv_neg, neg_mul, inv_mul_cancel₀ hεlt.ne, neg_one_smul] at h2
      have hyM : y ∈ M := by
        rw [mem_linealitySpace, PointedCone.recessionCone_coe]; exact ⟨hy.1, hnyC⟩
      exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal M y).mp hy.2 y hyM)
    refine subset_antisymm (fun z hz ↦ ?_) fun z hz ↦
      PointedCone.recessionCone_coe C ▸ (mem_linealitySpace.mp hz).1
    have hzS : Mᗮ.starProjection z ∈ S :=
      ⟨(mem_iff_starProjection_orthogonal_linealitySpace (C : Set E) z).mp hz,
        Mᗮ.starProjection_apply_mem z⟩
    rw [hS0, Set.mem_singleton_iff, Submodule.starProjection_orthogonal_val, sub_eq_zero] at hzS
    exact hzS ▸ M.starProjection_apply_mem z
  · intro hEq; refine ⟨0, ?_, M.zero_mem⟩
    rw [TauCeti.mem_intrinsicInterior_iff_eventually]
    refine ⟨subset_affineSpan ℝ _ C.zero_mem, Eventually.of_forall fun y hy ↦ ?_⟩
    have hy' : y ∈ (affineSpan ℝ (M.toAffineSubspace : Set E) : Set E) := by
      simpa [hEq] using hy
    rw [AffineSubspace.affineSpan_coe] at hy'; exact hEq ▸ hy'

end Decompositions

/-! ### Dual cones and Soltan's dual-cone interior lemma -/

section SoltanDualCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The dual cone of `C ⊆ E` relative to `L ≤ E`, consisting of `v ∈ L` with
`0 ≤ ⟪v, c⟫_ℝ` for every `c ∈ C`. -/
def dualCone (L : Submodule ℝ E) (C : Set E) : Set E :=
  {v ∈ (L : Set E) | ∀ c ∈ C, 0 ≤ ⟪v, c⟫_ℝ}

/-- Definitional unfolding of `Convex.dualCone`. -/
theorem dualCone_def (L : Submodule ℝ E) (C : Set E) :
    dualCone L C = {v ∈ (L : Set E) | ∀ c ∈ C, 0 ≤ ⟪v, c⟫_ℝ} := by ext v; rfl

@[simp, grind =]
theorem mem_dualCone {L : Submodule ℝ E} {C : Set E} {v : E} :
    v ∈ dualCone L C ↔ v ∈ L ∧ ∀ c ∈ C, 0 ≤ ⟪v, c⟫_ℝ := Iff.rfl

/-- `0` always belongs to `Convex.dualCone L C`. -/
theorem zero_mem_dualCone (L : Submodule ℝ E) (C : Set E) : (0 : E) ∈ dualCone L C :=
  ⟨L.zero_mem, fun _ _ ↦ by simp⟩

/-- `Convex.dualCone L C` is closed for any subspace `L` and set `C`. -/
theorem isClosed_dualCone [FiniteDimensional ℝ E] (L : Submodule ℝ E) (C : Set E) :
    IsClosed (dualCone L C) := by
  rw [show dualCone L C = (L : Set E) ∩ ⋂ c ∈ C, {v : E | 0 ≤ ⟪v, c⟫_ℝ} by
    ext v; simp]
  exact L.isClosed_of_finiteDimensional.inter
    (isClosed_biInter fun _ _ ↦
      isClosed_le continuous_const (continuous_id.inner continuous_const))

/-- `Convex.dualCone L C` is convex for any subspace `L` and set `C`. -/
theorem convex_dualCone (L : Submodule ℝ E) (C : Set E) : Convex ℝ (dualCone L C) := by
  rintro x ⟨hxL, hx⟩ y ⟨hyL, hy⟩ a b ha hb _
  refine ⟨L.add_mem (L.smul_mem a hxL) (L.smul_mem b hyL), fun c hc ↦ ?_⟩
  rw [inner_add_left, inner_smul_left, inner_smul_left]; simp only [conj_trivial]
  exact add_nonneg (mul_nonneg ha (hx c hc)) (mul_nonneg hb (hy c hc))

private lemma norm_inv_smul_unit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : F} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private lemma interior_innerDual_nonempty_of_salient {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (C : ProperCone ℝ F)
    (hsal : ∀ x ∈ C, -x ∈ C → x = 0) :
    (interior (ProperCone.innerDual (C : Set F) : Set F)).Nonempty := by
  set D : ProperCone ℝ F := ProperCone.innerDual (C : Set F)
  rw [Convex.interior_nonempty_iff_affineSpan_eq_top D.convex]; by_contra hne
  have hspan_ne : Submodule.span ℝ (D : Set F) ≠ ⊤ := by
    intro htop; apply hne; rw [eq_top_iff]; intro x _
    have hdir : (affineSpan ℝ (D : Set F)).direction = Submodule.span ℝ (D : Set F) := by
      rw [direction_affineSpan]
      refine le_antisymm ?_ (Submodule.span_le.mpr fun y hy ↦ by
        simpa using vsub_mem_vectorSpan ℝ hy D.zero_mem)
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)
    have hx : x ∈ (affineSpan ℝ (D : Set F)).direction := hdir ▸ (htop ▸ trivial)
    simpa using AffineSubspace.vadd_mem_of_mem_direction hx (subset_affineSpan ℝ _ D.zero_mem)
  have horth_ne : (Submodule.span ℝ (D : Set F))ᗮ ≠ ⊥ := fun hbot ↦ hspan_ne (by
    rw [← Submodule.orthogonal_orthogonal (Submodule.span ℝ (D : Set F)), hbot,
      Submodule.bot_orthogonal_eq_top])
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  have hx_inner : ∀ y ∈ D, ⟪y, x⟫_ℝ = 0 := fun y hy ↦
    (Submodule.mem_orthogonal (Submodule.span ℝ (D : Set F)) x).mp hx y (Submodule.subset_span hy)
  exact hx0 (hsal x
    ((ProperCone.innerDual_innerDual C).symm ▸ fun y hy ↦ by
      change 0 ≤ ⟪y, x⟫_ℝ; rw [hx_inner y hy])
    ((ProperCone.innerDual_innerDual C).symm ▸ fun y hy ↦ by
      change 0 ≤ ⟪y, -x⟫_ℝ; rw [inner_neg_right, hx_inner y hy, neg_zero]))

private lemma mem_interior_innerDual_iff {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (C : ProperCone ℝ F) (v : F) :
    v ∈ interior (ProperCone.innerDual (C : Set F) : Set F) ↔
      ∀ w ∈ C, w ≠ 0 → 0 < ⟪v, w⟫_ℝ := by
  constructor
  · intro hv w hw hw0
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hv)
    set z : F := v - (r / (2 * ‖w‖)) • w
    have hz : z ∈ ProperCone.innerDual (C : Set F) := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, show z - v = -(r / (2 * ‖w‖)) • w by
        dsimp [z]; rw [sub_sub_cancel_left, neg_smul]]
      rw [norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hw0))),
        div_mul_eq_mul_div, mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hw0)]
      linarith
    have hnonneg : 0 ≤ ⟪w, z⟫_ℝ := hz hw
    dsimp [z] at hnonneg
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm] at hnonneg
    have hpos : 0 < r / (2 * ‖w‖) * ‖w‖ ^ 2 := by have := norm_pos_iff.mpr hw0; positivity
    linarith
  · intro hpos; set K : Set F := (C : Set F) ∩ Metric.sphere (0 : F) 1
    rcases K.eq_empty_or_nonempty with hKempty | hKne
    · have hC0 : (C : Set F) = {0} := subset_antisymm (fun w hw ↦ by
        rw [Set.mem_singleton_iff]; by_contra hw0
        have hu : ‖w‖⁻¹ • w ∈ K := ⟨C.smul_mem hw (inv_nonneg.mpr (norm_nonneg w)), by
          rw [Metric.mem_sphere, dist_zero_right, norm_inv_smul_unit hw0]⟩
        rw [hKempty] at hu; exact hu) (Set.singleton_subset_iff.mpr C.zero_mem)
      have hD : (ProperCone.innerDual (C : Set F) : Set F) = Set.univ := by
        ext z; simp only [SetLike.mem_coe, ProperCone.mem_innerDual, Set.mem_univ, iff_true]
        intro w hw; simp [show w = 0 by rwa [← SetLike.mem_coe, hC0, Set.mem_singleton_iff] at hw]
      rw [hD, interior_univ]; exact trivial
    · obtain ⟨w₀, hw₀K, hw₀min⟩ :=
        ((isCompact_sphere (0 : F) 1).inter_left C.isClosed).exists_isMinOn hKne
          ((Continuous.inner continuous_const continuous_id :
            Continuous (fun x : F ↦ ⟪v, x⟫_ℝ)).continuousOn)
      have hw₀0 : w₀ ≠ 0 := fun h0 ↦ by have := hw₀K.2; simp [h0] at this
      refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
        (Metric.ball_mem_nhds v (hpos w₀ hw₀K.1 hw₀0)) fun z hz w hw ↦ ?_)
      by_cases hw0 : w = 0
      · simp [hw0]
      set u : F := ‖w‖⁻¹ • w
      have hmin : ⟪v, w₀⟫_ℝ ≤ ⟪v, u⟫_ℝ := by
        simpa using hw₀min ⟨C.smul_mem hw (inv_nonneg.mpr (norm_nonneg w)), by
          rw [Metric.mem_sphere, dist_zero_right, norm_inv_smul_unit hw0]⟩
      have hcs := abs_real_inner_le_norm u (z - v)
      rw [norm_inv_smul_unit hw0, one_mul] at hcs
      have hdist : ‖z - v‖ < ⟪v, w₀⟫_ℝ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz
      have huz : 0 < ⟪u, z⟫_ℝ := by
        have h1 : ⟪u, z⟫_ℝ = ⟪v, u⟫_ℝ + ⟪u, z - v⟫_ℝ := by
          rw [inner_sub_right, real_inner_comm v u]; ring
        linarith [(neg_le_abs _).trans hcs, hdist, hmin, h1]
      change 0 ≤ ⟪w, z⟫_ℝ
      rw [show ⟪w, z⟫_ℝ = ‖w‖ * ⟪u, z⟫_ℝ by
        dsimp [u]; rw [inner_smul_left]; simp only [conj_trivial]
        field_simp [norm_ne_zero_iff.mpr hw0]]
      exact mul_nonneg (norm_nonneg w) huz.le

private lemma exists_mem_intrinsicInterior_inter_interior_innerDual {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (C : ProperCone ℝ F) (hne : (C : Set F) ≠ {0}) (hsal : ∀ x ∈ C, -x ∈ C → x = 0) :
    ∃ n ∈ intrinsicInterior ℝ (C : Set F) ∩
      interior (ProperCone.innerDual (C : Set F) : Set F),
      ∀ w ∈ C, w ≠ 0 → 0 < ⟪n, w⟫_ℝ := by
  obtain ⟨u, hu⟩ := interior_innerDual_nonempty_of_salient C hsal
  have hu_pos : ∀ w ∈ C, w ≠ 0 → 0 < ⟪u, w⟫_ℝ :=
    (mem_interior_innerDual_iff C u).mp hu
  obtain ⟨w₁, hw₁C, hw₁0⟩ : ∃ w ∈ C, w ≠ 0 := by
    by_contra h; push Not at h
    exact hne (subset_antisymm (fun w hw ↦ Set.mem_singleton_iff.mpr (h w hw))
      (Set.singleton_subset_iff.mpr C.zero_mem))
  set B : Set F := {x ∈ (C : Set F) | ⟪u, x⟫_ℝ = 1}
  have hBne : B.Nonempty := ⟨(⟪u, w₁⟫_ℝ)⁻¹ • w₁,
    C.smul_mem hw₁C (inv_nonneg.mpr (hu_pos w₁ hw₁C hw₁0).le), by
      rw [inner_smul_right, inv_mul_cancel₀ (hu_pos w₁ hw₁C hw₁0).ne']⟩
  have hBbdd : Bornology.IsBounded B := by
    set K : Set F := (C : Set F) ∩ Metric.sphere (0 : F) 1
    have hKne : K.Nonempty :=
      ⟨‖w₁‖⁻¹ • w₁, C.smul_mem hw₁C (inv_nonneg.mpr (norm_nonneg w₁)), by
        rw [Metric.mem_sphere, dist_zero_right, norm_inv_smul_unit hw₁0]⟩
    obtain ⟨w₀, hw₀K, hw₀min⟩ :=
      ((isCompact_sphere (0 : F) 1).inter_left C.isClosed).exists_isMinOn hKne
        ((Continuous.inner continuous_const continuous_id :
          Continuous (fun x : F ↦ ⟪u, x⟫_ℝ)).continuousOn)
    have hw₀0 : w₀ ≠ 0 := fun h0 ↦ by have := hw₀K.2; simp [h0] at this
    have hm : 0 < ⟪u, w₀⟫_ℝ := hu_pos w₀ hw₀K.1 hw₀0
    refine (Metric.isBounded_closedBall (x := (0 : F))
      (r := (⟪u, w₀⟫_ℝ)⁻¹)).subset fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hx0 : x = 0
    · simp [hx0, hm.le]
    have hle : ⟪u, w₀⟫_ℝ ≤ ⟪u, ‖x‖⁻¹ • x⟫_ℝ := by
      simpa using hw₀min ⟨C.smul_mem hx.1 (inv_nonneg.mpr (norm_nonneg x)), by
        rw [Metric.mem_sphere, dist_zero_right, norm_inv_smul_unit hx0]⟩
    rw [inner_smul_right, hx.2, mul_one] at hle
    exact (le_inv_comm₀ hm (norm_pos_iff.mpr hx0)).mp hle
  have hBconv : Convex ℝ B := fun x hx y hy a b ha hb hab ↦ ⟨C.convex hx.1 hy.1 ha hb hab, by
    rw [inner_add_right, inner_smul_right, inner_smul_right, hx.2, hy.2, mul_one, mul_one, hab]⟩
  obtain ⟨n₀, hn₀B, hn₀min⟩ := (Metric.isCompact_of_isClosed_isBounded
    (C.isClosed.inter (isClosed_eq (continuous_const.inner continuous_id) continuous_const))
    hBbdd).exists_isMinOn hBne ((continuous_norm (E := F)).pow 2).continuousOn
  have hn₀0 : n₀ ≠ 0 := fun h0 ↦ by have := hn₀B.2; simp [h0] at this
  have hn₀_int : n₀ ∈ interior (ProperCone.innerDual (C : Set F) : Set F) := by
    rw [mem_interior_innerDual_iff]; intro w hw hw0
    have hwu : 0 < ⟪u, w⟫_ℝ := hu_pos w hw hw0
    set x : F := (⟪u, w⟫_ℝ)⁻¹ • w
    have hxB : x ∈ B := ⟨C.smul_mem hw (inv_nonneg.mpr hwu.le), by
      dsimp [x]; rw [inner_smul_right, inv_mul_cancel₀ hwu.ne']⟩
    have hinner : 0 ≤ ⟪n₀, x - n₀⟫_ℝ := by
      by_contra hneg; push Not at hneg
      set d : F := x - n₀; set t : ℝ := min 1 (-⟪n₀, d⟫_ℝ / (‖d‖ ^ 2 + 1))
      have htpos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hneg) (by positivity))
      have hmin : ‖n₀‖ ^ 2 ≤ ‖n₀ + t • d‖ ^ 2 := by
        simpa using hn₀min (by
          rw [show n₀ + t • d = (1 - t) • n₀ + t • x by dsimp [d]; module]
          exact hBconv hn₀B hxB
            (by linarith [min_le_left 1 (-⟪n₀, d⟫_ℝ / (‖d‖ ^ 2 + 1))])
            htpos.le (by ring))
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos htpos,
        mul_pow] at hmin
      have htbound : t * (‖d‖ ^ 2 + 1) ≤ -⟪n₀, d⟫_ℝ :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < ‖d‖ ^ 2 + 1)).mp (min_le_right _ _)
      have hstep1 : t * ‖d‖ ^ 2 ≤ -⟪n₀, d⟫_ℝ := by nlinarith
      nlinarith
    have hnx : 0 < ⟪n₀, x⟫_ℝ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq] at hinner
      linarith [sq_pos_of_pos (norm_pos_iff.mpr hn₀0)]
    rw [show ⟪n₀, w⟫_ℝ = ⟪u, w⟫_ℝ * ⟪n₀, x⟫_ℝ by
      dsimp [x]; rw [inner_smul_right]; field_simp [hwu.ne']]
    exact mul_pos hwu hnx
  have hCne : (C : Set F).Nonempty := ⟨0, C.zero_mem⟩
  obtain ⟨p, hp⟩ := hCne.intrinsicInterior C.convex
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
      (1 - t) • n₀ + t • p ∈ interior (ProperCone.innerDual (C : Set F) : Set F) :=
    (isOpen_interior.preimage
      (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) • n₀ + t • p)).mem_nhds
      (by simpa using hn₀_int)
  obtain ⟨t, ht_int, ht_ioo⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  refine ⟨(1 - t) • n₀ + t • p, ⟨?_, ht_int⟩,
    (mem_interior_innerDual_iff C _).mp ht_int⟩
  refine C.convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
    hp (subset_intrinsicClosure hn₀B.1)
    ⟨t, 1 - t, ht_ioo.1, sub_pos.mpr ht_ioo.2, by ring, ?_⟩
  simp [add_comm]

/-- **Soltan's dual-cone interior lemma** (Soltan 2018, Corollary 3.1 & Proposition 2.4(6)): for
any nontrivial salient closed convex cone `C ⊆ L`, there exists
`n ∈ intrinsicInterior ℝ C ∩ intrinsicInterior ℝ (dualCone L C)` such that
`0 < ⟪n, w⟫_ℝ` for every nonzero `w ∈ C`. -/
theorem exists_mem_intrinsicInterior_inter_intrinsicInterior_dualCone [FiniteDimensional ℝ E]
    (L : Submodule ℝ E) {C : Set E} (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (hsub : C ⊆ (L : Set E)) (hcone : ∀ c ∈ C, ∀ t : ℝ, 0 ≤ t → t • c ∈ C)
    (hne : C ≠ {0}) (hpointed : C ∩ -C = {0}) :
    ∃ n ∈ intrinsicInterior ℝ C ∩ intrinsicInterior ℝ (dualCone L C),
      ∀ w ∈ C, w ≠ 0 → 0 < ⟪n, w⟫_ℝ := by
  have h0C : (0 : E) ∈ C := (hpointed.symm ▸ Set.mem_singleton (0 : E)).1
  let ι : L →ₗᵢ[ℝ] E := L.subtypeₗᵢ
  let CL : ProperCone ℝ L :=
    { carrier := ι ⁻¹' C
      add_mem' := fun {a b} ha hb ↦ by
        have h2 := hcone _ (hconv ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) 2 (by norm_num)
        simpa [ι, smul_add, smul_smul] using h2
      zero_mem' := h0C
      smul_mem' := fun c a ha ↦ hcone a ha c c.val_nonneg
      isClosed' := hclosed.preimage ι.continuous }
  have hCL_img : (ι : L → E) '' (CL : Set L) = C := by
    ext x; exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨⟨x, hsub hx⟩, hx, rfl⟩⟩
  have hCL_ne : (CL : Set L) ≠ {0} := fun h0 ↦ hne (by
    rw [← hCL_img, h0, Set.image_singleton, map_zero])
  have hCL_sal : ∀ x ∈ CL, -x ∈ CL → x = 0 := fun x hx hnx ↦ Subtype.ext (by
    have hmem : (x : E) ∈ C ∩ -C := ⟨hx, show -(x : E) ∈ C from hnx⟩
    rwa [hpointed, Set.mem_singleton_iff] at hmem)
  obtain ⟨nL, ⟨hnL_ri, hnL_int⟩, hnL_pos⟩ :=
    exists_mem_intrinsicInterior_inter_interior_innerDual CL hCL_ne hCL_sal
  have hDual_img :
      (ι : L → E) '' (ProperCone.innerDual (CL : Set L) : Set L) = dualCone L C := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, fun c hc ↦ by rw [real_inner_comm]; exact hy (x := ⟨c, hsub hc⟩) hc⟩
    · rintro ⟨hxL, hx⟩
      refine ⟨⟨x, hxL⟩, fun y hy ↦ ?_, rfl⟩
      change 0 ≤ ⟪y, ⟨x, hxL⟩⟫_ℝ; rw [real_inner_comm]; exact hx (y : E) hy
  refine ⟨ι nL, ⟨?_, ?_⟩,
      fun w hw hw0 ↦ hnL_pos ⟨w, hsub hw⟩ hw (fun h ↦ hw0 (congrArg Subtype.val h))⟩
  · rw [← hCL_img, show (ι : L → E) = ι.toAffineIsometry from rfl,
      ι.toAffineIsometry.intrinsicInterior_image]
    exact ⟨nL, hnL_ri, rfl⟩
  · rw [← hDual_img, show (ι : L → E) = ι.toAffineIsometry from rfl,
      ι.toAffineIsometry.intrinsicInterior_image]
    exact ⟨nL, interior_subset_intrinsicInterior hnL_int, rfl⟩

end SoltanDualCone

end Convex
