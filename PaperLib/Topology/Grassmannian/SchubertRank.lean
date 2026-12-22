module

public import PaperLib.Topology.Grassmannian.RealLocus
public import TauCeti.Topology.Grassmannian.Oriented

import PaperLib.Topology.Grassmannian.OrientedFlag
import TauCeti.LinearAlgebra.Matrix.Rank.Closed

/-!
# Oriented Ambient Stabilization, Coordinate Rank Loci, and Schubert Codimension Bounds

Reusable Layer 3 infrastructure on finite real, complex, and oriented Grassmannians
(`TauCeti.finiteGrassmannian 𝕜 r N` and `TauCeti.finiteOrientedGrassmannian r N`), covering:

1. **Oriented ambient stabilization (`G̃_{r,N} ↪ G̃_{r,M}`)**: `ambientInclusion` and
   `ambientStabilization` in `TauCeti.finiteOrientedGrassmannian`, lifting unoriented ambient
   inclusions as closed embeddings equivariant under orientation reversal and frame spans, with
   range consisting of oriented planes orthogonal to coordinates `≥ N`.
2. **Coordinate subspaces, restricted projections, Plücker basis support, and rank loci**:
   `coordSubspace`, `projCoordSpan`, fundamental dimension duality
   `finrank (projCoordSpan V I) + finrank (V.toEuclidean ⊓ coordSubspace 𝕜 N Iᶜ) = r`,
   closed rank loci `rankLocus`, `conjMap` and `toComplex` compatibility, `IsUnstablePair`,
   `unstableLocus`, `orientedRankLocus`, `orientedUnstableLocus`, and `pluckerSupport`.
3. **Schubert codimension formula and top-dimensional strata**: `rankLocusCodim`, exact
   characterizations of `zeroCoordLocus` (`Z_i`), `essentialCoordLocus` (`N_i`), and
   `coordPlaneInterLocus` (`D_{i,j}`), `rankLocusCodim_ge_of_isUnstablePair`, the complete
   equality classifications `rankLocusCodim_eq_iff*`, and intersection codimension/disjointness.
4. **Normal disk coordinates and `D_{i,j}^±` components**: `normalizedOrthCoordProj`,
   `coordPlaneInterLocusPos` (`D_{i,j}^+`), `coordPlaneInterLocusNeg` (`D_{i,j}^-`), splitting
   and disjointness, and `normalPlane` at `F ∈ N_i` with exact `t < 0` / `0 < t` sign criteria.

## Main declarations

* `TauCeti.finiteOrientedGrassmannian.ambientInclusion`
* `TauCeti.finiteOrientedGrassmannian.ambientStabilization`
* `TauCeti.finiteGrassmannian.coordSubspace`
* `TauCeti.finiteGrassmannian.projCoordSpan`
* `TauCeti.finiteGrassmannian.finrank_projCoordSpan_add_finrank_inf_compl`
* `TauCeti.finiteGrassmannian.rankLocus`
* `TauCeti.finiteGrassmannian.IsUnstablePair`
* `TauCeti.finiteGrassmannian.unstableLocus`
* `TauCeti.finiteGrassmannian.pluckerSupport`
* `TauCeti.finiteGrassmannian.rankLocusCodim`
* `TauCeti.finiteGrassmannian.zeroCoordLocus`
* `TauCeti.finiteGrassmannian.essentialCoordLocus`
* `TauCeti.finiteGrassmannian.coordPlaneInterLocus`
* `TauCeti.finiteGrassmannian.rankLocusCodim_ge_of_isUnstablePair`
* `TauCeti.finiteGrassmannian.rankLocusCodim_eq_iff`
* `TauCeti.finiteGrassmannian.coordPlaneInterLocusPos`
* `TauCeti.finiteGrassmannian.coordPlaneInterLocusNeg`
* `TauCeti.finiteGrassmannian.normalPlane`

## References

* Faqruddin Ali Azam, Edward Richmond, *On the generating function for intervals in Young's
  lattice*, arXiv:2107.09149 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bundle Module Set Topology
open scoped InnerProductSpace Matrix

namespace TauCeti

/-! ### 1. Oriented ambient stabilization -/

namespace finiteFullRankFrame

section AmbientInclusion

variable {𝕜 : Type*} [Field 𝕜] {r N M : ℕ}

/-- Extend each frame vector by zero in coordinates `≥ N` for `N ≤ M`. -/
def ambientInclusion (h : N ≤ M) (f : finiteFullRankFrame 𝕜 r N) : finiteFullRankFrame 𝕜 r M :=
  finiteFullRankFrame.map (Function.ExtendByZero.linearMap 𝕜 𝕜 (Fin.castLE h))
    (Function.extend_injective (Fin.castLE_injective h) 0) f

@[simp] theorem coe_ambientInclusion (h : N ≤ M) (f : finiteFullRankFrame 𝕜 r N) :
    (ambientInclusion h f).val = Function.ExtendByZero.linearMap 𝕜 𝕜 (Fin.castLE h) ∘ f.val :=
  finiteFullRankFrame.coe_map _ _ f

@[simp] theorem frameSpan_ambientInclusion (h : N ≤ M) (f : finiteFullRankFrame 𝕜 r N) :
    finiteGrassmannian.frameSpan (ambientInclusion h f) =
      finiteGrassmannian.ambientInclusion h (finiteGrassmannian.frameSpan f) := by
  apply Subtype.ext
  rw [finiteGrassmannian.coe_frameSpan, coe_ambientInclusion,
    finiteGrassmannian.coe_ambientInclusion, finiteGrassmannian.coe_frameSpan,
    Set.range_comp, Submodule.span_image]

@[fun_prop] theorem continuous_ambientInclusion [TopologicalSpace 𝕜] (h : N ≤ M) :
    Continuous (ambientInclusion (𝕜 := 𝕜) (r := r) h) :=
  finiteFullRankFrame.continuous_map _ _ (Function.ExtendByZero.continuous_linearMap 𝕜 _)

end AmbientInclusion

end finiteFullRankFrame

namespace finiteOrientedGrassmannian

section AmbientInclusion

variable {r : ℕ+} {N M L : ℕ}

private theorem extendByZero_eq_piLpExtendByZero (h : N ≤ M) (x : EuclideanSpace ℝ (Fin N)) :
    WithLp.toLp 2 (Function.ExtendByZero.linearMap ℝ ℝ (Fin.castLE h) x.ofLp) =
      LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb h) x := by
  ext j
  by_cases hj : (j : ℕ) < N
  · obtain ⟨i, rfl⟩ : j ∈ Set.range (Fin.castLE h) := by simpa [Fin.range_castLE] using hj
    change Function.ExtendByZero.linearMap ℝ ℝ (Fin.castLE h) x.ofLp (Fin.castLE h i) =
      LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb h) x (Fin.castLEEmb h i)
    rw [Function.ExtendByZero.linearMap_apply_of_injective ℝ (Fin.castLE_injective h),
      LinearIsometry.piLpExtendByZero_apply_apply]
  · have hnot : j ∉ Set.range (Fin.castLE h) := by simpa [Fin.range_castLE] using hj
    have hnot' : j ∉ Set.range (Fin.castLEEmb h) := by simpa [Fin.range_castLE] using hj
    change Function.ExtendByZero.linearMap ℝ ℝ (Fin.castLE h) x.ofLp j =
      LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb h) x j
    rw [Function.ExtendByZero.linearMap_apply_of_notMem_range ℝ _ hnot,
      LinearIsometry.piLpExtendByZero_apply_eq_zero hnot']

/-- Canonical linear equivalence identifying the tautological fibre over `V` with the
tautological fibre over `finiteGrassmannian.ambientInclusion h V`. -/
def ambientInclusionLinearEquiv (h : N ≤ M) (V : finiteGrassmannian ℝ r N) :
    finiteGrassmannian.Tautological ℝ r N V ≃ₗ[ℝ]
      finiteGrassmannian.Tautological ℝ r M (finiteGrassmannian.ambientInclusion h V) :=
  (LinearEquiv.ofEq _ _ (Submodule.range_starProjection V.toEuclidean)).trans <|
    ((Submodule.equivMapOfInjective
        (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb h)).toLinearMap
        (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb h)).injective
        V.toEuclidean).trans <|
      (LinearEquiv.ofEq _ _ (by
        rw [← finiteGrassmannian.toEuclidean_mapLinearIsometry,
          ← finiteGrassmannian.ambientInclusion_eq_mapLinearIsometry h V])).trans
        (LinearEquiv.ofEq _ _
          (Submodule.range_starProjection
            (finiteGrassmannian.ambientInclusion h V).toEuclidean).symm))

@[simp] theorem coe_ambientInclusionLinearEquiv_apply (h : N ≤ M) (V : finiteGrassmannian ℝ r N)
    (v : finiteGrassmannian.Tautological ℝ r N V) :
    (ambientInclusionLinearEquiv h V v : EuclideanSpace ℝ (Fin M)) =
      WithLp.toLp 2 (Function.ExtendByZero.linearMap ℝ ℝ (Fin.castLE h) v.val.ofLp) := by
  change (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb h) v.val :
      EuclideanSpace ℝ (Fin M)) = _
  exact (extendByZero_eq_piLpExtendByZero h v.val).symm

/-- Oriented ambient inclusion `G̃_{r,N} → G̃_{r,M}` for `N ≤ M`, extending each oriented `r`-plane
by zero in coordinates `≥ N` and transporting the orientation canonically. -/
def ambientInclusion (h : N ≤ M) (p : finiteOrientedGrassmannian r N) :
    finiteOrientedGrassmannian r M :=
  ⟨finiteGrassmannian.ambientInclusion h p.proj,
    Orientation.map (Fin r) (ambientInclusionLinearEquiv h p.proj) p.orientation⟩

/-- Underlying unoriented plane of `ambientInclusion h p`. -/
@[simp] theorem proj_ambientInclusion (h : N ≤ M) (p : finiteOrientedGrassmannian r N) :
    (ambientInclusion h p).proj = finiteGrassmannian.ambientInclusion h p.proj := rfl

/-- Oriented ambient inclusion lifts unoriented ambient inclusion along `forget`. -/
theorem forget_ambientInclusion (h : N ≤ M) (p : finiteOrientedGrassmannian r N) :
    forget (ambientInclusion h p) = finiteGrassmannian.ambientInclusion h (forget p) := rfl

private theorem oriented_eq_of_proj_eq {p q : finiteOrientedGrassmannian r N} (hp : p.proj = q.proj)
    (ho : Orientation.map (Fin r) (LinearEquiv.ofEq _ _ (by rw [hp])) p.orientation =
      q.orientation) : p = q := by
  rcases p with ⟨V, o₁⟩; rcases q with ⟨W, o₂⟩; dsimp only at hp ho; subst hp
  simp only [LinearEquiv.ofEq_rfl, Orientation.map_refl, Equiv.refl_apply] at ho
  exact congrArg (VectorBundleOrientationCover.mk V) ho

/-- Ambient inclusion along reflexivity `N ≤ N` is the identity on `G̃_{r,N}`. -/
@[simp] theorem ambientInclusion_refl (p : finiteOrientedGrassmannian r N) :
    ambientInclusion le_rfl p = p := by
  refine oriented_eq_of_proj_eq (finiteGrassmannian.ambientInclusion_refl p.proj) ?_
  change Orientation.map (Fin r) (LinearEquiv.ofEq _ _ _)
    (Orientation.map (Fin r) (ambientInclusionLinearEquiv le_rfl p.proj) p.orientation) =
    p.orientation
  rw [← Orientation.map_trans]
  have heq : (ambientInclusionLinearEquiv le_rfl p.proj).trans (LinearEquiv.ofEq _ _
      (by rw [finiteGrassmannian.ambientInclusion_refl p.proj])) =
      LinearEquiv.refl ℝ (finiteGrassmannian.Tautological ℝ r N p.proj) := by
    ext v j
    simp only [LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
      coe_ambientInclusionLinearEquiv_apply, Fin.castLE_rfl,
      Function.ExtendByZero.linearMap_id, LinearMap.id_apply, WithLp.toLp_ofLp,
      LinearEquiv.refl_apply]
  rw [heq, Orientation.map_refl, Equiv.refl_apply]

/-- Ambient inclusions compose functorially across `N ≤ M ≤ L`. -/
theorem ambientInclusion_ambientInclusion (h : N ≤ M) (h' : M ≤ L)
    (p : finiteOrientedGrassmannian r N) :
    ambientInclusion h' (ambientInclusion h p) = ambientInclusion (h.trans h') p := by
  refine oriented_eq_of_proj_eq
    (finiteGrassmannian.ambientInclusion_ambientInclusion h h' p.proj) ?_
  change Orientation.map (Fin r) (LinearEquiv.ofEq _ _ _)
    (Orientation.map (Fin r)
      (ambientInclusionLinearEquiv h' (finiteGrassmannian.ambientInclusion h p.proj))
      (Orientation.map (Fin r) (ambientInclusionLinearEquiv h p.proj) p.orientation)) =
    Orientation.map (Fin r) (ambientInclusionLinearEquiv (h.trans h') p.proj) p.orientation
  rw [← Orientation.map_trans, ← Orientation.map_trans]
  refine congrArg (fun e ↦ Orientation.map (Fin r) e p.orientation) ?_
  ext v j
  have h1 : (((ambientInclusionLinearEquiv h p.proj).trans
      ((ambientInclusionLinearEquiv h' (finiteGrassmannian.ambientInclusion h p.proj)).trans
        (LinearEquiv.ofEq _ _
          (by rw [finiteGrassmannian.ambientInclusion_ambientInclusion h h' p.proj])))) v :
      EuclideanSpace ℝ (Fin L)) =
      WithLp.toLp 2 (Function.ExtendByZero.linearMap ℝ ℝ (Fin.castLE h')
        (Function.ExtendByZero.linearMap ℝ ℝ (Fin.castLE h) v.val.ofLp)) := by
    simp only [LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
      coe_ambientInclusionLinearEquiv_apply, WithLp.ofLp_toLp]
  have h12 : WithLp.toLp 2 (Function.ExtendByZero.linearMap ℝ ℝ (Fin.castLE h')
        (Function.ExtendByZero.linearMap ℝ ℝ (Fin.castLE h) v.val.ofLp)) =
      (ambientInclusionLinearEquiv (h.trans h') p.proj v : EuclideanSpace ℝ (Fin L)) := by
    rw [coe_ambientInclusionLinearEquiv_apply]
    congr 1
    rw [← LinearMap.comp_apply,
      ← Function.ExtendByZero.linearMap_comp ℝ (Fin.castLE_injective h'),
      Fin.castLE_comp_castLE]
  exact congrArg (fun x : EuclideanSpace ℝ (Fin L) ↦ x j) (h1.trans h12)

/-- Oriented ambient inclusion intertwines the orientation-reversing deck involution. -/
@[simp] theorem ambientInclusion_deck (h : N ≤ M) (p : finiteOrientedGrassmannian r N) :
    ambientInclusion h (VectorBundleOrientationCover.deck p) =
      VectorBundleOrientationCover.deck (ambientInclusion h p) := by
  rw [VectorBundleOrientationCover.deck_apply, ambientInclusion,
    VectorBundleOrientationCover.deck_apply]
  exact VectorBundleOrientationCover.mk_eq_mk_iff.2 (Orientation.map_neg _ _)

/-- On frames, oriented ambient inclusion agrees with extending the frame by zero. -/
@[simp] theorem ambientInclusion_orientedFrameSpan (h : N ≤ M) (f : finiteFullRankFrame ℝ r N) :
    ambientInclusion h (orientedFrameSpan f) =
      orientedFrameSpan (finiteFullRankFrame.ambientInclusion h f) := by
  let f' : finiteFullRankFrame ℝ r M := finiteFullRankFrame.ambientInclusion h f
  have hproj := finiteFullRankFrame.frameSpan_ambientInclusion h f
  rw [orientedFrameSpan_eq_mk f rfl, orientedFrameSpan_eq_mk f' hproj]
  change (⟨finiteGrassmannian.ambientInclusion h (finiteGrassmannian.frameSpan f),
    Orientation.map (Fin r) (ambientInclusionLinearEquiv h (finiteGrassmannian.frameSpan f))
      (finiteGrassmannian.frameBasis f rfl).orientation⟩ : finiteOrientedGrassmannian r M) = _
  refine congrArg (VectorBundleOrientationCover.mk _) ?_
  rw [← Module.Basis.orientation_map]
  congr 1
  refine Module.Basis.eq_of_apply_eq fun i ↦ ?_
  ext1
  simp only [Module.Basis.map_apply, coe_ambientInclusionLinearEquiv_apply,
    finiteGrassmannian.coe_frameBasis_apply, WithLp.ofLp_toLp]
  rw [finiteFullRankFrame.coe_ambientInclusion]; rfl

/-- Oriented ambient inclusion is continuous. -/
@[fun_prop] theorem continuous_ambientInclusion (h : N ≤ M) :
    Continuous (ambientInclusion (r := r) h) :=
  isQuotientMap_orientedFrameSpan_toFullRankFrame.continuous_iff.2 <|
    ((continuous_orientedFrameSpan (r := r) (N := M)).comp
      ((finiteFullRankFrame.continuous_ambientInclusion h).comp
        finiteOrthonormalFrame.continuous_toFullRankFrame)).congr fun f ↦
      (ambientInclusion_orientedFrameSpan h f.toFullRankFrame).symm

/-- Oriented ambient inclusion is injective. -/
theorem ambientInclusion_injective (h : N ≤ M) :
    Function.Injective (ambientInclusion (r := r) h) := by
  intro p q hpq
  have hproj := finiteGrassmannian.ambientInclusion_injective h
    (congrArg VectorBundleOrientationCover.proj hpq)
  rcases VectorBundleOrientationCover.eq_or_eq_deck (by simp) hproj with rfl | rfl
  · rfl
  · rw [ambientInclusion_deck] at hpq
    exact absurd hpq (VectorBundleOrientationCover.deck_ne_self (ambientInclusion h q))

/-- Oriented ambient inclusion is a closed topological embedding. -/
theorem isClosedEmbedding_ambientInclusion (h : N ≤ M) :
    IsClosedEmbedding (ambientInclusion (r := r) h) :=
  (continuous_ambientInclusion h).isClosedEmbedding (ambientInclusion_injective h)

/-- One-step oriented ambient stabilization `G̃_{r,N} → G̃_{r,N+1}` appending a zero last
coordinate. -/
def ambientStabilization (p : finiteOrientedGrassmannian r N) :
    finiteOrientedGrassmannian r (N + 1) :=
  ambientInclusion (Nat.le_succ N) p

@[simp] theorem ambientInclusion_succ (p : finiteOrientedGrassmannian r N) :
    ambientInclusion (Nat.le_succ N) p = ambientStabilization p := rfl

@[simp] theorem proj_ambientStabilization (p : finiteOrientedGrassmannian r N) :
    (ambientStabilization p).proj = finiteGrassmannian.ambientStabilization p.proj :=
  (proj_ambientInclusion (Nat.le_succ N) p).trans (finiteGrassmannian.ambientInclusion_succ p.proj)

theorem forget_ambientStabilization (p : finiteOrientedGrassmannian r N) :
    forget (ambientStabilization p) = finiteGrassmannian.ambientStabilization (forget p) :=
  proj_ambientStabilization p

@[simp] theorem ambientStabilization_deck (p : finiteOrientedGrassmannian r N) :
    ambientStabilization (VectorBundleOrientationCover.deck p) =
      VectorBundleOrientationCover.deck (ambientStabilization p) :=
  ambientInclusion_deck _ p

@[fun_prop] theorem continuous_ambientStabilization :
    Continuous (ambientStabilization (r := r) (N := N)) := continuous_ambientInclusion _

theorem ambientStabilization_injective :
    Function.Injective (ambientStabilization (r := r) (N := N)) := ambientInclusion_injective _

theorem isClosedEmbedding_ambientStabilization :
    IsClosedEmbedding (ambientStabilization (r := r) (N := N)) :=
  isClosedEmbedding_ambientInclusion _

/-- An oriented `r`-plane in `ℝ^M` lies in the range of `ambientInclusion h` (`N ≤ M`) if and only
if every vector in the plane vanishes at all coordinates `i ≥ N`. -/
theorem mem_range_ambientInclusion_iff (h : N ≤ M) (q : finiteOrientedGrassmannian r M) :
    q ∈ Set.range (ambientInclusion (r := r) h) ↔
      ∀ v ∈ q.proj.val, ∀ i : Fin M, N ≤ (i : ℕ) → v i = 0 := by
  constructor
  · rintro ⟨p, rfl⟩ v hv i hi
    exact ((finiteGrassmannian.mem_ambientInclusion h p.proj v).1 hv).2 i hi
  · intro hq
    let rmap := LinearMap.funLeft ℝ ℝ (Fin.castLE h)
    have hinj : Function.Injective (rmap.domRestrict q.proj.val) := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      rintro ⟨v, hv⟩ hvk
      rw [Submodule.mem_bot]
      apply Subtype.ext
      ext i
      by_cases hi : (i : ℕ) < N
      · obtain ⟨j, rfl⟩ : i ∈ Set.range (Fin.castLE h) := by simpa [Fin.range_castLE] using hi
        exact congrFun (LinearMap.mem_ker.1 hvk) j
      · exact hq v hv i (Nat.le_of_not_gt hi)
    have hVdim : Module.finrank ℝ (q.proj.val.map rmap) = r := by
      have heq := (LinearEquiv.ofInjective (rmap.domRestrict q.proj.val) hinj).finrank_eq
      rw [LinearMap.range_domRestrict] at heq
      exact heq.symm.trans q.proj.property
    let V : finiteGrassmannian ℝ r N := ⟨q.proj.val.map rmap, hVdim⟩
    have hinc : finiteGrassmannian.ambientInclusion h V = q.proj := by
      apply Subtype.ext; ext v; rw [finiteGrassmannian.mem_ambientInclusion]
      refine ⟨fun ⟨⟨w, hw, hwr⟩, hz⟩ ↦ ?_, fun hv ↦ ⟨⟨v, hv, rfl⟩, fun i hi ↦ hq v hv i hi⟩⟩
      have heq : v = w := funext fun i ↦ by
        by_cases hi : (i : ℕ) < N
        · obtain ⟨j, rfl⟩ : i ∈ Set.range (Fin.castLE h) := by simpa [Fin.range_castLE] using hi
          exact (congrFun hwr j).symm
        · rw [hz i (Nat.le_of_not_gt hi), hq w hw i (Nat.le_of_not_gt hi)]
      exact heq ▸ hw
    obtain ⟨p, hp⟩ := VectorBundleOrientationCover.surjective_proj
      (F := Fin r → ℝ) (E := finiteGrassmannian.Tautological ℝ r N) (ι := Fin r) (by simp) V
    have hproj : (ambientInclusion h p).proj = q.proj := by simpa [proj_ambientInclusion, hp]
    rcases VectorBundleOrientationCover.eq_or_eq_deck (by simp) hproj with h1 | h1
    · exact ⟨p, h1⟩
    · exact ⟨VectorBundleOrientationCover.deck p, by
        rw [ambientInclusion_deck, h1, VectorBundleOrientationCover.deck_deck]⟩

/-- An oriented `r`-plane in `ℝ^(N+1)` lies in the range of `ambientStabilization` if and only if
it is orthogonal to the last standard coordinate vector `e_N`. -/
theorem mem_range_ambientStabilization_iff (q : finiteOrientedGrassmannian r (N + 1)) :
    q ∈ Set.range (ambientStabilization (r := r) (N := N)) ↔
      EuclideanSpace.single (Fin.last N) (1 : ℝ) ∈ q.proj.toEuclideanᗮ := by
  change q ∈ Set.range (ambientInclusion (r := r) (Nat.le_succ N)) ↔ _
  rw [mem_range_ambientInclusion_iff]
  constructor
  · intro h v hv
    rw [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
    exact h v.ofLp (finiteGrassmannian.mem_toEuclidean.1 hv) (Fin.last N) (by simp)
  · intro h v hv i hi
    have hi_eq : i = Fin.last N := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
    subst hi_eq
    have h0 := (Submodule.mem_orthogonal _ _).1 h (WithLp.toLp 2 v)
      (finiteGrassmannian.mem_toEuclidean.2 hv)
    rwa [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul] at h0

end AmbientInclusion

end finiteOrientedGrassmannian

/-! ### 2. Coordinate subspaces, restricted projections, Plücker basis support, and rank loci -/

namespace finiteGrassmannian

section CoordSubspace

variable (𝕜 : Type*) [RCLike 𝕜] (N : ℕ)

/-- Coordinate subspace `E_I ⊆ EuclideanSpace 𝕜 (Fin N)` spanned by `{e_i | i ∈ I}`. -/
def coordSubspace (I : Finset (Fin N)) : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin N)) :=
  Submodule.span 𝕜 ((fun i ↦ EuclideanSpace.single i (1 : 𝕜)) '' (I : Set (Fin N)))

variable {𝕜 N}

theorem coordSubspace_def (I : Finset (Fin N)) :
    coordSubspace 𝕜 N I =
      Submodule.span 𝕜 ((fun i ↦ EuclideanSpace.single i (1 : 𝕜)) '' (I : Set (Fin N))) := rfl

/-- A vector lies in `coordSubspace 𝕜 N I` if and only if its coordinates outside `I` vanish. -/
@[simp, grind =]
theorem mem_coordSubspace_iff (I : Finset (Fin N)) (x : EuclideanSpace 𝕜 (Fin N)) :
    x ∈ coordSubspace 𝕜 N I ↔ ∀ i : Fin N, i ∉ I → x i = 0 := by
  constructor
  · intro hx
    refine Submodule.span_induction (p := fun y _ ↦ ∀ i, i ∉ I → y i = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, hj, rfl⟩ i hi; simp [show i ≠ j from fun h ↦ hi (h ▸ hj)]
    · intro i _; simp
    · intro u v _ _ hu hv i hi; simp [hu i hi, hv i hi]
    · intro c u _ hu i hi; simp [hu i hi]
  · intro hx
    have hsum : x = ∑ i ∈ I, x i • EuclideanSpace.single i (1 : 𝕜) := by
      ext j
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      by_cases hj : j ∈ I
      · rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [hij.symm]
        · intro h; exact absurd hj h
      · rw [hx j hj, Finset.sum_eq_zero]
        intro i hi; simp [show j ≠ i from fun h ↦ hj (h ▸ hi)]
    rw [hsum]
    exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)

/-- The dimension of `coordSubspace 𝕜 N I` is `I.card`. -/
@[simp] theorem finrank_coordSubspace (I : Finset (Fin N)) :
    Module.finrank 𝕜 (coordSubspace 𝕜 N I) = I.card := by
  have hli : LinearIndependent 𝕜 (fun i : I ↦ EuclideanSpace.single i.val (1 : 𝕜)) :=
    (EuclideanSpace.orthonormal_single (𝕜 := 𝕜) (ι := Fin N)).linearIndependent.comp
      Subtype.val Subtype.val_injective
  have hspan : coordSubspace 𝕜 N I =
      Submodule.span 𝕜 (Set.range fun i : I ↦ EuclideanSpace.single i.val (1 : 𝕜)) := by
    rw [coordSubspace_def]; congr 1; ext x; simp
  rw [hspan, finrank_span_eq_card hli, Fintype.card_coe]

/-- The orthogonal complement of `coordSubspace 𝕜 N I` is `coordSubspace 𝕜 N Iᶜ`. -/
@[simp] theorem orthogonal_coordSubspace (I : Finset (Fin N)) :
    (coordSubspace 𝕜 N I)ᗮ = coordSubspace 𝕜 N Iᶜ := by
  ext x
  rw [Submodule.mem_orthogonal, mem_coordSubspace_iff]
  constructor
  · intro hx i hi
    have h0 := hx (EuclideanSpace.single i (1 : 𝕜))
      (Submodule.subset_span ⟨i, by simpa using hi, rfl⟩)
    rwa [EuclideanSpace.inner_single_left, map_one, one_mul] at h0
  · intro hx u hu
    rw [mem_coordSubspace_iff] at hu
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i ∈ I
    · rw [hx i (by simpa using hi), zero_mul]
    · rw [hu i hi, map_zero, mul_zero]

end CoordSubspace

section ProjCoordSpan

variable {𝕜 : Type*} [RCLike 𝕜] {r N : ℕ}

/-- Span of `{P_V e_i}_{i ∈ I}` inside `EuclideanSpace 𝕜 (Fin N)`, i.e., the image of `P_V^I`. -/
def projCoordSpan (V : finiteGrassmannian 𝕜 r N) (I : Finset (Fin N)) :
    Submodule 𝕜 (EuclideanSpace 𝕜 (Fin N)) :=
  Submodule.span 𝕜 ((fun i ↦ V.toEuclidean.starProjection (EuclideanSpace.single i (1 : 𝕜))) ''
    (I : Set (Fin N)))

theorem projCoordSpan_def (V : finiteGrassmannian 𝕜 r N) (I : Finset (Fin N)) :
    projCoordSpan V I = Submodule.span 𝕜
      ((fun i ↦ V.toEuclidean.starProjection (EuclideanSpace.single i (1 : 𝕜))) ''
        (I : Set (Fin N))) := rfl

/-- `projCoordSpan V I` equals the image of `coordSubspace 𝕜 N I` under `P_V`. -/
theorem projCoordSpan_eq_map_coordSubspace (V : finiteGrassmannian 𝕜 r N) (I : Finset (Fin N)) :
    projCoordSpan V I =
      Submodule.map V.toEuclidean.starProjection.toLinearMap (coordSubspace 𝕜 N I) := by
  rw [projCoordSpan_def, coordSubspace_def, Submodule.map_span, Set.image_image]; rfl

theorem projCoordSpan_le_toEuclidean (V : finiteGrassmannian 𝕜 r N) (I : Finset (Fin N)) :
    projCoordSpan V I ≤ V.toEuclidean := by
  rw [projCoordSpan_def, Submodule.span_le]
  rintro _ ⟨i, _, rfl⟩; exact V.toEuclidean.starProjection_apply_mem _

/-- **Fundamental dimension duality**:
`dim (projCoordSpan V I) + dim (V ∩ E_{Iᶜ}) = r`. -/
theorem finrank_projCoordSpan_add_finrank_inf_compl (V : finiteGrassmannian 𝕜 r N)
    (I : Finset (Fin N)) :
    Module.finrank 𝕜 (projCoordSpan V I) +
      Module.finrank 𝕜 ↥(V.toEuclidean ⊓ coordSubspace 𝕜 N Iᶜ) = r := by
  let T : V.toEuclidean →ₗ[𝕜] coordSubspace 𝕜 N I :=
    (coordSubspace 𝕜 N I).orthogonalProjectionOnto.toLinearMap ∘ₗ V.toEuclidean.subtype
  let S : coordSubspace 𝕜 N I →ₗ[𝕜] V.toEuclidean :=
    V.toEuclidean.orthogonalProjectionOnto.toLinearMap ∘ₗ (coordSubspace 𝕜 N I).subtype
  have hker : Submodule.map V.toEuclidean.subtype (LinearMap.ker T) =
      V.toEuclidean ⊓ coordSubspace 𝕜 N Iᶜ := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Submodule.mem_inf]
    constructor
    · rintro ⟨⟨w, hw⟩, hTw, rfl⟩
      have h0 : (coordSubspace 𝕜 N I).starProjection w = 0 := by
        simpa [T, Submodule.coe_orthogonalProjectionOnto_apply] using congrArg Subtype.val hTw
      rw [Submodule.starProjection_apply_eq_zero_iff, orthogonal_coordSubspace] at h0
      exact ⟨hw, h0⟩
    · rintro ⟨hv, hvI⟩
      rw [← orthogonal_coordSubspace, ← Submodule.starProjection_apply_eq_zero_iff] at hvI
      exact ⟨⟨v, hv⟩, Subtype.ext (by simpa [T, Submodule.coe_orthogonalProjectionOnto_apply]
        using hvI), rfl⟩
  have hT_adj : T = S.adjoint := by
    rw [LinearMap.eq_adjoint_iff]; intro x y
    change ⟪((coordSubspace 𝕜 N I).starProjection x.val : EuclideanSpace 𝕜 (Fin N)), y.val⟫_𝕜 =
      ⟪x.val, (V.toEuclidean.starProjection y.val : EuclideanSpace 𝕜 (Fin N))⟫_𝕜
    rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2
        y.property,
      ← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2
          x.property]
  have hrange_S : Submodule.map V.toEuclidean.subtype (LinearMap.range S) = projCoordSpan V I := by
    rw [projCoordSpan_eq_map_coordSubspace]; ext v
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.coe_subtype]
    constructor
    · rintro ⟨⟨w, _⟩, ⟨⟨u, hu⟩, huv⟩, rfl⟩
      exact ⟨u, hu, by
        simpa [S, Submodule.coe_orthogonalProjectionOnto_apply] using congrArg Subtype.val huv⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨V.toEuclidean.starProjection u, V.toEuclidean.starProjection_apply_mem u⟩,
        ⟨⟨u, hu⟩, Subtype.ext rfl⟩, rfl⟩
  have hrk := T.finrank_range_add_finrank_ker
  rw [← Submodule.finrank_map_subtype_eq V.toEuclidean (LinearMap.ker T), hker,
    hT_adj, LinearMap.finrank_range_adjoint,
    ← Submodule.finrank_map_subtype_eq V.toEuclidean (LinearMap.range S), hrange_S,
    finrank_toEuclidean] at hrk
  exact hrk

/-- Equivalence between `finrank (projCoordSpan V I) ≤ ℓ` and
`r - ℓ ≤ finrank (V.toEuclidean ⊓ coordSubspace 𝕜 N Iᶜ)` when `ℓ ≤ r`. -/
theorem finrank_projCoordSpan_le_iff (V : finiteGrassmannian 𝕜 r N) {ℓ : ℕ} (hℓ : ℓ ≤ r)
    (I : Finset (Fin N)) :
    Module.finrank 𝕜 (projCoordSpan V I) ≤ ℓ ↔
      r - ℓ ≤ Module.finrank 𝕜 ↥(V.toEuclidean ⊓ coordSubspace 𝕜 N Iᶜ) := by
  have := finrank_projCoordSpan_add_finrank_inf_compl V I; omega

private noncomputable def projCoordMatrix (V : finiteGrassmannian 𝕜 r N)
    (I : Finset (Fin N)) : Matrix (Fin N) I 𝕜 :=
  Matrix.of fun k i ↦ (V.toEuclidean.starProjection (EuclideanSpace.single i.val (1 : 𝕜))) k

private theorem rank_projCoordMatrix (V : finiteGrassmannian 𝕜 r N) (I : Finset (Fin N)) :
    (projCoordMatrix V I).rank = Module.finrank 𝕜 (projCoordSpan V I) := by
  rw [← Matrix.finrank_span_range_col]
  let b := WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)
  have heq : Submodule.span 𝕜 (Set.range (projCoordMatrix V I).col) =
      Submodule.map b.toLinearMap (projCoordSpan V I) := by
    rw [projCoordSpan_def, Submodule.map_span]; congr 1; ext v
    simp only [Set.mem_range, Set.mem_image, projCoordMatrix]
    exact ⟨fun ⟨i, hv⟩ ↦ ⟨_, ⟨i.val, i.property, rfl⟩, hv⟩,
      fun ⟨_, ⟨i, hi, rfl⟩, hv⟩ ↦ ⟨⟨i, hi⟩, hv⟩⟩
  rw [heq, b.finrank_map_eq]

end ProjCoordSpan

section RankLocusDefs

/-- The rank locus `Z_{ℓ,I} = {V ∈ Gr_r(𝕜^N) | dim (projCoordSpan V I) ≤ ℓ}`. -/
def rankLocus (𝕜 : Type*) [RCLike 𝕜] (r N ℓ : ℕ) (I : Finset (Fin N)) :
    Set (finiteGrassmannian 𝕜 r N) :=
  {V | Module.finrank 𝕜 (projCoordSpan V I) ≤ ℓ}

/-- Unstable `(ℓ, I)` rank condition: `ℓ < r` and `ℓ * N < I.card * r` (`|I| > ℓ N / r`). -/
def IsUnstablePair (r N ℓ : ℕ) (I : Finset (Fin N)) : Prop :=
  ℓ < r ∧ ℓ * N < I.card * r

/-- The unstable locus `Z = ⋃_{(ℓ, I) unstable} Z_{ℓ, I}` in `finiteGrassmannian 𝕜 r N`. -/
def unstableLocus (𝕜 : Type*) [RCLike 𝕜] (r N : ℕ) : Set (finiteGrassmannian 𝕜 r N) :=
  ⋃ (ℓ : ℕ) (I : Finset (Fin N)) (_ : IsUnstablePair r N ℓ I), rankLocus 𝕜 r N ℓ I

/-- Preimage of `rankLocus ℝ r N ℓ I` in `finiteOrientedGrassmannian r N`. -/
def orientedRankLocus (r : ℕ+) (N ℓ : ℕ) (I : Finset (Fin N)) :
    Set (finiteOrientedGrassmannian r N) :=
  finiteOrientedGrassmannian.forget ⁻¹' rankLocus ℝ r N ℓ I

/-- Preimage of `unstableLocus ℝ r N` in `finiteOrientedGrassmannian r N`. -/
def orientedUnstableLocus (r : ℕ+) (N : ℕ) : Set (finiteOrientedGrassmannian r N) :=
  finiteOrientedGrassmannian.forget ⁻¹' unstableLocus ℝ r N

end RankLocusDefs

section RankLocusProps

variable {𝕜 : Type*} [RCLike 𝕜] {r N : ℕ}

theorem mem_rankLocus_iff (ℓ : ℕ) (I : Finset (Fin N)) (V : finiteGrassmannian 𝕜 r N) :
    V ∈ rankLocus 𝕜 r N ℓ I ↔ Module.finrank 𝕜 (projCoordSpan V I) ≤ ℓ := Iff.rfl

theorem isUnstablePair_def (r N ℓ : ℕ) (I : Finset (Fin N)) :
    IsUnstablePair r N ℓ I ↔ ℓ < r ∧ ℓ * N < I.card * r := Iff.rfl

theorem mem_unstableLocus_iff (V : finiteGrassmannian 𝕜 r N) :
    V ∈ unstableLocus 𝕜 r N ↔
      ∃ ℓ : ℕ, ∃ I : Finset (Fin N), IsUnstablePair r N ℓ I ∧ V ∈ rankLocus 𝕜 r N ℓ I := by
  simp [unstableLocus]

@[simp] theorem mem_orientedRankLocus_iff (r : ℕ+) {N ℓ : ℕ} (I : Finset (Fin N))
    (p : finiteOrientedGrassmannian r N) :
    p ∈ orientedRankLocus r N ℓ I ↔ p.proj ∈ rankLocus ℝ r N ℓ I := Iff.rfl

@[simp] theorem mem_orientedUnstableLocus_iff (r : ℕ+) {N : ℕ}
    (p : finiteOrientedGrassmannian r N) :
    p ∈ orientedUnstableLocus r N ↔ p.proj ∈ unstableLocus ℝ r N := Iff.rfl

/-- Every rank locus `rankLocus 𝕜 r N ℓ I` is closed in `finiteGrassmannian 𝕜 r N`. -/
theorem isClosed_rankLocus (ℓ : ℕ) (I : Finset (Fin N)) :
    IsClosed (rankLocus 𝕜 r N ℓ I) := by
  have hpre : rankLocus 𝕜 r N ℓ I =
      (fun V : finiteGrassmannian 𝕜 r N ↦ projCoordMatrix V I) ⁻¹'
        {A : Matrix (Fin N) I 𝕜 | A.rank ≤ ℓ} := by
    ext V; simp only [mem_rankLocus_iff, Set.mem_preimage, Set.mem_ofPred_eq, rank_projCoordMatrix]
  rw [hpre]
  refine (Matrix.isClosed_setOfPred_rank_le ℓ).preimage (continuous_matrix fun k i ↦ ?_)
  exact ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ 𝕜) k).comp
    (continuous_eval_const (EuclideanSpace.single i.val (1 : 𝕜)))).comp
    continuous_starProjection_toEuclidean

/-- Coordinatewise conjugation preserves every rank locus `rankLocus 𝕜 r N ℓ I`. -/
@[simp] theorem conjMap_mem_rankLocus_iff (ℓ : ℕ) (I : Finset (Fin N))
    (V : finiteGrassmannian 𝕜 r N) :
    V.conjMap ∈ rankLocus 𝕜 r N ℓ I ↔ V ∈ rankLocus 𝕜 r N ℓ I := by
  rw [mem_rankLocus_iff, mem_rankLocus_iff]
  have hinf : Module.finrank 𝕜 ↥(V.conjMap.toEuclidean ⊓ coordSubspace 𝕜 N Iᶜ) =
      Module.finrank 𝕜 ↥(V.toEuclidean ⊓ coordSubspace 𝕜 N Iᶜ) := by
    let g : ↥(V.conjMap.toEuclidean ⊓ coordSubspace 𝕜 N Iᶜ) ≃ₗ⋆[𝕜]
        ↥(V.toEuclidean ⊓ coordSubspace 𝕜 N Iᶜ) :=
      { toFun x := ⟨WithLp.toLp 2 (star x.val.ofLp),
          ⟨by simpa [mem_toEuclidean, mem_conjMap_iff] using x.property.1,
            (mem_coordSubspace_iff _ _).2 fun i hi ↦ by
              simp [(mem_coordSubspace_iff _ _).1 x.property.2 i hi]⟩⟩
        invFun y := ⟨WithLp.toLp 2 (star y.val.ofLp),
          ⟨by simpa [mem_toEuclidean, mem_conjMap_iff, star_star] using y.property.1,
            (mem_coordSubspace_iff _ _).2 fun i hi ↦ by
              simp [(mem_coordSubspace_iff _ _).1 y.property.2 i hi]⟩⟩
        left_inv x := Subtype.ext (by ext i; simp)
        right_inv y := Subtype.ext (by ext i; simp)
        map_add' x y := Subtype.ext (by ext i; simp)
        map_smul' c x := Subtype.ext (by ext i; simp [star_mul']) }
    exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv (starRingEnd 𝕜) g.toAddEquiv
      star_involutive.bijective g.map_smulₛₗ)
  have h1 := finrank_projCoordSpan_add_finrank_inf_compl V.conjMap I
  have h2 := finrank_projCoordSpan_add_finrank_inf_compl V I
  omega

/-- Complexification preserves every rank locus `rankLocus _ r N ℓ I`. -/
@[simp] theorem toComplex_mem_rankLocus_iff (ℓ : ℕ) (I : Finset (Fin N))
    (V : finiteGrassmannian ℝ r N) :
    V.toComplex ∈ rankLocus ℂ r N ℓ I ↔ V ∈ rankLocus ℝ r N ℓ I := by
  rw [mem_rankLocus_iff, mem_rankLocus_iff]
  have hproj_eq : ∀ i : Fin N,
      ((V.toComplex).toEuclidean.starProjection (EuclideanSpace.single i (1 : ℂ))) =
        WithLp.toLp 2 (fun j ↦ ((V.toEuclidean.starProjection
          (EuclideanSpace.single i (1 : ℝ)) j : ℝ) : ℂ)) := fun i ↦ by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_
    · rw [mem_toEuclidean, mem_toComplex_iff]
      refine ⟨by simpa using mem_toEuclidean.1 (V.toEuclidean.starProjection_apply_mem
        (EuclideanSpace.single i (1 : ℝ))), ?_⟩
      simp [show (fun _ : Fin N ↦ (0 : ℝ)) = 0 from rfl]
    · rw [mem_toEuclidean, mem_toComplex_iff] at hw
      have hre := V.toEuclidean.starProjection_inner_eq_zero
        (EuclideanSpace.single i (1 : ℝ)) (WithLp.toLp 2 fun j ↦ (w j).re)
        (mem_toEuclidean.2 (by simpa using hw.1))
      have him := V.toEuclidean.starProjection_inner_eq_zero
        (EuclideanSpace.single i (1 : ℝ)) (WithLp.toLp 2 fun j ↦ (w j).im)
        (mem_toEuclidean.2 (by simpa using hw.2))
      simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
        PiLp.sub_apply] at hre him ⊢
      have hsum : ∑ j : Fin N, (w j) *
          (star ((EuclideanSpace.single i (1 : ℂ)) j -
            (((V.toEuclidean.starProjection (EuclideanSpace.single i (1 : ℝ))) j : ℝ) : ℂ))) =
          ((∑ j : Fin N, (w j).re * ((EuclideanSpace.single i (1 : ℝ)) j -
            (V.toEuclidean.starProjection (EuclideanSpace.single i (1 : ℝ))) j) : ℝ) : ℂ) +
          Complex.I * ((∑ j : Fin N, (w j).im * ((EuclideanSpace.single i (1 : ℝ)) j -
            (V.toEuclidean.starProjection (EuclideanSpace.single i (1 : ℝ))) j) : ℝ) : ℂ) := by
        push_cast
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j = i
        · subst hj; apply Complex.ext <;> simp
        · apply Complex.ext <;> simp [hj]
      rw [hsum, hre, him]; simp
  have hmat : projCoordMatrix V.toComplex I = (projCoordMatrix V I).map Complex.ofRealHom := by
    ext k i; simp [projCoordMatrix, hproj_eq i.val]
  rw [← rank_projCoordMatrix V.toComplex I, ← rank_projCoordMatrix V I, hmat, Matrix.rank_map]

/-- The unstable locus `unstableLocus 𝕜 r N` is closed in `finiteGrassmannian 𝕜 r N`. -/
theorem isClosed_unstableLocus : IsClosed (unstableLocus 𝕜 r N) := by
  have hfin : unstableLocus 𝕜 r N =
      ⋃ p ∈ {p : Fin r × Finset (Fin N) | IsUnstablePair r N p.1.val p.2},
        rankLocus 𝕜 r N p.1.val p.2 := by
    ext V
    simp only [mem_unstableLocus_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨ℓ, I, hU, hV⟩ ↦ ⟨(⟨ℓ, hU.1⟩, I), hU, hV⟩,
      fun ⟨⟨⟨ℓ, _⟩, I⟩, hU, hV⟩ ↦ ⟨ℓ, I, hU, hV⟩⟩
  rw [hfin]
  exact Set.Finite.isClosed_biUnion (Set.toFinite _) fun p _ ↦ isClosed_rankLocus p.1.val p.2

@[simp] theorem conjMap_mem_unstableLocus_iff (V : finiteGrassmannian 𝕜 r N) :
    V.conjMap ∈ unstableLocus 𝕜 r N ↔ V ∈ unstableLocus 𝕜 r N := by
  simp [mem_unstableLocus_iff]

@[simp] theorem toComplex_mem_unstableLocus_iff (V : finiteGrassmannian ℝ r N) :
    V.toComplex ∈ unstableLocus ℂ r N ↔ V ∈ unstableLocus ℝ r N := by
  simp [mem_unstableLocus_iff]

theorem isClosed_orientedRankLocus (r : ℕ+) (N ℓ : ℕ) (I : Finset (Fin N)) :
    IsClosed (orientedRankLocus r N ℓ I) :=
  (isClosed_rankLocus ℓ I).preimage finiteOrientedGrassmannian.forget.continuous

theorem isClosed_orientedUnstableLocus (r : ℕ+) (N : ℕ) :
    IsClosed (orientedUnstableLocus r N) :=
  (isClosed_unstableLocus (𝕜 := ℝ) (r := r) (N := N)).preimage
    finiteOrientedGrassmannian.forget.continuous

/-! #### Plücker basis support -/

/-- Plücker basis support `S(V)`: the `r`-element subsets `B ⊆ Fin N` for which `{P_V e_i}_{i ∈ B}`
spans `V` (equivalently, the `B`-Plücker minor of any spanning frame of `V` is nonzero). -/
def pluckerSupport (V : finiteGrassmannian 𝕜 r N) : Set (Finset (Fin N)) :=
  {B | B.card = r ∧ Module.finrank 𝕜 (projCoordSpan V B) = r}

theorem mem_pluckerSupport_iff (V : finiteGrassmannian 𝕜 r N) (B : Finset (Fin N)) :
    B ∈ pluckerSupport V ↔ B.card = r ∧ Module.finrank 𝕜 (projCoordSpan V B) = r := Iff.rfl

/-- `B ∈ pluckerSupport V` if and only if the `B`-Plücker coordinate of any spanning frame of `V`
is nonzero. -/
theorem mem_pluckerSupport_iff_plucker_ne_zero (f : finiteFullRankFrame 𝕜 r N)
    {B : Finset (Fin N)} (hB : B.card = r) :
    B ∈ pluckerSupport (frameSpan f) ↔ plucker f.val ⟨B, hB⟩ ≠ 0 := by
  rw [mem_pluckerSupport_iff, and_iff_right hB]
  let V := frameSpan f
  let b : Fin r → EuclideanSpace 𝕜 (Fin N) := fun i ↦ WithLp.toLp 2 (f.val i)
  have hb_span : Submodule.span 𝕜 (Set.range b) = V.toEuclidean := (toEuclidean_frameSpan f).symm
  let g := Set.powersetCard.ofFinEmbEquiv.symm ⟨B, hB⟩
  let M : Matrix (Fin r) (Fin r) 𝕜 := fun i j ↦ f.val i (g j)
  have hM_det : M.det = plucker f.val ⟨B, hB⟩ := (plucker_apply f.val ⟨B, hB⟩).symm
  have hspan_g : projCoordSpan V B =
      Submodule.span 𝕜 (Set.range fun j : Fin r ↦
        V.toEuclidean.starProjection (EuclideanSpace.single (g j) (1 : 𝕜))) := by
    rw [projCoordSpan_def]; congr 1; ext x
    simp only [Set.mem_image, Finset.mem_coe, Set.mem_range]
    exact ⟨fun ⟨k, hk, hx⟩ ↦
        let ⟨j, hj⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem ⟨B, hB⟩ k).2 hk
        ⟨j, hj ▸ hx⟩,
      fun ⟨j, hx⟩ ↦ ⟨g j,
        (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem ⟨B, hB⟩ (g j)).1 ⟨j, rfl⟩, hx⟩⟩
  have hinner : ∀ (c : Fin r → 𝕜) (i : Fin r),
      ⟪b i, ∑ k : Fin r, c k •
        V.toEuclidean.starProjection (EuclideanSpace.single (g k) (1 : 𝕜))⟫_𝕜 =
        star (∑ k : Fin r, M i k * star (c k)) := fun c i ↦ by
    rw [inner_sum, star_sum]
    have hbi : b i ∈ V.toEuclidean := hb_span ▸ Submodule.subset_span (Set.mem_range_self i)
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 hbi, EuclideanSpace.inner_single_right,
      one_mul, starRingEnd_apply]
    change c k * star (f.val i (g k)) = star (f.val i (g k) * star (c k))
    rw [star_mul, star_star, mul_comm]
  constructor
  · intro hdim hdet0
    rw [← hM_det, ← Matrix.exists_mulVec_eq_zero_iff] at hdet0
    obtain ⟨c, hc0, hMc⟩ := hdet0
    let w := ∑ j : Fin r, (star (c j)) • V.toEuclidean.starProjection
      (EuclideanSpace.single (g j) (1 : 𝕜))
    have hw_span : w ∈ Submodule.span 𝕜 (Set.range b) :=
      hb_span.symm ▸ Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (V.toEuclidean.starProjection_apply_mem _)
    have hw_orth : ∀ i : Fin r, ⟪b i, w⟫_𝕜 = 0 := fun i ↦ by
      rw [hinner (fun j ↦ star (c j)) i]
      have hci : (∑ j : Fin r, M i j * star (star (c j))) = 0 := by
        simpa [Matrix.mulVec, dotProduct, star_star] using congrFun hMc i
      rw [hci, star_zero]
    have hw0 : w = 0 := by
      refine inner_self_eq_zero.1
        (Submodule.span_induction (p := fun u _ ↦ ⟪u, w⟫_𝕜 = 0) ?_ (by simp)
          (fun _ _ _ _ h₁ h₂ ↦ by rw [inner_add_left, h₁, h₂, add_zero])
          (fun _ _ _ hu ↦ by rw [inner_smul_left, hu, mul_zero]) hw_span)
      rintro _ ⟨i, rfl⟩; exact hw_orth i
    have hli_proj : LinearIndependent 𝕜 (fun j : Fin r ↦
        V.toEuclidean.starProjection (EuclideanSpace.single (g j) (1 : 𝕜))) := by
      rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← hspan_g, hdim,
        Fintype.card_fin]
    have hc_zero := Fintype.linearIndependent_iff.1 hli_proj (fun j ↦ star (c j)) hw0
    exact hc0 (funext fun j ↦ by simpa using congrArg star (hc_zero j))
  · intro hne
    rw [← hM_det] at hne
    have hli : LinearIndependent 𝕜 (fun j : Fin r ↦
        V.toEuclidean.starProjection (EuclideanSpace.single (g j) (1 : 𝕜))) := by
      rw [Fintype.linearIndependent_iff]; intro c hc j
      have hMc : M *ᵥ (fun k ↦ star (c k)) = 0 := by
        ext i
        have hi : ⟪b i, ∑ k : Fin r, c k •
            V.toEuclidean.starProjection (EuclideanSpace.single (g k) (1 : 𝕜))⟫_𝕜 = 0 := by
          rw [hc, inner_zero_right]
        rw [hinner c i] at hi
        simpa [Matrix.mulVec, dotProduct] using congrArg star hi
      simpa using congrArg star (congrFun (Matrix.eq_zero_of_mulVec_eq_zero hne hMc) j)
    rw [hspan_g, finrank_span_eq_card hli, Fintype.card_fin]

/-- Every `V ∈ finiteGrassmannian 𝕜 r N` has nonempty Plücker basis support. -/
theorem nonempty_pluckerSupport (V : finiteGrassmannian 𝕜 r N) :
    (pluckerSupport V).Nonempty := by
  obtain ⟨f, rfl⟩ := frameSpan_surjective V
  have hli := (TauCeti.plucker_ne_zero_iff f.val).2 f.property
  rw [ne_eq, funext_iff, not_forall] at hli
  obtain ⟨⟨B, hB⟩, hne⟩ := hli
  exact ⟨B, (mem_pluckerSupport_iff_plucker_ne_zero f hB).2 hne⟩

/-- If `B ∈ pluckerSupport V`, then `(B ∩ I).card ≤ Module.finrank 𝕜 (projCoordSpan V I)`. -/
theorem card_inter_le_finrank_projCoordSpan {V : finiteGrassmannian 𝕜 r N}
    {B : Finset (Fin N)} (hB : B ∈ pluckerSupport V) (I : Finset (Fin N)) :
    (B ∩ I).card ≤ Module.finrank 𝕜 (projCoordSpan V I) := by
  have hli_B : LinearIndependent 𝕜 (fun i : B ↦
      V.toEuclidean.starProjection (EuclideanSpace.single i.val (1 : 𝕜))) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_coe, hB.1]
    have hsp : Submodule.span 𝕜 (Set.range fun i : B ↦
        V.toEuclidean.starProjection (EuclideanSpace.single i.val (1 : 𝕜))) =
            projCoordSpan V B := by
      rw [projCoordSpan_def]; congr 1; ext x; simp
    rw [hsp, hB.2]
  let incl : (↥(B ∩ I)) → B := fun i ↦ ⟨i.val, (Finset.mem_inter.1 i.property).1⟩
  have hli_BI : LinearIndependent 𝕜 (fun i : ↥(B ∩ I) ↦
      V.toEuclidean.starProjection (EuclideanSpace.single i.val (1 : 𝕜))) :=
    hli_B.comp incl fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : B → Fin N) h)
  have hle : Submodule.span 𝕜 (Set.range fun i : ↥(B ∩ I) ↦
      V.toEuclidean.starProjection (EuclideanSpace.single i.val (1 : 𝕜))) ≤ projCoordSpan V I := by
    rw [projCoordSpan_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i.val, (Finset.mem_inter.1 i.property).2, rfl⟩
  rw [← Fintype.card_coe (B ∩ I), ← finrank_span_eq_card hli_BI]
  exact Submodule.finrank_mono hle

end RankLocusProps

/-! ### 3. Schubert codimension formula and top-dimensional strata -/

section SchubertCodimension

/-- Schubert codimension `(r - ℓ) * (I.card - ℓ)` of the rank locus `Z_{ℓ, I}` in `Gr_r(𝕜^N)`. -/
def rankLocusCodim {N : ℕ} (r ℓ : ℕ) (I : Finset (Fin N)) : ℕ :=
  (r - ℓ) * (I.card - ℓ)

theorem rankLocusCodim_def {N : ℕ} (r ℓ : ℕ) (I : Finset (Fin N)) :
    rankLocusCodim r ℓ I = (r - ℓ) * (I.card - ℓ) := rfl

/-- Top-dimensional stratum `Z_i := rankLocus 𝕜 r N 0 {i}` of `r`-planes orthogonal to `e_i`. -/
def zeroCoordLocus (𝕜 : Type*) [RCLike 𝕜] (r N : ℕ) (i : Fin N) :
    Set (finiteGrassmannian 𝕜 r N) := rankLocus 𝕜 r N 0 {i}

/-- Stratum `N_i := rankLocus 𝕜 r N (r - 1) {i}ᶜ` of `r`-planes containing `e_i` (for `1 ≤ r`). -/
def essentialCoordLocus (𝕜 : Type*) [RCLike 𝕜] (r N : ℕ) (i : Fin N) :
    Set (finiteGrassmannian 𝕜 r N) := rankLocus 𝕜 r N (r - 1) {i}ᶜ

/-- Stratum `D_{i,j} := rankLocus 𝕜 r N (r - 1) {i, j}ᶜ` of `r`-planes meeting the `(i, j)`
coordinate plane nontrivially (for `1 ≤ r` and `i ≠ j`). -/
def coordPlaneInterLocus (𝕜 : Type*) [RCLike 𝕜] (r N : ℕ) (i j : Fin N) :
    Set (finiteGrassmannian 𝕜 r N) := rankLocus 𝕜 r N (r - 1) {i, j}ᶜ

section StrataCharacterizations

variable {𝕜 : Type*} [RCLike 𝕜] {r N : ℕ}

/-- `V ∈ zeroCoordLocus 𝕜 r N i` if and only if `e_i ∈ V.toEuclideanᗮ`. -/
@[simp] theorem mem_zeroCoordLocus_iff (i : Fin N) (V : finiteGrassmannian 𝕜 r N) :
    V ∈ zeroCoordLocus 𝕜 r N i ↔ EuclideanSpace.single i (1 : 𝕜) ∈ V.toEuclideanᗮ := by
  rw [zeroCoordLocus, mem_rankLocus_iff, Nat.le_zero, Submodule.finrank_eq_zero,
    projCoordSpan_def, Finset.coe_singleton, Set.image_singleton, Submodule.span_singleton_eq_bot,
    Submodule.starProjection_apply_eq_zero_iff]

/-- When `1 ≤ r`, `V ∈ essentialCoordLocus 𝕜 r N i` if and only if `e_i ∈ V.toEuclidean`. -/
theorem mem_essentialCoordLocus_iff (hr : 1 ≤ r) (i : Fin N) (V : finiteGrassmannian 𝕜 r N) :
    V ∈ essentialCoordLocus 𝕜 r N i ↔ EuclideanSpace.single i (1 : 𝕜) ∈ V.toEuclidean := by
  rw [essentialCoordLocus, mem_rankLocus_iff, finrank_projCoordSpan_le_iff V (Nat.sub_le r 1),
    compl_compl, show r - (r - 1) = 1 by omega]
  have hsp : coordSubspace 𝕜 N {i} = 𝕜 ∙ EuclideanSpace.single i (1 : 𝕜) := by
    rw [coordSubspace_def, Finset.coe_singleton, Set.image_singleton]
  rw [hsp]
  constructor
  · intro hdim
    obtain ⟨v, hv_ne⟩ : ∃ v : ↥(V.toEuclidean ⊓ (𝕜 ∙ EuclideanSpace.single i (1 : 𝕜))), v ≠ 0 := by
      by_contra! hall
      have : Subsingleton ↥(V.toEuclidean ⊓ (𝕜 ∙ EuclideanSpace.single i (1 : 𝕜))) :=
        ⟨fun x y ↦ (hall x).trans (hall y).symm⟩
      have h0 := Module.finrank_zero_of_subsingleton
        (R := 𝕜) (M := ↥(V.toEuclidean ⊓ (𝕜 ∙ EuclideanSpace.single i (1 : 𝕜))))
      omega
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 v.property.2
    have hc0 : c ≠ 0 := fun h ↦ hv_ne (Subtype.ext (by simpa [h] using hc.symm))
    have hsmul := Submodule.smul_mem V.toEuclidean c⁻¹ v.property.1
    rwa [← hc, inv_smul_smul₀ hc0] at hsmul
  · intro hei
    have hne : EuclideanSpace.single i (1 : 𝕜) ≠ 0 := fun h0 ↦ by
      simpa using congrArg (fun x : EuclideanSpace 𝕜 (Fin N) ↦ x i) h0
    rw [← finrank_span_singleton (K := 𝕜) hne]
    exact Submodule.finrank_mono (le_inf ((Submodule.span_singleton_le_iff_mem _ _).2 hei) le_rfl)

/-- When `1 ≤ r` and `i ≠ j`, `V ∈ coordPlaneInterLocus 𝕜 r N i j` if and only if `V.toEuclidean`
contains a nonzero linear combination `a • e_i + b • e_j`. -/
theorem mem_coordPlaneInterLocus_iff (hr : 1 ≤ r) {i j : Fin N} (hij : i ≠ j)
    (V : finiteGrassmannian 𝕜 r N) :
    V ∈ coordPlaneInterLocus 𝕜 r N i j ↔
      ∃ a b : 𝕜, (a ≠ 0 ∨ b ≠ 0) ∧
        a • EuclideanSpace.single i (1 : 𝕜) + b • EuclideanSpace.single j (1 : 𝕜) ∈
          V.toEuclidean := by
  rw [coordPlaneInterLocus, mem_rankLocus_iff, finrank_projCoordSpan_le_iff V (Nat.sub_le r 1),
    compl_compl, show r - (r - 1) = 1 by omega]
  constructor
  · intro hdim
    obtain ⟨v, hv_ne⟩ : ∃ v : ↥(V.toEuclidean ⊓ coordSubspace 𝕜 N {i, j}), v ≠ 0 := by
      by_contra! hall
      have : Subsingleton ↥(V.toEuclidean ⊓ coordSubspace 𝕜 N {i, j}) :=
        ⟨fun x y ↦ (hall x).trans (hall y).symm⟩
      have h0 := Module.finrank_zero_of_subsingleton
        (R := 𝕜) (M := ↥(V.toEuclidean ⊓ coordSubspace 𝕜 N {i, j}))
      omega
    have hv_sum : v.val = v.val i • EuclideanSpace.single i (1 : 𝕜) +
        v.val j • EuclideanSpace.single j (1 : 𝕜) := by
      ext k
      by_cases hki : k = i
      · subst hki; simp [hij]
      · by_cases hkj : k = j
        · subst hkj; simp [hij.symm]
        · simp [(mem_coordSubspace_iff {i, j} v.val).1 v.property.2 k
            (by simp [hki, hkj]), hki, hkj]
    refine ⟨v.val i, v.val j, ?_, hv_sum ▸ v.property.1⟩
    by_contra! hab; apply hv_ne; ext1
    rw [hv_sum, hab.1, hab.2, zero_smul, zero_smul, add_zero]; rfl
  · rintro ⟨a, b, hab, hmem⟩
    let w := a • EuclideanSpace.single i (1 : 𝕜) + b • EuclideanSpace.single j (1 : 𝕜)
    have hw_ne : w ≠ 0 := fun hw0 ↦ by
      rcases hab with ha | hb
      · exact ha (by simpa [w, hij] using congrArg (fun x : EuclideanSpace 𝕜 (Fin N) ↦ x i) hw0)
      · have hj0 := congrArg (fun x : EuclideanSpace 𝕜 (Fin N) ↦ x j) hw0
        exact hb (by simpa [w, hij.symm] using hj0)
    have hw_coord : w ∈ coordSubspace 𝕜 N {i, j} := (mem_coordSubspace_iff _ _).2 fun k hk ↦ by
      simp [w, show k ≠ i from fun h ↦ hk (by simp [h]), show k ≠ j from fun h ↦ hk (by simp [h])]
    rw [← finrank_span_singleton (K := 𝕜) hw_ne]
    exact Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨hmem, hw_coord⟩)

/-- For `1 ≤ r`, `Z_i ∩ N_i = ∅`. -/
theorem zeroCoordLocus_inter_essentialCoordLocus_eq_empty (hr : 1 ≤ r) (i : Fin N) :
    zeroCoordLocus 𝕜 r N i ∩ essentialCoordLocus 𝕜 r N i = ∅ := by
  ext V
  simp only [Set.mem_inter_iff, mem_zeroCoordLocus_iff, mem_essentialCoordLocus_iff hr,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro horth hmem
  have h0 := (Submodule.mem_orthogonal _ _).1 horth _ hmem
  rw [EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_eq_same] at h0
  exact one_ne_zero h0

/-- For `V ∈ zeroCoordLocus 𝕜 r N i`, `projCoordSpan V I = projCoordSpan V (I.erase i)`. -/
theorem projCoordSpan_eq_erase_of_mem_zeroCoordLocus {i : Fin N} {V : finiteGrassmannian 𝕜 r N}
    (hV : V ∈ zeroCoordLocus 𝕜 r N i) (I : Finset (Fin N)) :
    projCoordSpan V I = projCoordSpan V (I.erase i) := by
  have hp0 : V.toEuclidean.starProjection (EuclideanSpace.single i (1 : 𝕜)) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff V.toEuclidean).2 ((mem_zeroCoordLocus_iff i V).1 hV)
  apply le_antisymm <;> rw [projCoordSpan_def, Submodule.span_le] <;> rintro _ ⟨j, hj, rfl⟩
  · by_cases hji : j = i
    · subst hji; dsimp only; rw [hp0]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨j, Finset.mem_erase.2 ⟨hji, hj⟩, rfl⟩
  · exact Submodule.subset_span ⟨j, Finset.mem_of_mem_erase hj, rfl⟩

end StrataCharacterizations

section CodimensionArithmetic

/-- **Unstable codimension bound**: if `2 * d ≤ n` and `IsUnstablePair d n ℓ I`, then
`d ≤ rankLocusCodim d ℓ I`. -/
theorem rankLocusCodim_ge_of_isUnstablePair {d n ℓ : ℕ} {I : Finset (Fin n)}
    (hn : 2 * d ≤ n) (hU : IsUnstablePair d n ℓ I) :
    d ≤ rankLocusCodim d ℓ I := by
  rcases hU with ⟨hℓ, hmul⟩
  have hm_gt : 2 * ℓ < I.card := by nlinarith
  have h1 : (d - ℓ) * (ℓ + 1) ≤ (d - ℓ) * (I.card - ℓ) :=
    Nat.mul_le_mul_left (d - ℓ) (by omega)
  have h2 : d ≤ (d - ℓ) * (ℓ + 1) := by zify [hℓ.le]; nlinarith
  exact h2.trans h1

/-- Complete classification of top-dimensional (codimension-`d`) unstable pairs `(ℓ, I)` for
`2 < d` and `2 * d ≤ n`. -/
theorem rankLocusCodim_eq_iff {d n ℓ : ℕ} {I : Finset (Fin n)}
    (hd : 2 < d) (hn : 2 * d ≤ n) (hU : IsUnstablePair d n ℓ I) :
    rankLocusCodim d ℓ I = d ↔
      (ℓ = 0 ∧ I.card = 1) ∨
        (ℓ = d - 1 ∧ I.card = 2 * d - 1 ∧ (n = 2 * d ∨ n = 2 * d + 1)) := by
  have hcard_le : I.card ≤ n := by simpa using I.card_le_univ
  rcases hU with ⟨hℓ, hmul⟩
  have hm_gt : 2 * ℓ < I.card := by nlinarith
  rw [rankLocusCodim_def]
  constructor
  · intro heq
    have hprod_ge : (d - ℓ) * (ℓ + 1) ≤ (d - ℓ) * (I.card - ℓ) :=
      Nat.mul_le_mul_left (d - ℓ) (by omega)
    have hzero : ℓ = 0 ∨ ℓ = d - 1 := by
      by_contra! hboth
      have hℓ1 : 1 ≤ ℓ := by omega
      have hℓ2 : ℓ + 2 ≤ d := by omega
      have hstrict : d < (d - ℓ) * (ℓ + 1) := by zify [hℓ.le]; nlinarith
      omega
    rcases hzero with rfl | hℓ_eq
    · left; refine ⟨rfl, ?_⟩; have : d * I.card = d := by simpa using heq
      nlinarith
    · right; subst hℓ_eq
      rw [show d - (d - 1) = 1 by omega, one_mul] at heq
      have hcard_eq : I.card = 2 * d - 1 := by omega
      refine ⟨rfl, hcard_eq, ?_⟩
      by_contra! hne
      have hn_ge : 2 * d + 2 ≤ n := by omega
      have hbad : I.card * d ≤ (d - 1) * n := calc
        I.card * d = (2 * d - 1) * d := by rw [hcard_eq]
        _ ≤ (d - 1) * (2 * d + 2) := by
          zify [show 1 ≤ d by omega, show 1 ≤ 2 * d by omega]; nlinarith
        _ ≤ (d - 1) * n := Nat.mul_le_mul_left (d - 1) hn_ge
      omega
  · rintro (⟨rfl, hcard⟩ | ⟨rfl, hcard, _⟩)
    · rw [hcard]; simp
    · rw [hcard, show d - (d - 1) = 1 by omega, show 2 * d - 1 - (d - 1) = d by omega, one_mul]

/-- When `2 * d + 2 ≤ n` and `2 < d`, the only unstable pairs of codimension `d` are `Z_i`. -/
theorem rankLocusCodim_eq_iff_of_ge {d n ℓ : ℕ} {I : Finset (Fin n)}
    (hd : 2 < d) (hn : 2 * d + 2 ≤ n) (hU : IsUnstablePair d n ℓ I) :
    rankLocusCodim d ℓ I = d ↔ ℓ = 0 ∧ ∃ i : Fin n, I = {i} := by
  rw [rankLocusCodim_eq_iff hd (by omega) hU, Finset.card_eq_one]
  exact or_iff_left fun ⟨_, _, hn_eq⟩ ↦ by omega

/-- When `n = 2 * d` and `2 < d`, the unstable pairs of codimension `d` are `Z_i` and `N_i`. -/
theorem rankLocusCodim_eq_iff_of_eq_two_mul {d ℓ : ℕ} {I : Finset (Fin (2 * d))}
    (hd : 2 < d) (hU : IsUnstablePair d (2 * d) ℓ I) :
    rankLocusCodim d ℓ I = d ↔
      (ℓ = 0 ∧ ∃ i : Fin (2 * d), I = {i}) ∨
        (ℓ = d - 1 ∧ ∃ i : Fin (2 * d), I = {i}ᶜ) := by
  rw [rankLocusCodim_eq_iff hd le_rfl hU, Finset.card_eq_one]
  refine or_congr Iff.rfl (and_congr_right fun _ ↦ ?_)
  simp only [true_or, and_true]
  refine ⟨fun hcard ↦ ?_, fun ⟨i, hi⟩ ↦ by
    rw [hi, Finset.card_compl, Fintype.card_fin, Finset.card_singleton]⟩
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1
    (by rw [Finset.card_compl, Fintype.card_fin, hcard]; omega : Iᶜ.card = 1)
  exact ⟨i, by rw [← compl_compl I, hi]⟩

/-- When `n = 2 * d + 1` and `2 < d`, the unstable pairs of codimension `d` are `Z_i` and
`D_{i,j}` (`i < j`). -/
theorem rankLocusCodim_eq_iff_of_eq_two_mul_add_one {d ℓ : ℕ} {I : Finset (Fin (2 * d + 1))}
    (hd : 2 < d) (hU : IsUnstablePair d (2 * d + 1) ℓ I) :
    rankLocusCodim d ℓ I = d ↔
      (ℓ = 0 ∧ ∃ i : Fin (2 * d + 1), I = {i}) ∨
        (ℓ = d - 1 ∧ ∃ i j : Fin (2 * d + 1), i < j ∧ I = {i, j}ᶜ) := by
  rw [rankLocusCodim_eq_iff hd (by omega) hU, Finset.card_eq_one]
  refine or_congr Iff.rfl (and_congr_right fun _ ↦ ?_)
  simp only [or_true, and_true]
  constructor
  · intro hcard
    obtain ⟨i, j, hij, hij_eq⟩ := Finset.card_eq_two.1
      (by rw [Finset.card_compl, Fintype.card_fin, hcard]; omega : Iᶜ.card = 2)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, j, hlt, by rw [← compl_compl I, hij_eq]⟩
    · exact ⟨j, i, hgt, by rw [← compl_compl I, hij_eq, Finset.pair_comm]⟩
  · rintro ⟨i, j, hij, rfl⟩
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hij.ne]; omega

/-- **Intersection codimension ≥ 2 in `Z_i` and `N_i` (`n ≠ 2 d + 1`)**: restricted codimension
bounds `(I.card - 1 - ℓ) * (d - ℓ) ≥ 2` on `Z_i` (`i ∈ I`, `(ℓ, I) ≠ (0, {i})`) and
`(I.card - ℓ) * (d - 1 - ℓ) ≥ 2` on `N_i` (`n = 2 * d`, `i ∉ I`, `(ℓ, I) ≠ (d - 1, {i}ᶜ)`). -/
theorem inter_codim_ge_two_of_ne {d n ℓ : ℕ} {I : Finset (Fin n)} (i : Fin n)
    (hd : 2 < d) (hn : 2 * d ≤ n) (hU : IsUnstablePair d n ℓ I) :
    ((ℓ ≠ 0 ∨ I ≠ {i}) → i ∈ I → 2 ≤ (I.card - 1 - ℓ) * (d - ℓ)) ∧
      (n = 2 * d → (ℓ ≠ d - 1 ∨ I ≠ {i}ᶜ) → i ∉ I →
        ℓ ≤ d - 2 ∧ 2 ≤ (I.card - ℓ) * (d - 1 - ℓ)) := by
  have hm_gt : 2 * ℓ < I.card := by rcases hU with ⟨_, hmul⟩; nlinarith
  have hℓ : ℓ < d := hU.1
  constructor
  · intro hne hiI
    by_cases hℓ0 : ℓ = 0
    · subst hℓ0
      have hneI : I ≠ {i} := hne.resolve_left (not_not.2 rfl)
      have hcard2 : 2 ≤ I.card := by
        by_contra! hlt
        obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 (by omega : I.card = 1)
        exact hneI ((Finset.mem_singleton.1 hiI) ▸ rfl)
      nlinarith [Nat.mul_le_mul (show 1 ≤ I.card - 1 - 0 by omega) (show 3 ≤ d - 0 by omega)]
    · have hprod := Nat.mul_le_mul_right (d - ℓ) (show ℓ ≤ I.card - 1 - ℓ by omega)
      have hℓ1 : 1 ≤ ℓ := by omega
      have hmin : 2 ≤ ℓ * (d - ℓ) := by zify [hℓ.le]; nlinarith
      omega
  · intro hn2d hne hiI
    have hsub : I ⊆ {i}ᶜ := fun j hj ↦ Finset.mem_compl.2
      (Finset.mem_singleton.not.2 fun hji ↦ hiI (hji ▸ hj))
    have hc_compl : ({i}ᶜ : Finset (Fin n)).card = n - 1 := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
    have hcard_le_compl : I.card ≤ 2 * d - 1 := by have := Finset.card_le_card hsub; omega
    have hℓ_le : ℓ ≤ d - 2 := by
      by_contra! hgt
      have hℓ_eq : ℓ = d - 1 := by omega
      have hI_eq : I = {i}ᶜ := Finset.eq_of_subset_of_card_le hsub (by omega)
      exact hne.elim (· hℓ_eq) (· hI_eq)
    refine ⟨hℓ_le, ?_⟩
    have h2 := Nat.mul_le_mul_right (d - 1 - ℓ) (show ℓ + 1 ≤ I.card - ℓ by omega)
    have hmin : 2 ≤ (ℓ + 1) * (d - 1 - ℓ) := by
      have hℓ_add : ℓ + 2 ≤ d := by omega
      have hℓd1 : ℓ ≤ d - 1 := by omega
      have hd1 : 1 ≤ d := by omega
      zify [hℓd1, hd1] at hℓ_add hd ⊢; nlinarith
    omega

end CodimensionArithmetic

end SchubertCodimension

/-! ### 4. Normal disk coordinates and `D_{i,j}^±` components -/

section NormalDisk

/-- Normalized orthogonal coordinate projection `τ_i(G) = ‖(1 - P_G) e_i‖⁻¹ • (1 - P_G) e_i`. -/
def normalizedOrthCoordProj {r N : ℕ} (G : finiteGrassmannian ℝ r N) (i : Fin N) :
    EuclideanSpace ℝ (Fin N) :=
  ‖(1 - G.toEuclidean.starProjection) (EuclideanSpace.single i (1 : ℝ))‖⁻¹ •
    (1 - G.toEuclidean.starProjection) (EuclideanSpace.single i (1 : ℝ))

theorem one_sub_starProjection_single_eq_zero_iff {r N : ℕ} (G : finiteGrassmannian ℝ r N)
    (i : Fin N) :
    (1 - G.toEuclidean.starProjection) (EuclideanSpace.single i (1 : ℝ)) = 0 ↔
      EuclideanSpace.single i (1 : ℝ) ∈ G.toEuclidean := by
  rw [sub_apply, one_apply_eq_self, sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff]

/-- Positive component `D_{i,j}^+`: planes in `D_{i,j} \ (N_i ∪ N_j)` with `τ_i(G) = τ_j(G)`. -/
def coordPlaneInterLocusPos (r N : ℕ) (i j : Fin N) : Set (finiteGrassmannian ℝ r N) :=
  {G | G ∈ coordPlaneInterLocus ℝ r N i j \
      (essentialCoordLocus ℝ r N i ∪ essentialCoordLocus ℝ r N j) ∧
    normalizedOrthCoordProj G i = normalizedOrthCoordProj G j}

/-- Negative component `D_{i,j}^-`: planes in `D_{i,j} \ (N_i ∪ N_j)` with `τ_i(G) = -τ_j(G)`. -/
def coordPlaneInterLocusNeg (r N : ℕ) (i j : Fin N) : Set (finiteGrassmannian ℝ r N) :=
  {G | G ∈ coordPlaneInterLocus ℝ r N i j \
      (essentialCoordLocus ℝ r N i ∪ essentialCoordLocus ℝ r N j) ∧
    normalizedOrthCoordProj G i = -normalizedOrthCoordProj G j}

private theorem eq_zero_of_self_eq_neg {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} (h : x = -x) :
    x = 0 := by
  ext k
  have hk : x k = -(x k) := congrArg (fun y : EuclideanSpace ℝ (Fin N) ↦ y k) h
  change x k = 0; linarith

/-- For `1 ≤ r` and `i ≠ j`, `D_{i,j} \ (N_i ∪ N_j)` splits into `D_{i,j}^+ ∪ D_{i,j}^-`. -/
theorem coordPlaneInterLocus_diff_union {r N : ℕ} (hr : 1 ≤ r) {i j : Fin N} (hij : i ≠ j) :
    coordPlaneInterLocus ℝ r N i j \
        (essentialCoordLocus ℝ r N i ∪ essentialCoordLocus ℝ r N j) =
      coordPlaneInterLocusPos r N i j ∪ coordPlaneInterLocusNeg r N i j := by
  ext G
  simp only [mem_sdiff, Set.mem_union, coordPlaneInterLocusPos, coordPlaneInterLocusNeg,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hD, hnot⟩
    have hnot' := hnot; push Not at hnot'
    have hni := (mem_essentialCoordLocus_iff hr i G).not.1 hnot'.1
    have hnj := (mem_essentialCoordLocus_iff hr j G).not.1 hnot'.2
    obtain ⟨a, b, hab, hv⟩ := (mem_coordPlaneInterLocus_iff hr hij G).1 hD
    have ha0 : a ≠ 0 := by
      rintro rfl
      have hb0 : b ≠ 0 := hab.resolve_left (not_not.2 rfl)
      rw [zero_smul, zero_add] at hv
      have := Submodule.smul_mem G.toEuclidean b⁻¹ hv
      rw [inv_smul_smul₀ hb0] at this; exact hnj this
    let qi := (1 - G.toEuclidean.starProjection) (EuclideanSpace.single i (1 : ℝ))
    let qj := (1 - G.toEuclidean.starProjection) (EuclideanSpace.single j (1 : ℝ))
    have hqj_n : ‖qj‖ ≠ 0 :=
      norm_ne_zero_iff.2 ((one_sub_starProjection_single_eq_zero_iff G j).not.2 hnj)
    have hrel : a • qi + b • qj = 0 := by
      have h0 : (1 - G.toEuclidean.starProjection)
          (a • EuclideanSpace.single i (1 : ℝ) + b • EuclideanSpace.single j (1 : ℝ)) = 0 := by
        rw [sub_apply, one_apply_eq_self, Submodule.starProjection_eq_self_iff.2 hv, sub_self]
      simpa [qi, qj, map_add, map_smul] using h0
    let c : ℝ := -(a⁻¹ * b)
    have hqi_eq : qi = c • qj := calc
      qi = a⁻¹ • (a • qi) := (inv_smul_smul₀ ha0 qi).symm
      _ = a⁻¹ • -(b • qj) := by rw [eq_neg_of_add_eq_zero_left hrel]
      _ = c • qj := by simp [c, smul_neg, smul_smul, neg_smul]
    have hc_ne : c ≠ 0 := fun hc0 ↦ by
      have hqi0 : qi = 0 := by rw [hqi_eq, hc0, zero_smul]
      exact hni ((one_sub_starProjection_single_eq_zero_iff G i).1 hqi0)
    rcases lt_or_gt_of_ne hc_ne with hneg | hpos
    · right; refine ⟨⟨hD, hnot⟩, ?_⟩
      have hnorm : ‖qi‖⁻¹ * c = -‖qj‖⁻¹ := by
        rw [hqi_eq, norm_smul, Real.norm_eq_abs, abs_of_neg hneg, mul_inv]
        field_simp [hc_ne, hqj_n]
      calc normalizedOrthCoordProj G i = (‖qi‖⁻¹ * c) • qj := by
            simp [normalizedOrthCoordProj, qi, hqi_eq, smul_smul]
        _ = -normalizedOrthCoordProj G j := by rw [hnorm, neg_smul]; rfl
    · left; refine ⟨⟨hD, hnot⟩, ?_⟩
      have hnorm : ‖qi‖⁻¹ * c = ‖qj‖⁻¹ := by
        rw [hqi_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, mul_inv]
        field_simp [hc_ne, hqj_n]
      calc normalizedOrthCoordProj G i = (‖qi‖⁻¹ * c) • qj := by
            simp [normalizedOrthCoordProj, qi, hqi_eq, smul_smul]
        _ = normalizedOrthCoordProj G j := by rw [hnorm]; rfl
  · rintro (⟨hmem, _⟩ | ⟨hmem, _⟩) <;> exact hmem

/-- For `1 ≤ r`, `D_{i,j}^+` and `D_{i,j}^-` are disjoint. -/
theorem disjoint_coordPlaneInterLocusPos_neg {r N : ℕ} (hr : 1 ≤ r) (i j : Fin N) :
    Disjoint (coordPlaneInterLocusPos r N i j) (coordPlaneInterLocusNeg r N i j) := by
  rw [Set.disjoint_left]
  rintro G ⟨⟨_, hnot⟩, hpos⟩ ⟨_, hneg⟩
  have hnj := (mem_essentialCoordLocus_iff hr j G).not.1 fun hj ↦ hnot (Or.inr hj)
  have hqj_ne := (one_sub_starProjection_single_eq_zero_iff G j).not.2 hnj
  exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hqj_ne)) hqj_ne
    (eq_zero_of_self_eq_neg (hpos.symm.trans hneg))

/-- The subspace `(F ∩ (ℝ ∙ e_i)ᗮ) ⊔ (ℝ ∙ (e_i + u))` has dimension `r` when `e_i ∈ F`. -/
theorem finrank_normalSubspace {r N : ℕ} {F : finiteGrassmannian ℝ r N}
    {i : Fin N} (hF : EuclideanSpace.single i (1 : ℝ) ∈ F.toEuclidean) (u : F.toEuclideanᗮ) :
    Module.finrank ℝ ↥((F.toEuclidean ⊓ (ℝ ∙ EuclideanSpace.single i (1 : ℝ))ᗮ) ⊔
      (ℝ ∙ (EuclideanSpace.single i (1 : ℝ) + u.val))) = r := by
  let ei := EuclideanSpace.single i (1 : ℝ)
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := ℝ ∙ ei
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := F.toEuclidean ⊓ Lᗮ
  have hei_ne : ei ≠ 0 := fun h0 ↦ by
    simpa [ei] using congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x i) h0
  have hL_dim : Module.finrank ℝ L = 1 := finrank_span_singleton (K := ℝ) hei_ne
  have hF_dim : Module.finrank ℝ L + Module.finrank ℝ ↥(Lᗮ ⊓ F.toEuclidean) = r := by
    simpa [finrank_toEuclidean] using
      Submodule.finrank_add_inf_finrank_orthogonal ((Submodule.span_singleton_le_iff_mem _ _).2 hF)
  have hW_dim : Module.finrank ℝ W = r - 1 := by
    rw [show W = Lᗮ ⊓ F.toEuclidean from inf_comm _ _]; omega
  let v := ei + u.val
  have hv_inner : ⟪ei, v⟫_ℝ = 1 := by
    rw [inner_add_right, EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_eq_same,
      (Submodule.mem_orthogonal _ _).1 u.property ei hF, add_zero]
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv_inner
  have hinf : W ⊓ (ℝ ∙ v) = ⊥ := by
    rw [eq_bot_iff]; intro x ⟨hxW, hxv⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hxv
    have hx_orth : ⟪ei, c • v⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal L _).1 hxW.2 ei (Submodule.mem_span_singleton_self ei)
    rw [inner_smul_right, hv_inner, mul_one] at hx_orth; simp [hx_orth]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W (ℝ ∙ v)
  rw [hinf, finrank_bot, add_zero, hW_dim, finrank_span_singleton (K := ℝ) hv_ne] at hsup
  change Module.finrank ℝ ↥(W ⊔ (ℝ ∙ v)) = r; omega

/-- Normal disk parameterization at `F ∈ N_i` (`e_i ∈ F.toEuclidean`), sending `u ∈ F.toEuclideanᗮ`
to the `r`-plane `(F ∩ (ℝ ∙ e_i)ᗮ) ⊔ (ℝ ∙ (e_i + u))` (equal to `F` if `e_i ∉ F.toEuclidean`). -/
def normalPlane {r N : ℕ} (F : finiteGrassmannian ℝ r N) (i : Fin N)
    (u : F.toEuclideanᗮ) : finiteGrassmannian ℝ r N := by
  classical
  exact if hF : EuclideanSpace.single i (1 : ℝ) ∈ F.toEuclidean then
    ⟨Submodule.map (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).toLinearMap
      ((F.toEuclidean ⊓ (ℝ ∙ EuclideanSpace.single i (1 : ℝ))ᗮ) ⊔
        (ℝ ∙ (EuclideanSpace.single i (1 : ℝ) + u.val))),
      ((WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).finrank_map_eq _).trans (finrank_normalSubspace hF u)⟩
  else F

/-- Euclidean subspace of `normalPlane F i u` when `e_i ∈ F.toEuclidean`. -/
theorem toEuclidean_normalPlane_of_mem {r N : ℕ} {F : finiteGrassmannian ℝ r N} {i : Fin N}
    (hF : EuclideanSpace.single i (1 : ℝ) ∈ F.toEuclidean) (u : F.toEuclideanᗮ) :
    (normalPlane F i u).toEuclidean =
      (F.toEuclidean ⊓ (ℝ ∙ EuclideanSpace.single i (1 : ℝ))ᗮ) ⊔
        (ℝ ∙ (EuclideanSpace.single i (1 : ℝ) + u.val)) := by
  ext x; rw [mem_toEuclidean]; classical dsimp only [normalPlane]; rw [dite_eq_left hF]
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).injective hyx ▸ hy,
    fun hx ↦ ⟨x, hx, rfl⟩⟩

private theorem add_smul_single_mem_normalPlane {r N : ℕ} {F : finiteGrassmannian ℝ r N}
    {i j : Fin N} (hF : EuclideanSpace.single i (1 : ℝ) ∈ F.toEuclidean) (hij : j ≠ i) (t : ℝ) :
    EuclideanSpace.single i (1 : ℝ) + t • EuclideanSpace.single j (1 : ℝ) ∈
      (normalPlane F i
        ⟨t • F.toEuclideanᗮ.starProjection (EuclideanSpace.single j (1 : ℝ)),
          Submodule.smul_mem _ t (Submodule.starProjection_apply_mem _ _)⟩).toEuclidean := by
  rw [toEuclidean_normalPlane_of_mem hF]
  let ei := EuclideanSpace.single i (1 : ℝ)
  let ej := EuclideanSpace.single j (1 : ℝ)
  let wj := F.toEuclidean.starProjection ej
  let pj := F.toEuclideanᗮ.starProjection ej
  have hej_decomp : ej = wj + pj :=
    (Submodule.starProjection_add_starProjection_orthogonal (K := F.toEuclidean) ej).symm
  have hwj_orth : wj ∈ (ℝ ∙ ei)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro y hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [inner_smul_left, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 hF, EuclideanSpace.inner_single_left, map_one, one_mul]
    simp [ej, hij.symm]
  have hwj_W : t • wj ∈ F.toEuclidean ⊓ (ℝ ∙ ei)ᗮ :=
    ⟨Submodule.smul_mem _ t (Submodule.starProjection_apply_mem _ _),
      Submodule.smul_mem _ t hwj_orth⟩
  have heq : ei + t • ej = t • wj + (ei + t • pj) := by rw [hej_decomp, smul_add]; abel
  rw [heq]; exact Submodule.add_mem_sup hwj_W (Submodule.mem_span_singleton_self _)

private theorem one_le_of_single_mem {r N : ℕ} {F : finiteGrassmannian ℝ r N} {i : Fin N}
    (hF : EuclideanSpace.single i (1 : ℝ) ∈ F.toEuclidean) : 1 ≤ r := by
  by_contra! hr0
  have hdim : Module.finrank ℝ F.toEuclidean = 0 := (finrank_toEuclidean F).trans (by omega)
  rw [Submodule.finrank_eq_zero] at hdim; rw [hdim, Submodule.mem_bot] at hF
  simpa using congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x i) hF

/-- Along the ray `u = t • P_{Fᗮ} e_j` (`j ≠ i`), `normalPlane F i u` lies in `D_{i,j}`. -/
theorem normalPlane_mem_coordPlaneInterLocus {r N : ℕ} {F : finiteGrassmannian ℝ r N}
    {i j : Fin N} (hF : EuclideanSpace.single i (1 : ℝ) ∈ F.toEuclidean) (hij : j ≠ i) (t : ℝ) :
    normalPlane F i
      ⟨t • F.toEuclideanᗮ.starProjection (EuclideanSpace.single j (1 : ℝ)),
        Submodule.smul_mem _ t (Submodule.starProjection_apply_mem _ _)⟩ ∈
      coordPlaneInterLocus ℝ r N i j :=
  (mem_coordPlaneInterLocus_iff (one_le_of_single_mem hF) hij.symm _).2
    ⟨1, t, Or.inl one_ne_zero, by simpa using add_smul_single_mem_normalPlane hF hij t⟩

private theorem single_notMem_normalPlane_of_ne_zero {r N : ℕ} {F : finiteGrassmannian ℝ r N}
    {i j : Fin N} (hF : EuclideanSpace.single i (1 : ℝ) ∈ F.toEuclidean)
    (hpj : F.toEuclideanᗮ.starProjection (EuclideanSpace.single j (1 : ℝ)) ≠ 0)
    {t : ℝ} (ht : t ≠ 0) :
    EuclideanSpace.single i (1 : ℝ) ∉
      (normalPlane F i
        ⟨t • F.toEuclideanᗮ.starProjection (EuclideanSpace.single j (1 : ℝ)),
          Submodule.smul_mem _ t (Submodule.starProjection_apply_mem _ _)⟩).toEuclidean := by
  rw [toEuclidean_normalPlane_of_mem hF]; intro hmem
  obtain ⟨w, hw, y, hy, hsum⟩ := Submodule.mem_sup.1 hmem
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  let ei := EuclideanSpace.single i (1 : ℝ)
  let pj := F.toEuclideanᗮ.starProjection (EuclideanSpace.single j (1 : ℝ))
  have hc1 : c = 1 := by
    have hin : ⟪ei, w + c • (ei + t • pj)⟫_ℝ = ⟪ei, ei⟫_ℝ := congrArg (fun z ↦ ⟪ei, z⟫_ℝ) hsum
    have hw0 : ⟪ei, w⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).1 hw.2 ei (Submodule.mem_span_singleton_self ei)
    have hpj0 : ⟪ei, pj⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).1 (Submodule.starProjection_apply_mem _ _) ei hF
    have hei1 : ⟪ei, ei⟫_ℝ = 1 := by
      rw [EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_eq_same]
    rw [inner_add_right, inner_smul_right, inner_add_right, inner_smul_right,
      hw0, hpj0, hei1] at hin
    linarith
  rw [hc1, one_smul] at hsum
  have heq : t • pj = -w := by
    ext k; have hk := congrArg (fun z : EuclideanSpace ℝ (Fin N) ↦ z k) hsum
    simp only [PiLp.add_apply, PiLp.neg_apply] at hk ⊢; linarith
  have hmem_inf : t • pj ∈ F.toEuclidean ⊓ F.toEuclideanᗮ :=
    ⟨heq ▸ Submodule.neg_mem _ hw.1,
      Submodule.smul_mem _ t (Submodule.starProjection_apply_mem _ _)⟩
  rw [(Submodule.orthogonal_disjoint F.toEuclidean).eq_bot, Submodule.mem_bot] at hmem_inf
  exact smul_ne_zero ht hpj hmem_inf

/-- When `p_j = P_{Fᗮ} e_j ≠ 0` (`j ≠ i`), `t ≠ 0`, and `e_j ∉ G_{t p_j}`,
`normalPlane F i (t • p_j) ∈ D_{i,j}^+ ↔ t < 0`. -/
theorem normalPlane_mem_coordPlaneInterLocusPos_iff {r N : ℕ} {F : finiteGrassmannian ℝ r N}
    {i j : Fin N} (hF : EuclideanSpace.single i (1 : ℝ) ∈ F.toEuclidean) (hij : j ≠ i)
    (hpj : F.toEuclideanᗮ.starProjection (EuclideanSpace.single j (1 : ℝ)) ≠ 0)
    {t : ℝ} (ht : t ≠ 0)
    (hej : EuclideanSpace.single j (1 : ℝ) ∉
      (normalPlane F i
        ⟨t • F.toEuclideanᗮ.starProjection (EuclideanSpace.single j (1 : ℝ)),
          Submodule.smul_mem _ t (Submodule.starProjection_apply_mem _ _)⟩).toEuclidean) :
    normalPlane F i
      ⟨t • F.toEuclideanᗮ.starProjection (EuclideanSpace.single j (1 : ℝ)),
        Submodule.smul_mem _ t (Submodule.starProjection_apply_mem _ _)⟩ ∈
      coordPlaneInterLocusPos r N i j ↔ t < 0 := by
  let G := normalPlane F i
    ⟨t • F.toEuclideanᗮ.starProjection (EuclideanSpace.single j (1 : ℝ)),
      Submodule.smul_mem _ t (Submodule.starProjection_apply_mem _ _)⟩
  have hr := one_le_of_single_mem hF
  have hD : G ∈ coordPlaneInterLocus ℝ r N i j := normalPlane_mem_coordPlaneInterLocus hF hij t
  have hnot : G ∉ essentialCoordLocus ℝ r N i ∪ essentialCoordLocus ℝ r N j := by
    rintro (hi | hj)
    · exact single_notMem_normalPlane_of_ne_zero hF hpj ht
        ((mem_essentialCoordLocus_iff hr i G).1 hi)
    · exact hej ((mem_essentialCoordLocus_iff hr j G).1 hj)
  let qi := (1 - G.toEuclidean.starProjection) (EuclideanSpace.single i (1 : ℝ))
  let qj := (1 - G.toEuclidean.starProjection) (EuclideanSpace.single j (1 : ℝ))
  have hqj_ne : qj ≠ 0 := (one_sub_starProjection_single_eq_zero_iff G j).not.2 hej
  have hqj_n : ‖qj‖ ≠ 0 := norm_ne_zero_iff.2 hqj_ne
  have hrel : qi = (-t) • qj := by
    have hv := add_smul_single_mem_normalPlane hF hij t
    have h0 : (1 - G.toEuclidean.starProjection)
        (EuclideanSpace.single i (1 : ℝ) + t • EuclideanSpace.single j (1 : ℝ)) = 0 := by
      rw [sub_apply, one_apply_eq_self, Submodule.starProjection_eq_self_iff.2 hv, sub_self]
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left (by simpa [qi, qj, map_add, map_smul] using h0)
  change G ∈ coordPlaneInterLocusPos r N i j ↔ t < 0
  rw [coordPlaneInterLocusPos, Set.mem_ofPred_eq, and_iff_right ⟨hD, hnot⟩]
  constructor
  · intro hτ; by_contra! ht_nonneg
    have hneg_t : -t < 0 := neg_lt_zero.2 (lt_of_le_of_ne ht_nonneg ht.symm)
    have hnorm : ‖qi‖⁻¹ * (-t) = -‖qj‖⁻¹ := by
      rw [hrel, norm_smul, Real.norm_eq_abs, abs_of_neg hneg_t, mul_inv]
      field_simp [neg_ne_zero.2 ht, hqj_n]
    have hneg_eq : normalizedOrthCoordProj G i = -normalizedOrthCoordProj G j := calc
      normalizedOrthCoordProj G i = (‖qi‖⁻¹ * (-t)) • qj := by
        simp [normalizedOrthCoordProj, qi, hrel, smul_smul]
      _ = -normalizedOrthCoordProj G j := by rw [hnorm, neg_smul]; rfl
    exact smul_ne_zero (inv_ne_zero hqj_n) hqj_ne
      (eq_zero_of_self_eq_neg (hτ.symm.trans hneg_eq))
  · intro ht_neg
    have hnorm : ‖qi‖⁻¹ * (-t) = ‖qj‖⁻¹ := by
      rw [hrel, norm_smul, Real.norm_eq_abs, abs_of_pos (neg_pos.2 ht_neg), mul_inv]
      field_simp [neg_ne_zero.2 ht, hqj_n]
    calc normalizedOrthCoordProj G i = (‖qi‖⁻¹ * (-t)) • qj := by
          simp [normalizedOrthCoordProj, qi, hrel, smul_smul]
      _ = normalizedOrthCoordProj G j := by rw [hnorm]; rfl

/-- When `p_j = P_{Fᗮ} e_j ≠ 0` (`j ≠ i`), `t ≠ 0`, and `e_j ∉ G_{t p_j}`,
`normalPlane F i (t • p_j) ∈ D_{i,j}^- ↔ 0 < t`. -/
theorem normalPlane_mem_coordPlaneInterLocusNeg_iff {r N : ℕ} {F : finiteGrassmannian ℝ r N}
    {i j : Fin N} (hF : EuclideanSpace.single i (1 : ℝ) ∈ F.toEuclidean) (hij : j ≠ i)
    (hpj : F.toEuclideanᗮ.starProjection (EuclideanSpace.single j (1 : ℝ)) ≠ 0)
    {t : ℝ} (ht : t ≠ 0)
    (hej : EuclideanSpace.single j (1 : ℝ) ∉
      (normalPlane F i
        ⟨t • F.toEuclideanᗮ.starProjection (EuclideanSpace.single j (1 : ℝ)),
          Submodule.smul_mem _ t (Submodule.starProjection_apply_mem _ _)⟩).toEuclidean) :
    normalPlane F i
      ⟨t • F.toEuclideanᗮ.starProjection (EuclideanSpace.single j (1 : ℝ)),
        Submodule.smul_mem _ t (Submodule.starProjection_apply_mem _ _)⟩ ∈
      coordPlaneInterLocusNeg r N i j ↔ 0 < t := by
  let G := normalPlane F i
    ⟨t • F.toEuclideanᗮ.starProjection (EuclideanSpace.single j (1 : ℝ)),
      Submodule.smul_mem _ t (Submodule.starProjection_apply_mem _ _)⟩
  have hr := one_le_of_single_mem hF
  have hnot : G ∉ essentialCoordLocus ℝ r N i ∪ essentialCoordLocus ℝ r N j := by
    rintro (hi | hj)
    · exact single_notMem_normalPlane_of_ne_zero hF hpj ht
        ((mem_essentialCoordLocus_iff hr i G).1 hi)
    · exact hej ((mem_essentialCoordLocus_iff hr j G).1 hj)
  have hmem_diff : G ∈ coordPlaneInterLocus ℝ r N i j \
      (essentialCoordLocus ℝ r N i ∪ essentialCoordLocus ℝ r N j) :=
    ⟨normalPlane_mem_coordPlaneInterLocus hF hij t, hnot⟩
  rw [coordPlaneInterLocus_diff_union hr hij.symm] at hmem_diff
  have hpos_iff := normalPlane_mem_coordPlaneInterLocusPos_iff hF hij hpj ht hej
  have hdisj := Set.disjoint_left.1 (disjoint_coordPlaneInterLocusPos_neg hr i j)
  exact ⟨fun hneg ↦ lt_of_le_of_ne (not_lt.1 (mt hpos_iff.2 fun hp ↦ hdisj hp hneg)) ht.symm,
    fun ht_pos ↦ hmem_diff.resolve_left (mt hpos_iff.1 (not_lt_of_gt ht_pos))⟩

end NormalDisk

/-! ### 5. Concrete non-vacuity witnesses -/

section Witnesses

/-- Concrete witness in `finiteGrassmannian ℝ 3 6`: `basePlane ℝ (by decide : 3 ≤ 6)` lies in
`essentialCoordLocus ℝ 3 6 0` (`N_0`) and `zeroCoordLocus ℝ 3 6 3` (`Z_3`), does not lie in
`zeroCoordLocus ℝ 3 6 0`, and has `{0, 1, 2}` in its `pluckerSupport`. -/
theorem basePlane_three_six_witness :
    let V := basePlane ℝ (by decide : 3 ≤ 6)
    V ∈ essentialCoordLocus ℝ 3 6 0 ∧
      V ∈ zeroCoordLocus ℝ 3 6 3 ∧
      V ∉ zeroCoordLocus ℝ 3 6 0 ∧
      ({0, 1, 2} : Finset (Fin 6)) ∈ pluckerSupport V := by
  dsimp only
  let V := basePlane ℝ (by decide : 3 ≤ 6)
  have he0 : EuclideanSpace.single (0 : Fin 6) (1 : ℝ) ∈ V.toEuclidean := by
    rw [mem_toEuclidean, mem_basePlane_iff]; intro k hk; simp [show k ≠ 0 by omega]
  have he3_orth : EuclideanSpace.single (3 : Fin 6) (1 : ℝ) ∈ V.toEuclideanᗮ := by
    rw [Submodule.mem_orthogonal]; intro v hv
    rw [mem_toEuclidean, mem_basePlane_iff] at hv
    rw [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
    exact hv 3 (by decide)
  have hN0 := (mem_essentialCoordLocus_iff (by decide) 0 V).2 he0
  have hnotZ0 : V ∉ zeroCoordLocus ℝ 3 6 0 := fun hZ0 ↦ by
    have hmem : V ∈ zeroCoordLocus ℝ 3 6 0 ∩ essentialCoordLocus ℝ 3 6 0 := ⟨hZ0, hN0⟩
    rwa [zeroCoordLocus_inter_essentialCoordLocus_eq_empty (by decide : 1 ≤ 3) 0] at hmem
  refine ⟨hN0, (mem_zeroCoordLocus_iff 3 V).2 he3_orth, hnotZ0, by decide, ?_⟩
  let B : Finset (Fin 6) := {0, 1, 2}
  have hinf : V.toEuclidean ⊓ coordSubspace ℝ 6 Bᶜ = ⊥ := by
    rw [eq_bot_iff]; intro x ⟨hxV, hxB⟩
    have hxV' := (mem_basePlane_iff (by decide : 3 ≤ 6) x.ofLp).1 (mem_toEuclidean.1 hxV)
    have hxB' := (mem_coordSubspace_iff Bᶜ x).1 hxB
    ext k; fin_cases k
    · exact hxB' 0 (by decide)
    · exact hxB' 1 (by decide)
    · exact hxB' 2 (by decide)
    · exact hxV' 3 (by decide)
    · exact hxV' 4 (by decide)
    · exact hxV' 5 (by decide)
  have hdual := finrank_projCoordSpan_add_finrank_inf_compl V B
  rwa [hinf, finrank_bot, add_zero] at hdual

end Witnesses

end finiteGrassmannian

end TauCeti
