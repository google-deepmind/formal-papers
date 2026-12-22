module

public import TauCeti.LinearAlgebra.Orientation.Prod
public import TauCeti.Topology.Grassmannian.Oriented
public import TauCeti.Topology.Grassmannian.Stabilization
public import TauCeti.Topology.VectorBundle.Pullback
public import TauCeti.Topology.VectorBundle.SphereBundle.Stiefel

/-!
# Oriented Rank Stabilization and the Partial Flag Sphere Bundles

Reusable topological infrastructure on finite oriented real Grassmannians
`TauCeti.finiteOrientedGrassmannian r N`:

1. **Oriented rank stabilization**: the closed embedding `rankStabilization`
   ($\widetilde{j} : \widetilde{G}_{N,r} \hookrightarrow \widetilde{G}_{N+1,r+1}$) prepending $e_0$,
   lifting `TauCeti.finiteGrassmannian.rankStabilization`, intertwining
   `VectorBundleOrientationCover.deck`, and identifying its range with oriented planes containing
   $e_0$.
2. **Oriented orthogonal complement bundle**: the pullback bundle `TautologicalOrthogonal`
   ($\widetilde{\gamma}_{N,r}^\perp$), total-space embeddings into
   `finiteOrientedGrassmannian r N × EuclideanSpace ℝ (Fin N)`, and continuity of fibre norms.
3. **Partial flag space and dual sphere-bundle identifications**: the compact Hausdorff partial
   flag space `PartialFlagSpace r N` ($W_{r,1}^N = \{(P, v) \in \widetilde{G}_{N,r} \times S^{N-1}
   \mid v \perp P\}$), its projections `partialFlagFst` ($p_1$) and `partialFlagSpan`
   ($\mathrm{sp}$), explicit homeomorphisms `partialFlagEquivOrthogonalSphere`
   ($W_{r,1}^N \simeq_t S(\widetilde{\gamma}_{N,r}^\perp)$) and
   `partialFlagEquivTautologicalSphere` ($W_{r,1}^N \simeq_t S(\widetilde{\gamma}_{N,r+1})$),
   and sharp non-vacuity and empty-regime witnesses.

## Main declarations

- **Oriented rank stabilization**: `rankStabilization`, `rankStabilizationMap`,
  `forget_rankStabilization`, `rankStabilization_orientedFrameSpan`, `continuous_rankStabilization`,
  `rankStabilization_injective`, `isClosedEmbedding_rankStabilization`, `rankStabilization_deck`,
  `mem_range_rankStabilization_iff`.
- **Oriented orthogonal complement bundle**: `TautologicalOrthogonal`,
  `isEmbedding_totalSpace_tautological`, `isEmbedding_totalSpace_tautologicalOrthogonal`,
  `continuous_norm_tautological`, `continuous_norm_tautologicalOrthogonal`.
- **Partial flag space and dual sphere bundles**: `PartialFlagSpace`, `isClosed_partialFlagSet`,
  `instCompactSpacePartialFlagSpace`, `partialFlagFst`, `partialFlagSpan`, `partialFlagSpan_deck`,
  `partialFlagSpan_neg`, `partialFlagEquivOrthogonalSphere`, `partialFlagEquivTautologicalSphere`,
  `nonempty_partialFlagSpace_iff`, `isEmpty_partialFlagSpace_iff`,
  `nontrivial_partialFlagSpace_iff`.

## References

* Uroš A. Colović, Milica Jovanović, Branislav I. Prvulović, *Cohomology rings of oriented
  Grassmann manifolds $\widetilde G_{2^t,4}$*, arXiv:2410.09323 (2024) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open Bundle Metric Module Set Topology
open scoped InnerProductSpace

namespace TauCeti

namespace finiteOrientedGrassmannian

/-! ### 1. Oriented rank stabilization -/

section RankStabilization

variable {r : ℕ+} {N : ℕ}

/-- The fibre of the real tautological bundle over `V` has dimension `r`. -/
theorem finrank_tautological_fiber (V : finiteGrassmannian ℝ r N) :
    finrank ℝ (finiteGrassmannian.Tautological ℝ r N V) = (r : ℕ) :=
  (finiteGrassmannian.tautologicalEquiv ℝ r N V).finrank_eq.trans V.property

/-- Fibrewise linear equivalence identifying `ℝ × γ_V` with `γ_{j(V)}` by prepending the scalar
coordinate in index `0` and shifting the coordinates of `V` by `Fin.succ`. -/
def rankStabilizationLinearEquiv (V : finiteGrassmannian ℝ r N) :
    (ℝ × finiteGrassmannian.Tautological ℝ r N V) ≃ₗ[ℝ]
      finiteGrassmannian.Tautological ℝ ((r : ℕ) + 1) (N + 1)
        (finiteGrassmannian.rankStabilization V) :=
  ((LinearEquiv.refl ℝ ℝ).prodCongr (finiteGrassmannian.tautologicalEquiv ℝ r N V)).trans <|
    V.val.finConsEquiv.trans <|
      (LinearEquiv.ofEq _ _ (finiteGrassmannian.coe_rankStabilization V).symm).trans
        (finiteGrassmannian.tautologicalEquiv ℝ ((r : ℕ) + 1) (N + 1)
          (finiteGrassmannian.rankStabilization V)).symm

@[simp]
theorem coe_rankStabilizationLinearEquiv_apply (V : finiteGrassmannian ℝ r N)
    (a : ℝ) (v : finiteGrassmannian.Tautological ℝ r N V) :
    (rankStabilizationLinearEquiv V (a, v) : EuclideanSpace ℝ (Fin (N + 1))) =
      WithLp.toLp 2 (Fin.cons a (WithLp.ofLp v.val)) := by
  change ((finiteGrassmannian.tautologicalEquiv ℝ ((r : ℕ) + 1) (N + 1)
      (finiteGrassmannian.rankStabilization V)).symm
      (LinearEquiv.ofEq _ _ (finiteGrassmannian.coe_rankStabilization V).symm
        (V.val.finConsEquiv (a, finiteGrassmannian.tautologicalEquiv ℝ r N V v))) :
      EuclideanSpace ℝ (Fin (N + 1))) = _
  rw [finiteGrassmannian.tautologicalEquiv_symm_apply]
  simp only [LinearEquiv.coe_ofEq_apply, Submodule.coe_finConsEquiv_apply,
    finiteGrassmannian.tautologicalEquiv_apply]

/-- Oriented rank stabilization `j̃ : G̃_{N,r} → G̃_{N+1,r+1}` prepending `e₀` to an oriented
`r`-plane and shifting the original coordinates by `Fin.succ`. -/
def rankStabilization (p : finiteOrientedGrassmannian r N) :
    finiteOrientedGrassmannian (r + 1) (N + 1) :=
  ⟨finiteGrassmannian.rankStabilization p.proj,
    Orientation.reindex ℝ
        (finiteGrassmannian.Tautological ℝ ((r : ℕ) + 1) (N + 1)
          (finiteGrassmannian.rankStabilization p.proj))
        (finCongr (add_comm 1 (r : ℕ))) <|
      Orientation.map (Fin (1 + (r : ℕ))) (rankStabilizationLinearEquiv p.proj) <|
        Orientation.prod (Module.Basis.singleton (Fin 1) ℝ).orientation p.orientation
          (Module.finrank_self ℝ) (finrank_tautological_fiber p.proj)⟩

/-- Underlying unoriented plane of `rankStabilization p`. -/
@[simp]
theorem proj_rankStabilization (p : finiteOrientedGrassmannian r N) :
    (rankStabilization p).proj = finiteGrassmannian.rankStabilization p.proj := rfl

/-- Oriented rank stabilization lifts unoriented rank stabilization along `forget`. -/
theorem forget_rankStabilization (p : finiteOrientedGrassmannian r N) :
    forget (rankStabilization p) = finiteGrassmannian.rankStabilization (forget p) := rfl

/-- Oriented rank stabilization intertwines the orientation-reversing deck involution. -/
@[simp]
theorem rankStabilization_deck (p : finiteOrientedGrassmannian r N) :
    rankStabilization (VectorBundleOrientationCover.deck p) =
      VectorBundleOrientationCover.deck (rankStabilization p) := by
  rw [rankStabilization, VectorBundleOrientationCover.deck_apply,
    VectorBundleOrientationCover.deck_apply, rankStabilization]
  simp only [Orientation.prod_neg_right, Orientation.map_neg, Orientation.reindex_neg]; rfl

/-- On frames, oriented rank stabilization agrees with prepending `e₀` via
`finiteFullRankFrame.rankStabilization`. -/
@[simp]
theorem rankStabilization_orientedFrameSpan (f : finiteFullRankFrame ℝ r N) :
    rankStabilization (orientedFrameSpan f) =
      orientedFrameSpan (r := r + 1) (finiteFullRankFrame.rankStabilization f) := by
  let f' : finiteFullRankFrame ℝ ((r + 1 : ℕ+) : ℕ) (N + 1) := f.rankStabilization
  have hproj : finiteGrassmannian.frameSpan f' =
      finiteGrassmannian.rankStabilization (finiteGrassmannian.frameSpan f) :=
    finiteGrassmannian.frameSpan_rankStabilization f
  have hmk₁ := orientedFrameSpan_eq_mk f rfl
  have hmk₂ := orientedFrameSpan_eq_mk (r := r + 1) f' hproj
  change rankStabilization (orientedFrameSpan f) = orientedFrameSpan (r := r + 1) f'
  rw [hmk₁, hmk₂, rankStabilization]; dsimp only
  refine congrArg (VectorBundleOrientationCover.mk _) ?_
  rw [Orientation.prod_basis_orientation, ← Module.Basis.orientation_map,
    ← Module.Basis.orientation_reindex]; congr 1
  refine Module.Basis.eq_of_apply_eq fun k ↦ ?_; ext1
  refine Fin.cases ?_ (fun i ↦ ?_) k
  · have h0 : finSumFinEquiv.symm ((finCongr (add_comm 1 (r : ℕ))).symm (0 : Fin ((r : ℕ) + 1))) =
        Sum.inl 0 := by
      rw [show (finCongr (add_comm 1 (r : ℕ))).symm (0 : Fin ((r : ℕ) + 1)) =
        Fin.castAdd (r : ℕ) (0 : Fin 1) by ext; rfl, finSumFinEquiv_symm_apply_castAdd]
    have hfb := finiteGrassmannian.coe_frameBasis_apply f' hproj (0 : Fin ((r + 1 : ℕ+) : ℕ))
    simp only [Module.Basis.reindex_apply, Module.Basis.map_apply, h0, Module.Basis.prod_apply,
      Sum.elim_inl, Function.comp_apply, LinearMap.coe_inl, Module.Basis.singleton_apply,
      coe_rankStabilizationLinearEquiv_apply]
    refine (hfb.trans (congrArg (WithLp.toLp 2) ?_)).symm
    change f.rankStabilization.val 0 = Fin.cons (1 : ℝ) (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin N)))
    rw [finiteFullRankFrame.coe_rankStabilization, Fin.cons_zero]
    ext j; refine Fin.cases ?_ (fun j ↦ ?_) j <;> simp
  · have hs : finSumFinEquiv.symm ((finCongr (add_comm 1 (r : ℕ))).symm i.succ) =
        Sum.inr i := by
      rw [show (finCongr (add_comm 1 (r : ℕ))).symm i.succ = Fin.natAdd 1 i by
        ext; simp [Nat.add_comm], finSumFinEquiv_symm_apply_natAdd]
    have hfb := finiteGrassmannian.coe_frameBasis_apply f' hproj i.succ
    simp only [Module.Basis.reindex_apply, Module.Basis.map_apply, hs, Module.Basis.prod_apply,
      Sum.elim_inr, Function.comp_apply, LinearMap.coe_inr,
      coe_rankStabilizationLinearEquiv_apply, finiteGrassmannian.coe_frameBasis_apply,
      WithLp.ofLp_toLp]
    refine (hfb.trans (congrArg (WithLp.toLp 2) ?_)).symm
    change f.rankStabilization.val i.succ = Fin.cons 0 (f.val i)
    rw [finiteFullRankFrame.coe_rankStabilization, Fin.cons_succ]

/-- Oriented rank stabilization is continuous. -/
@[fun_prop]
theorem continuous_rankStabilization :
    Continuous (rankStabilization :
      finiteOrientedGrassmannian r N → finiteOrientedGrassmannian (r + 1) (N + 1)) :=
  isQuotientMap_orientedFrameSpan_toFullRankFrame.continuous_iff.2 <|
    ((continuous_orientedFrameSpan (r := r + 1) (N := N + 1)).comp
      (finiteFullRankFrame.continuous_rankStabilization.comp
        finiteOrthonormalFrame.continuous_toFullRankFrame)).congr fun f ↦
      (rankStabilization_orientedFrameSpan f.toFullRankFrame).symm

/-- Oriented rank stabilization as a bundled continuous map. -/
def rankStabilizationMap :
    C(finiteOrientedGrassmannian r N, finiteOrientedGrassmannian (r + 1) (N + 1)) :=
  ⟨rankStabilization, continuous_rankStabilization⟩

@[simp]
theorem rankStabilizationMap_apply (p : finiteOrientedGrassmannian r N) :
    rankStabilizationMap p = rankStabilization p := rfl

/-- Oriented rank stabilization is injective. -/
theorem rankStabilization_injective :
    Function.Injective (rankStabilization :
      finiteOrientedGrassmannian r N → finiteOrientedGrassmannian (r + 1) (N + 1)) := by
  intro p q hpq
  have hproj : p.proj = q.proj :=
    finiteGrassmannian.rankStabilization_injective
      (congrArg VectorBundleOrientationCover.proj hpq)
  rcases VectorBundleOrientationCover.eq_or_eq_deck (by simp) hproj with rfl | rfl
  · rfl
  · rw [rankStabilization_deck] at hpq
    exact absurd hpq (VectorBundleOrientationCover.deck_ne_self (rankStabilization q))

/-- Oriented rank stabilization is a closed topological embedding. -/
theorem isClosedEmbedding_rankStabilization :
    IsClosedEmbedding (rankStabilization :
      finiteOrientedGrassmannian r N → finiteOrientedGrassmannian (r + 1) (N + 1)) :=
  continuous_rankStabilization.isClosedEmbedding rankStabilization_injective

/-- An oriented `(r + 1)`-plane in `ℝ^(N + 1)` lies in the range of oriented rank stabilization if
and only if it contains the first standard coordinate vector `e₀`. -/
theorem mem_range_rankStabilization_iff (q : finiteOrientedGrassmannian (r + 1) (N + 1)) :
    q ∈ range (rankStabilization :
        finiteOrientedGrassmannian r N → finiteOrientedGrassmannian (r + 1) (N + 1)) ↔
      Pi.single (0 : Fin (N + 1)) 1 ∈ q.proj.val := by
  refine ⟨by rintro ⟨p, rfl⟩; exact finiteGrassmannian.single_zero_mem_rankStabilization p.proj,
    fun hq ↦ ?_⟩
  obtain ⟨V, hV⟩ := (finiteGrassmannian.mem_range_rankStabilization (r := (r : ℕ)) q.proj).2 hq
  obtain ⟨p, hp⟩ := VectorBundleOrientationCover.surjective_proj
    (F := Fin r → ℝ) (E := finiteGrassmannian.Tautological ℝ r N) (ι := Fin r) (by simp) V
  have hproj : (rankStabilization p).proj = q.proj := by simpa [proj_rankStabilization, hp] using hV
  rcases VectorBundleOrientationCover.eq_or_eq_deck
      (by rw [Fintype.card_fin, Module.finrank_fin_fun]) hproj with h | h
  · exact ⟨p, h⟩
  · exact ⟨VectorBundleOrientationCover.deck p, by
      rw [rankStabilization_deck, h, VectorBundleOrientationCover.deck_deck]⟩

end RankStabilization

/-! ### 2. Oriented orthogonal complement bundle and total-space embeddings -/

section OrientedBundles

variable {r : ℕ+} {N : ℕ}

/-- The orthogonal complement of the oriented tautological bundle, pulled back from
`TauCeti.finiteGrassmannian.TautologicalOrthogonal` along orientation forgetting `forget`. -/
abbrev TautologicalOrthogonal (r : ℕ+) (N : ℕ) : finiteOrientedGrassmannian r N → Type :=
  (forget : finiteOrientedGrassmannian r N → finiteGrassmannian ℝ r N) *ᵖ
    (finiteGrassmannian.TautologicalOrthogonal ℝ r N)

private theorem isEmbedding_totalSpace_pullback_range (F' : Type*)
    (P : finiteGrassmannian ℝ r N → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    IsEmbedding fun v :
        TotalSpace F' ((forget : finiteOrientedGrassmannian r N → finiteGrassmannian ℝ r N) *ᵖ
          fun V ↦ (P V).range) ↦ (v.proj, v.snd.val) := by
  have hpull := inducing_pullbackTotalSpaceEmbedding F' (fun V ↦ (P V).range)
    (forget : finiteOrientedGrassmannian r N → finiteGrassmannian ℝ r N)
  have hcomp : IsInducing fun v :
      TotalSpace F' ((forget : finiteOrientedGrassmannian r N → finiteGrassmannian ℝ r N) *ᵖ
        fun V ↦ (P V).range) ↦ (v.proj, (v.proj.proj, v.snd.val)) :=
    (IsInducing.id.prodMap (isEmbedding_totalSpace_range F' P).isInducing).comp hpull
  refine ⟨?_, fun ⟨p, u⟩ ⟨q, w⟩ h ↦ ?_⟩
  · have hproj : IsInducing fun x : finiteOrientedGrassmannian r N × EuclideanSpace ℝ (Fin N) ↦
        (x.1, (x.1.proj, x.2)) :=
      IsInducing.of_comp
        (g := fun y : finiteOrientedGrassmannian r N ×
            (finiteGrassmannian ℝ r N × EuclideanSpace ℝ (Fin N)) ↦ (y.1, y.2.2))
        (continuous_fst.prodMk ((forget.continuous.comp continuous_fst).prodMk continuous_snd))
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
        IsInducing.id
    exact hproj.of_comp_iff.1 hcomp
  · obtain rfl : p = q := congrArg Prod.fst h
    exact congrArg (TotalSpace.mk p) (Subtype.ext (congrArg Prod.snd h))

/-- The total space of `Tautological r N` embeds as a subspace of
`finiteOrientedGrassmannian r N × EuclideanSpace ℝ (Fin N)`. -/
theorem isEmbedding_totalSpace_tautological :
    IsEmbedding fun v : TotalSpace (Fin r → ℝ) (Tautological r N) ↦ (v.proj, v.snd.val) :=
  isEmbedding_totalSpace_pullback_range (Fin r → ℝ) fun V ↦ V.toEuclidean.starProjection

/-- The total space of `TautologicalOrthogonal r N` embeds as a subspace of
`finiteOrientedGrassmannian r N × EuclideanSpace ℝ (Fin N)`. -/
theorem isEmbedding_totalSpace_tautologicalOrthogonal :
    IsEmbedding fun v : TotalSpace (Fin (N - r) → ℝ) (TautologicalOrthogonal r N) ↦
      (v.proj, v.snd.val) :=
  isEmbedding_totalSpace_pullback_range (Fin (N - r) → ℝ) fun V ↦ 1 - V.toEuclidean.starProjection

/-- The total space of `Tautological r N` is Hausdorff. -/
instance instT2SpaceTotalSpaceTautological :
    T2Space (TotalSpace (Fin r → ℝ) (Tautological r N)) :=
  isEmbedding_totalSpace_tautological.t2Space

/-- The total space of `TautologicalOrthogonal r N` is Hausdorff. -/
instance instT2SpaceTotalSpaceTautologicalOrthogonal :
    T2Space (TotalSpace (Fin (N - r) → ℝ) (TautologicalOrthogonal r N)) :=
  isEmbedding_totalSpace_tautologicalOrthogonal.t2Space

/-- The fibre norm on the oriented tautological bundle is continuous on the total space. -/
@[fun_prop]
theorem continuous_norm_tautological :
    Continuous fun v : TotalSpace (Fin r → ℝ) (Tautological r N) ↦ ‖v.snd‖ :=
  (continuous_snd.comp isEmbedding_totalSpace_tautological.continuous).norm

/-- The fibre norm on the oriented orthogonal complement bundle is continuous on the total space.
-/
@[fun_prop]
theorem continuous_norm_tautologicalOrthogonal :
    Continuous fun v : TotalSpace (Fin (N - r) → ℝ) (TautologicalOrthogonal r N) ↦ ‖v.snd‖ :=
  (continuous_snd.comp isEmbedding_totalSpace_tautologicalOrthogonal.continuous).norm

end OrientedBundles

/-! ### 3. Partial flag space `W_{r,1}^N` and dual sphere-bundle identifications -/

section PartialFlag

variable {r : ℕ+} {N : ℕ}

/-- The partial flag space `W_{r,1}^N = {(P, v) ∈ G̃_{N,r} × S^{N-1} | v ⊥ P}` consisting of an
oriented `r`-plane in `ℝ^N` together with a unit vector orthogonal to it. -/
abbrev PartialFlagSpace (r : ℕ+) (N : ℕ) : Type :=
  {x : finiteOrientedGrassmannian r N × sphere (0 : EuclideanSpace ℝ (Fin N)) 1 //
    x.2.val ∈ x.1.proj.toEuclideanᗮ}

/-- The defining locus of `PartialFlagSpace r N` inside `G̃_{N,r} × S^{N-1}` is closed. -/
theorem isClosed_partialFlagSet :
    IsClosed {x : finiteOrientedGrassmannian r N × sphere (0 : EuclideanSpace ℝ (Fin N)) 1 |
      x.2.val ∈ x.1.proj.toEuclideanᗮ} := by
  have heq : {x : finiteOrientedGrassmannian r N × sphere (0 : EuclideanSpace ℝ (Fin N)) 1 |
        x.2.val ∈ x.1.proj.toEuclideanᗮ} =
      {x | x.1.proj.toEuclidean.starProjection x.2.val = 0} := by
    ext x; simp only [mem_ofPred_eq, Submodule.starProjection_apply_eq_zero_iff]
  rw [heq]
  exact isClosed_eq
    ((finiteGrassmannian.continuous_starProjection_toEuclidean.comp
      (forget.continuous.comp continuous_fst)).clm_apply
      (continuous_subtypeVal.comp continuous_snd))
    continuous_const

/-- `PartialFlagSpace r N` is compact, being a closed subspace of `G̃_{N,r} × S^{N-1}`. -/
instance instCompactSpacePartialFlagSpace : CompactSpace (PartialFlagSpace r N) :=
  isCompact_iff_compactSpace.1 isClosed_partialFlagSet.isCompact

/-- First canonical projection `p₁ : W_{r,1}^N → G̃_{N,r}`, forgetting the orthogonal unit vector.
-/
def partialFlagFst : C(PartialFlagSpace r N, finiteOrientedGrassmannian r N) :=
  ⟨fun x ↦ x.val.1, continuous_fst.comp continuous_subtypeVal⟩

@[simp]
theorem partialFlagFst_apply (x : PartialFlagSpace r N) : partialFlagFst x = x.val.1 := rfl

variable (r N) in
/-- Homeomorphism identifying `PartialFlagSpace r N` with the unit sphere bundle `S(γ̃_{N,r}^⊥)` of
the oriented orthogonal complement bundle, commuting with `partialFlagFst`. -/
def partialFlagEquivOrthogonalSphere :
    PartialFlagSpace r N ≃ₜ
      sphereBundle (Fin (N - r) → ℝ) (TautologicalOrthogonal r N) where
  toFun x :=
    ⟨TotalSpace.mk' (Fin (N - r) → ℝ) x.val.1
      ⟨x.val.2.val,
        (finiteGrassmannian.range_one_sub_starProjection_toEuclidean x.val.1.proj).symm ▸
          x.property⟩,
      mem_sphereBundle.2 (mem_sphere_zero_iff_norm.1 x.val.2.property)⟩
  invFun y :=
    ⟨(y.val.proj, ⟨y.val.snd.val, mem_sphere_zero_iff_norm.2 (mem_sphereBundle.1 y.property)⟩),
      (finiteGrassmannian.range_one_sub_starProjection_toEuclidean y.val.proj.proj) ▸
        y.val.snd.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    Continuous.subtype_mk
      (isEmbedding_totalSpace_tautologicalOrthogonal.continuous_iff.2 <|
        (continuous_fst.comp continuous_subtypeVal).prodMk
          (continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal)))
      _
  continuous_invFun := by
    have hemb := isEmbedding_totalSpace_tautologicalOrthogonal.continuous.comp
      (continuous_subtypeVal : Continuous fun y :
        sphereBundle (Fin (N - r) → ℝ) (TautologicalOrthogonal r N) ↦ y.val)
    exact Continuous.subtype_mk
      ((continuous_fst.comp hemb).prodMk (Continuous.subtype_mk (continuous_snd.comp hemb) _)) _

@[simp]
theorem proj_partialFlagEquivOrthogonalSphere (x : PartialFlagSpace r N) :
    (partialFlagEquivOrthogonalSphere r N x).val.proj = partialFlagFst x := rfl

@[simp]
theorem coe_snd_partialFlagEquivOrthogonalSphere (x : PartialFlagSpace r N) :
    (partialFlagEquivOrthogonalSphere r N x).val.snd.val = x.val.2.val := rfl

@[simp]
theorem fst_partialFlagEquivOrthogonalSphere_symm
    (y : sphereBundle (Fin (N - r) → ℝ) (TautologicalOrthogonal r N)) :
    ((partialFlagEquivOrthogonalSphere r N).symm y).val.1 = y.val.proj := rfl

theorem partialFlagFst_partialFlagEquivOrthogonalSphere_symm
    (y : sphereBundle (Fin (N - r) → ℝ) (TautologicalOrthogonal r N)) :
    partialFlagFst ((partialFlagEquivOrthogonalSphere r N).symm y) = y.val.proj := rfl

@[simp]
theorem coe_snd_partialFlagEquivOrthogonalSphere_symm
    (y : sphereBundle (Fin (N - r) → ℝ) (TautologicalOrthogonal r N)) :
    ((partialFlagEquivOrthogonalSphere r N).symm y).val.2.val = y.val.snd.val := rfl

/-! #### Oriented span map `sp : W_{r,1}^N → G̃_{N,r+1}` -/

private theorem toEuclidean_of_map_ofLp {k : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (hW : finrank ℝ (W.map (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).toLinearMap) = k) :
    finiteGrassmannian.toEuclidean
      (⟨W.map (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).toLinearMap, hW⟩ :
        finiteGrassmannian ℝ k N) = W := by
  ext x
  rw [finiteGrassmannian.mem_toEuclidean]
  change WithLp.ofLp x ∈ W.map (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).toLinearMap ↔ x ∈ W
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ ((WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).injective hyx) ▸ hy,
    fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- Any subspace `V` and the line spanned by a vector `v ∈ Vᗮ` are disjoint. -/
theorem disjoint_span_singleton_of_mem_orthogonal
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))} {v : EuclideanSpace ℝ (Fin N)}
    (hv : v ∈ Vᗮ) : Disjoint V (Submodule.span ℝ {v}) := by
  rw [Submodule.disjoint_def]
  intro w hw hws
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hws
  have hinner : ⟪c • v, v⟫_ℝ = 0 := (Submodule.mem_orthogonal V v).1 hv (c • v) hw
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at hinner
  rcases mul_eq_zero.1 hinner with hc | hv0
  · simp [hc]
  · simp [norm_eq_zero.1 (sq_eq_zero_iff.1 hv0)]

/-- Dimension of `V ⊕ ℝ v` for an `r`-plane `V` and an orthogonal unit vector `v`. -/
theorem spanSubspace_dim (V : finiteGrassmannian ℝ r N)
    (v : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (hv : v.val ∈ V.toEuclideanᗮ) :
    finrank ℝ ((V.toEuclidean ⊔ Submodule.span ℝ {v.val}).map
      (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).toLinearMap) = ((r + 1 : ℕ+) : ℕ) := by
  have hvne : v.val ≠ 0 := norm_ne_zero_iff.1 (by simp [mem_sphere_zero_iff_norm.1 v.property])
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq V.toEuclidean (Submodule.span ℝ {v.val})
  rw [(disjoint_span_singleton_of_mem_orthogonal hv).eq_bot, finrank_bot, add_zero,
    finiteGrassmannian.finrank_toEuclidean, finrank_span_singleton hvne] at hsum
  rw [(WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).finrank_map_eq, hsum]
  rfl

/-- Unoriented `(r + 1)`-plane `V ⊕ ℝ v` spanned by `V` and an orthogonal unit vector `v`. -/
def spanSubspace (V : finiteGrassmannian ℝ r N) (v : sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    (hv : v.val ∈ V.toEuclideanᗮ) : finiteGrassmannian ℝ ((r + 1 : ℕ+) : ℕ) N :=
  ⟨(V.toEuclidean ⊔ Submodule.span ℝ {v.val}).map (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).toLinearMap,
    spanSubspace_dim V v hv⟩

@[simp]
theorem toEuclidean_spanSubspace (V : finiteGrassmannian ℝ r N)
    (v : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (hv : v.val ∈ V.toEuclideanᗮ) :
    (spanSubspace V v hv).toEuclidean = V.toEuclidean ⊔ Submodule.span ℝ {v.val} :=
  toEuclidean_of_map_ofLp _ (spanSubspace_dim V v hv)

/-- Fibrewise linear equivalence `(γ_V × ℝ) ≃ₗ[ℝ] γ_{V ⊕ ℝ v}` sending `(w, t) ↦ w + t • v`. -/
def spanLinearEquiv (V : finiteGrassmannian ℝ r N)
    (v : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (hv : v.val ∈ V.toEuclideanᗮ) :
    (finiteGrassmannian.Tautological ℝ r N V × ℝ) ≃ₗ[ℝ]
      finiteGrassmannian.Tautological ℝ ((r + 1 : ℕ+) : ℕ) N (spanSubspace V v hv) :=
  LinearEquiv.ofBijective
    ({ toFun := fun wt : finiteGrassmannian.Tautological ℝ r N V × ℝ ↦
        ⟨wt.1.val + wt.2 • v.val, by
          rw [Submodule.range_starProjection, toEuclidean_spanSubspace]
          exact Submodule.add_mem _
            (Submodule.mem_sup_left
              ((SetLike.ext_iff.1
                (Submodule.range_starProjection V.toEuclidean) wt.1.val).1 wt.1.property))
            (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))⟩
       map_add' := fun x y ↦ Subtype.ext <| by
         change (x.1.val + y.1.val) + (x.2 + y.2) • v.val =
           (x.1.val + x.2 • v.val) + (y.1.val + y.2 • v.val)
         rw [add_smul]; abel
       map_smul' := fun c x ↦ Subtype.ext <| by
         change c • x.1.val + (c * x.2) • v.val = c • (x.1.val + x.2 • v.val)
         rw [smul_add, smul_smul] } :
      (finiteGrassmannian.Tautological ℝ r N V × ℝ) →ₗ[ℝ]
        finiteGrassmannian.Tautological ℝ ((r + 1 : ℕ+) : ℕ) N (spanSubspace V v hv))
    ⟨fun x y hxy ↦ by
      have hsub : (x.1.val - y.1.val) + (x.2 - y.2) • v.val = 0 := by
        have h : x.1.val + x.2 • v.val = y.1.val + y.2 • v.val := congrArg Subtype.val hxy
        calc (x.1.val - y.1.val) + (x.2 - y.2) • v.val
            = (x.1.val + x.2 • v.val) - (y.1.val + y.2 • v.val) := by rw [sub_smul]; abel
          _ = 0 := sub_eq_zero.2 h
      have hzero : x.1.val - y.1.val = 0 := Submodule.disjoint_def.1
        (disjoint_span_singleton_of_mem_orthogonal hv) _
        (Submodule.sub_mem _
          ((SetLike.ext_iff.1
            (Submodule.range_starProjection V.toEuclidean) x.1.val).1 x.1.property)
          ((SetLike.ext_iff.1
            (Submodule.range_starProjection V.toEuclidean) y.1.val).1 y.1.property))
        (by rw [eq_neg_of_add_eq_zero_left hsub, ← neg_smul]
            exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      rw [hzero, zero_add] at hsub
      have hvne : v.val ≠ 0 := norm_ne_zero_iff.1 (by simp [mem_sphere_zero_iff_norm.1 v.property])
      exact Prod.ext (Subtype.ext (sub_eq_zero.1 hzero))
        (sub_eq_zero.1 ((smul_eq_zero.1 hsub).resolve_right hvne)),
    fun ⟨u, hu⟩ ↦ by
      rw [Submodule.range_starProjection, toEuclidean_spanSubspace, Submodule.mem_sup] at hu
      obtain ⟨w, hw, z, hz, rfl⟩ := hu; obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hz
      exact ⟨(⟨w, (SetLike.ext_iff.1 (Submodule.range_starProjection V.toEuclidean) w).2 hw⟩, t),
        Subtype.ext rfl⟩⟩

@[simp]
theorem coe_spanLinearEquiv_apply (V : finiteGrassmannian ℝ r N)
    (v : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (hv : v.val ∈ V.toEuclideanᗮ)
    (w : finiteGrassmannian.Tautological ℝ r N V) (t : ℝ) :
    (spanLinearEquiv V v hv (w, t) : EuclideanSpace ℝ (Fin N)) = w.val + t • v.val :=
  rfl

/-- Underlying function of the oriented span map `sp : W_{r,1}^N → G̃_{N,r+1}` sending `(P, v)` to
the oriented `(r + 1)`-plane `P ⊕ ℝ v` oriented by an oriented basis of `P` followed by `v`. -/
def partialFlagSpanFun (x : PartialFlagSpace r N) : finiteOrientedGrassmannian (r + 1) N :=
  ⟨spanSubspace x.val.1.proj x.val.2 x.property,
    Orientation.map (Fin ((r : ℕ) + 1)) (spanLinearEquiv x.val.1.proj x.val.2 x.property) <|
      Orientation.prod x.val.1.orientation (Module.Basis.singleton (Fin 1) ℝ).orientation
        (finrank_tautological_fiber x.val.1.proj) (Module.finrank_self ℝ)⟩

private abbrev FrameFlag (r : ℕ+) (N : ℕ) : Type :=
  {y : finiteOrthonormalFrame ℝ r N × sphere (0 : EuclideanSpace ℝ (Fin N)) 1 //
    ∀ i : Fin r, ⟪(WithLp.toLp 2 (y.1.val i) : EuclideanSpace ℝ (Fin N)), y.2.val⟫_ℝ = 0}

private theorem isClosed_frameFlagSet :
    IsClosed {y : finiteOrthonormalFrame ℝ r N × sphere (0 : EuclideanSpace ℝ (Fin N)) 1 |
      ∀ i : Fin r, ⟪(WithLp.toLp 2 (y.1.val i) : EuclideanSpace ℝ (Fin N)), y.2.val⟫_ℝ = 0} := by
  rw [show {y : finiteOrthonormalFrame ℝ r N × sphere (0 : EuclideanSpace ℝ (Fin N)) 1 |
        ∀ i : Fin r, ⟪(WithLp.toLp 2 (y.1.val i) : EuclideanSpace ℝ (Fin N)), y.2.val⟫_ℝ = 0} =
      ⋂ i : Fin r, {y | ⟪(WithLp.toLp 2 (y.1.val i) : EuclideanSpace ℝ (Fin N)), y.2.val⟫_ℝ = 0} by
    ext y; simp]
  exact isClosed_iInter fun i ↦ isClosed_eq
    (Continuous.inner ((PiLp.continuous_toLp 2 _).comp ((continuous_apply i).comp
      (continuous_subtypeVal.comp continuous_fst))) (continuous_subtypeVal.comp continuous_snd))
    continuous_const

private instance instCompactSpaceFrameFlag : CompactSpace (FrameFlag r N) :=
  isCompact_iff_compactSpace.1 isClosed_frameFlagSet.isCompact

private theorem mem_orthogonal_orientedFrameSpan (f : finiteOrthonormalFrame ℝ r N)
    (v : EuclideanSpace ℝ (Fin N))
    (h : ∀ i : Fin r, ⟪(WithLp.toLp 2 (f.val i) : EuclideanSpace ℝ (Fin N)), v⟫_ℝ = 0) :
    v ∈ (orientedFrameSpan f.toFullRankFrame).proj.toEuclideanᗮ := by
  rw [proj_orientedFrameSpan, finiteGrassmannian.toEuclidean_frameSpan, Submodule.mem_orthogonal]
  intro u hu
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
    (fun c a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hu
  rintro _ ⟨i, rfl⟩
  simpa only [finiteOrthonormalFrame.coe_toFullRankFrame] using h i

private def frameFlagToPartialFlag (y : FrameFlag r N) : PartialFlagSpace r N :=
  ⟨(orientedFrameSpan y.val.1.toFullRankFrame, y.val.2),
    mem_orthogonal_orientedFrameSpan y.val.1 y.val.2.val y.property⟩

private theorem isQuotientMap_frameFlagToPartialFlag :
    IsQuotientMap (frameFlagToPartialFlag : FrameFlag r N → PartialFlagSpace r N) := by
  refine IsQuotientMap.of_surjective_continuous (fun x ↦ ?_) <| Continuous.subtype_mk
    (((continuous_orientedFrameSpan.comp (finiteOrthonormalFrame.continuous_toFullRankFrame.comp
      (continuous_fst.comp continuous_subtypeVal)))).prodMk
      (continuous_snd.comp continuous_subtypeVal)) _
  obtain ⟨f, hf⟩ := surjective_orientedFrameSpan_toFullRankFrame x.val.1
  refine ⟨⟨(f, x.val.2), fun i ↦ (Submodule.mem_orthogonal _ _).1 x.property _ ?_⟩,
    Subtype.ext (Prod.ext hf rfl)⟩
  rw [← hf, proj_orientedFrameSpan, finiteGrassmannian.toEuclidean_frameSpan]
  exact Submodule.subset_span ⟨i, by simp⟩

private def frameFlagSnocVec (y : FrameFlag r N) (i : Fin ((r + 1 : ℕ+) : ℕ)) : Fin N → ℝ :=
  Fin.snoc (α := fun _ : Fin ((r : ℕ) + 1) ↦ Fin N → ℝ) y.val.1.val (WithLp.ofLp y.val.2.val) i

private def frameFlagSnoc (y : FrameFlag r N) : finiteFullRankFrame ℝ ((r + 1 : ℕ+) : ℕ) N :=
  have hortho : Orthonormal ℝ fun i : Fin ((r : ℕ) + 1) ↦
      (WithLp.toLp 2 (frameFlagSnocVec y i) : EuclideanSpace ℝ (Fin N)) := by
    rw [orthonormal_iff_ite]; intro i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp [frameFlagSnocVec, mem_sphere_zero_iff_norm.1 y.val.2.property]
    · simp only [frameFlagSnocVec, Fin.snoc_last, Fin.snoc_castSucc, WithLp.toLp_ofLp,
        (Fin.castSucc_ne_last j').symm, ↓reduceIte]; rw [real_inner_comm]; exact y.property j'
    · simp only [frameFlagSnocVec, Fin.snoc_castSucc, Fin.snoc_last, WithLp.toLp_ofLp,
        Fin.castSucc_ne_last i', ↓reduceIte]; exact y.property i'
    · simp only [frameFlagSnocVec, Fin.snoc_castSucc, Fin.castSucc_inj]
      exact orthonormal_iff_ite.1 y.val.1.property i' j'
  ⟨frameFlagSnocVec y, hortho.linearIndependent.map'
    (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).toLinearMap (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).ker⟩

private theorem frameFlagSnoc_last (y : FrameFlag r N) :
    (frameFlagSnoc y).val (Fin.last (r : ℕ)) = WithLp.ofLp y.val.2.val :=
  Fin.snoc_last (α := fun _ : Fin ((r : ℕ) + 1) ↦ Fin N → ℝ) (WithLp.ofLp y.val.2.val) y.val.1.val

private theorem frameFlagSnoc_castSucc (y : FrameFlag r N) (j : Fin (r : ℕ)) :
    (frameFlagSnoc y).val j.castSucc = y.val.1.toFullRankFrame.val j :=
  (Fin.snoc_castSucc (α := fun _ : Fin ((r : ℕ) + 1) ↦ Fin N → ℝ)
    (WithLp.ofLp y.val.2.val) y.val.1.val j).trans
    (congrFun (finiteOrthonormalFrame.coe_toFullRankFrame y.val.1) j).symm

private theorem continuous_frameFlagSnoc :
    Continuous (frameFlagSnoc : FrameFlag r N → finiteFullRankFrame ℝ ((r + 1 : ℕ+) : ℕ) N) := by
  refine Continuous.subtype_mk (continuous_pi fun i : Fin ((r : ℕ) + 1) ↦ ?_) _
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [show (fun y : FrameFlag r N ↦ frameFlagSnocVec y (Fin.last (r : ℕ))) =
        fun y ↦ WithLp.ofLp y.val.2.val from funext fun y ↦ Fin.snoc_last _ _]
    exact (PiLp.continuous_ofLp 2 (fun _ : Fin N ↦ ℝ)).comp
      (continuous_subtypeVal.comp (continuous_snd.comp
        (continuous_subtypeVal : Continuous fun y : FrameFlag r N ↦ y.val)))
  · rw [show (fun y : FrameFlag r N ↦ frameFlagSnocVec y j.castSucc) =
        fun y ↦ y.val.1.val j from funext fun y ↦ Fin.snoc_castSucc _ _ j]
    exact (continuous_apply j).comp (continuous_subtypeVal.comp
      (continuous_fst.comp (continuous_subtypeVal : Continuous fun y : FrameFlag r N ↦ y.val)))

private theorem partialFlagSpanFun_frameFlagToPartialFlag (y : FrameFlag r N) :
    partialFlagSpanFun (frameFlagToPartialFlag y) =
      orientedFrameSpan (r := r + 1) (frameFlagSnoc y) := by
  have hyorth : y.val.2.val ∈ (orientedFrameSpan y.val.1.toFullRankFrame).proj.toEuclideanᗮ :=
    (frameFlagToPartialFlag y).property
  have hyorth' : y.val.2.val ∈
    (finiteGrassmannian.frameSpan y.val.1.toFullRankFrame).toEuclideanᗮ := by
    simpa only [proj_orientedFrameSpan] using hyorth
  have hproj' : finiteGrassmannian.frameSpan (frameFlagSnoc y) =
      spanSubspace (finiteGrassmannian.frameSpan y.val.1.toFullRankFrame) y.val.2 hyorth' := by
    apply finiteGrassmannian.toEuclidean_injective
    rw [toEuclidean_spanSubspace, finiteGrassmannian.toEuclidean_frameSpan,
      finiteGrassmannian.toEuclidean_frameSpan]
    refine le_antisymm (Submodule.span_le.2 ?_)
      (sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_))
    · rintro _ ⟨i, rfl⟩
      refine Fin.lastCases ?_ (fun j ↦ ?_) (i : Fin ((r : ℕ) + 1))
      · exact Submodule.mem_sup_right (Submodule.subset_span <|
          (congrArg (WithLp.toLp 2) (frameFlagSnoc_last y)).trans (WithLp.toLp_ofLp 2 y.val.2.val))
      · exact Submodule.mem_sup_left (Submodule.subset_span
          ⟨j, congrArg (WithLp.toLp 2) (frameFlagSnoc_castSucc y j).symm⟩)
    · rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span
        ⟨j.castSucc, congrArg (WithLp.toLp 2) (frameFlagSnoc_castSucc y j)⟩
    · rintro _ rfl
      exact Submodule.subset_span ⟨Fin.last (r : ℕ),
        (congrArg (WithLp.toLp 2) (frameFlagSnoc_last y)).trans (WithLp.toLp_ofLp 2 y.val.2.val)⟩
  have hmk₁ := orientedFrameSpan_eq_mk y.val.1.toFullRankFrame rfl
  have hmk₂ := orientedFrameSpan_eq_mk (r := r + 1) (frameFlagSnoc y) hproj'
  have hy' : frameFlagToPartialFlag y =
      ⟨(⟨finiteGrassmannian.frameSpan y.val.1.toFullRankFrame,
        (finiteGrassmannian.frameBasis y.val.1.toFullRankFrame rfl).orientation⟩, y.val.2),
          hyorth'⟩ :=
    Subtype.ext (Prod.ext hmk₁ rfl)
  rw [hy', hmk₂, partialFlagSpanFun]; dsimp only
  refine congrArg (VectorBundleOrientationCover.mk _) ?_
  rw [Orientation.prod_basis_orientation, ← Module.Basis.orientation_map]; congr 1
  refine Module.Basis.eq_of_apply_eq fun k : Fin ((r : ℕ) + 1) ↦ ?_; ext1
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · have hlast : finSumFinEquiv.symm (Fin.last (r : ℕ)) = Sum.inr 0 := by
      rw [show Fin.last (r : ℕ) = Fin.natAdd (r : ℕ) (0 : Fin 1) by ext; simp,
        finSumFinEquiv_symm_apply_natAdd]
    have hfb := finiteGrassmannian.coe_frameBasis_apply (frameFlagSnoc y) hproj' (Fin.last (r : ℕ))
    simp only [Module.Basis.map_apply, Module.Basis.reindex_apply, hlast, Module.Basis.prod_apply,
      Sum.elim_inr, Function.comp_apply, LinearMap.coe_inr, Module.Basis.singleton_apply,
      coe_spanLinearEquiv_apply, ZeroMemClass.coe_zero, zero_add, one_smul]
    exact (hfb.trans (by rw [frameFlagSnoc_last y, WithLp.toLp_ofLp])).symm
  · have hcast : finSumFinEquiv.symm i.castSucc = Sum.inl i := by
      rw [show i.castSucc = Fin.castAdd 1 i by ext; rfl, finSumFinEquiv_symm_apply_castAdd]
    have hfb := finiteGrassmannian.coe_frameBasis_apply (frameFlagSnoc y) hproj' i.castSucc
    simp only [Module.Basis.map_apply, Module.Basis.reindex_apply, hcast, Module.Basis.prod_apply,
      Sum.elim_inl, Function.comp_apply, LinearMap.coe_inl, coe_spanLinearEquiv_apply, zero_smul,
      add_zero, finiteGrassmannian.coe_frameBasis_apply]
    exact (hfb.trans (congrArg (WithLp.toLp 2) (frameFlagSnoc_castSucc y i))).symm

/-- Continuity of the oriented span map `W_{r,1}^N → G̃_{N,r+1}`. -/
@[fun_prop]
theorem continuous_partialFlagSpanFun :
    Continuous (partialFlagSpanFun : PartialFlagSpace r N → finiteOrientedGrassmannian (r + 1) N) :=
  isQuotientMap_frameFlagToPartialFlag.continuous_iff.2 <|
    ((continuous_orientedFrameSpan (r := r + 1) (N := N)).comp continuous_frameFlagSnoc).congr
      fun y ↦ (partialFlagSpanFun_frameFlagToPartialFlag y).symm

/-- Second canonical projection `sp : W_{r,1}^N → G̃_{N,r+1}` sending `(P, v)` to the oriented
`(r + 1)`-plane `P ⊕ ℝ v` oriented by an oriented basis of `P` followed by `v`. -/
def partialFlagSpan : C(PartialFlagSpace r N, finiteOrientedGrassmannian (r + 1) N) :=
  ⟨partialFlagSpanFun, continuous_partialFlagSpanFun⟩

theorem partialFlagSpan_apply (x : PartialFlagSpace r N) :
    partialFlagSpan x = partialFlagSpanFun x :=
  rfl

/-- The underlying Euclidean subspace of `partialFlagSpan x` is `P ⊔ ℝ ∙ v`. -/
@[simp]
theorem toEuclidean_proj_partialFlagSpan (x : PartialFlagSpace r N) :
    (partialFlagSpan x).proj.toEuclidean =
      x.val.1.proj.toEuclidean ⊔ Submodule.span ℝ {x.val.2.val} :=
  toEuclidean_spanSubspace x.val.1.proj x.val.2 x.property

/-- The orthogonal unit vector `v` lies in the spanned `(r + 1)`-plane `partialFlagSpan (P, v)`. -/
theorem mem_toEuclidean_partialFlagSpan_snd (x : PartialFlagSpace r N) :
    x.val.2.val ∈ (partialFlagSpan x).proj.toEuclidean := by
  rw [toEuclidean_proj_partialFlagSpan]
  exact Submodule.mem_sup_right (Submodule.subset_span rfl)

/-- Reversing the orientation of the `r`-plane `P` reverses the orientation of `sp(P, v)`. -/
theorem partialFlagSpan_deck (p : finiteOrientedGrassmannian r N)
    (v : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (hv : v.val ∈ p.proj.toEuclideanᗮ) :
    partialFlagSpan ⟨(VectorBundleOrientationCover.deck p, v),
        VectorBundleOrientationCover.proj_deck p ▸ hv⟩ =
      VectorBundleOrientationCover.deck (partialFlagSpan ⟨(p, v), hv⟩) := by
  rcases p with ⟨V, o⟩
  have h1 : (⟨(VectorBundleOrientationCover.deck (⟨V, o⟩ : finiteOrientedGrassmannian r N), v),
      VectorBundleOrientationCover.proj_deck (⟨V, o⟩ : finiteOrientedGrassmannian r N) ▸ hv⟩ :
      PartialFlagSpace r N) = ⟨(⟨V, -o⟩, v), hv⟩ :=
    Subtype.ext (Prod.ext
      (VectorBundleOrientationCover.deck_apply (⟨V, o⟩ : finiteOrientedGrassmannian r N)) rfl)
  rw [h1, VectorBundleOrientationCover.deck_apply]
  change VectorBundleOrientationCover.mk (spanSubspace V v hv) _ =
    VectorBundleOrientationCover.mk (spanSubspace V v hv) _
  exact congrArg (VectorBundleOrientationCover.mk (spanSubspace V v hv))
    (by rw [Orientation.prod_neg_left, Orientation.map_neg]; rfl)

/-- Negating the orthogonal unit vector `v` reverses the orientation of `sp(P, v)`. -/
theorem partialFlagSpan_neg (p : finiteOrientedGrassmannian r N)
    (v : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (hv : v.val ∈ p.proj.toEuclideanᗮ) :
    partialFlagSpan ⟨(p, ⟨-v.val, by simp [mem_sphere_zero_iff_norm.1 v.property]⟩),
        Submodule.neg_mem _ hv⟩ =
      VectorBundleOrientationCover.deck (partialFlagSpan ⟨(p, v), hv⟩) := by
  obtain ⟨y, hy⟩ := isQuotientMap_frameFlagToPartialFlag.surjective ⟨(p, v), hv⟩
  have hp : orientedFrameSpan y.val.1.toFullRankFrame = p :=
    congrArg (fun z : PartialFlagSpace r N ↦ z.val.1) hy
  have hv' : y.val.2.val = v.val := congrArg (fun z : PartialFlagSpace r N ↦ z.val.2.val) hy
  let vneg : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 :=
    ⟨-y.val.2.val, by simp [mem_sphere_zero_iff_norm.1 y.val.2.property]⟩
  let yneg : FrameFlag r N := ⟨(y.val.1, vneg), fun i ↦ by
    simp only [vneg, inner_neg_right, y.property i, neg_zero]⟩
  have hyneg : frameFlagToPartialFlag yneg =
      ⟨(p, ⟨-v.val, by simp [mem_sphere_zero_iff_norm.1 v.property]⟩), Submodule.neg_mem _ hv⟩ :=
    Subtype.ext (Prod.ext hp (Subtype.ext (congrArg Neg.neg hv')))
  rw [← hy, ← hyneg, partialFlagSpan_apply, partialFlagSpan_apply,
    partialFlagSpanFun_frameFlagToPartialFlag y, partialFlagSpanFun_frameFlagToPartialFlag yneg]
  let lastIdx : Fin ((r + 1 : ℕ+) : ℕ) := ⟨(r : ℕ), Nat.lt_succ_self (r : ℕ)⟩
  let d : Fin ((r + 1 : ℕ+) : ℕ) → ℝ := fun i ↦ if i = lastIdx then -1 else 1
  have hd_last : d lastIdx = -1 := ite_eq_left rfl
  have hd_ne : ∀ {i}, i ≠ lastIdx → d i = 1 := fun hi ↦ ite_eq_right hi
  have hdiag : Matrix.diagonal d * Matrix.diagonal d = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
    by_cases hi : i = lastIdx
    · rw [hi, hd_last]; norm_num
    · rw [hd_ne hi]; norm_num
  let A : GL (Fin ((r + 1 : ℕ+) : ℕ)) ℝ := ⟨Matrix.diagonal d, Matrix.diagonal d, hdiag, hdiag⟩
  have hdet : (A : Matrix (Fin ((r + 1 : ℕ+) : ℕ)) (Fin ((r + 1 : ℕ+) : ℕ)) ℝ).det < 0 := by
    change (Matrix.diagonal d).det < 0
    rw [Matrix.det_diagonal]
    have hprod : ∏ i : Fin ((r + 1 : ℕ+) : ℕ), d i = -1 :=
      (Finset.prod_eq_single lastIdx (fun _ _ hb ↦ hd_ne hb)
        (fun h ↦ absurd (Finset.mem_univ lastIdx) h)).trans hd_last
    linarith
  have hsmul : frameFlagSnoc yneg = A • frameFlagSnoc y := by
    apply Subtype.ext; funext i
    change (frameFlagSnoc yneg).val i =
      ∑ j : Fin ((r + 1 : ℕ+) : ℕ), Matrix.diagonal d i j • (frameFlagSnoc y).val j
    simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    refine Fin.lastCases ?_ (fun j ↦ ?_) (i : Fin ((r : ℕ) + 1))
    · change (frameFlagSnoc yneg).val (Fin.last (r : ℕ)) =
        d lastIdx • (frameFlagSnoc y).val (Fin.last (r : ℕ))
      rw [frameFlagSnoc_last yneg, frameFlagSnoc_last y, hd_last]; simp [yneg, vneg]
    · have hd_j : d j.castSucc = 1 := hd_ne (Fin.castSucc_ne_last j)
      have h1 : (frameFlagSnoc yneg).val j.castSucc = (frameFlagSnoc y).val j.castSucc :=
        (frameFlagSnoc_castSucc yneg j).trans (frameFlagSnoc_castSucc y j).symm
      exact h1.trans <| (one_smul ℝ ((frameFlagSnoc y).val j.castSucc)).symm.trans <|
        congrArg (· • (frameFlagSnoc y).val j.castSucc) hd_j.symm
  rw [hsmul, orientedFrameSpan_smul_of_det_neg hdet]

/-! #### Dual sphere-bundle homeomorphism `W_{r,1}^N ≃ₜ S(γ̃_{N,r+1})` -/

private theorem sup_span_inf_orthogonal_eq {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    {v : EuclideanSpace ℝ (Fin N)} (hv : v ∈ Vᗮ) (hnorm : ‖v‖ = 1) :
    (V ⊔ Submodule.span ℝ {v}) ⊓ (Submodule.span ℝ {v})ᗮ = V := by
  refine le_antisymm (fun u ⟨hu, horth⟩ ↦ ?_) (le_inf le_sup_left fun w hw ↦
    (Submodule.mem_orthogonal _ _).2 fun z hz ↦ by
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hz
      rw [real_inner_smul_left, real_inner_comm, (Submodule.mem_orthogonal _ _).1 hv w hw,
        mul_zero])
  obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.1 hu
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hz
  have h1 : ⟪v, w + t • v⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).1 horth v (Submodule.subset_span rfl)
  have h2 : ⟪v, w⟫_ℝ = 0 := by rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).1 hv w hw
  rw [inner_add_right, h2, zero_add, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm,
    one_pow, mul_one] at h1
  simpa [h1] using hw

private theorem inf_orthogonal_sup_span_eq {U : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    {v : EuclideanSpace ℝ (Fin N)} (hv : v ∈ U) (hnorm : ‖v‖ = 1) :
    (U ⊓ (Submodule.span ℝ {v})ᗮ) ⊔ Submodule.span ℝ {v} = U := by
  refine le_antisymm (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).2 hv))
    fun u hu ↦ ?_
  rw [show u = (u - ⟪v, u⟫_ℝ • v) + ⟪v, u⟫_ℝ • v by abel]
  refine Submodule.add_mem _ (Submodule.mem_sup_left ⟨Submodule.sub_mem _ hu
    (Submodule.smul_mem _ _ hv), (Submodule.mem_orthogonal _ _).2 fun z hz ↦ ?_⟩)
    (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one, sub_self, mul_zero]

/-- Underlying continuous map `W_{r,1}^N → S(γ̃_{N,r+1})` sending `(P, v)` to `⟨sp(P, v), v⟩`. -/
def partialFlagToTautologicalSphere (x : PartialFlagSpace r N) :
    sphereBundle (Fin ((r + 1 : ℕ+) : ℕ) → ℝ) (Tautological (r + 1) N) :=
  ⟨TotalSpace.mk' (Fin ((r + 1 : ℕ+) : ℕ) → ℝ) (partialFlagSpan x)
    ⟨x.val.2.val, (Submodule.range_starProjection (partialFlagSpan x).proj.toEuclidean).symm ▸
      mem_toEuclidean_partialFlagSpan_snd x⟩,
    mem_sphereBundle.2 (mem_sphere_zero_iff_norm.1 x.val.2.property)⟩

/-- Continuity of `partialFlagToTautologicalSphere`. -/
@[fun_prop]
theorem continuous_partialFlagToTautologicalSphere :
    Continuous (partialFlagToTautologicalSphere :
      PartialFlagSpace r N →
        sphereBundle (Fin ((r + 1 : ℕ+) : ℕ) → ℝ) (Tautological (r + 1) N)) :=
  Continuous.subtype_mk
    (isEmbedding_totalSpace_tautological.continuous_iff.2 <|
      partialFlagSpan.continuous.prodMk
        (continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal)))
    _

/-- Bijectivity of `partialFlagToTautologicalSphere`. -/
theorem bijective_partialFlagToTautologicalSphere :
    Function.Bijective (partialFlagToTautologicalSphere :
      PartialFlagSpace r N →
        sphereBundle (Fin ((r + 1 : ℕ+) : ℕ) → ℝ) (Tautological (r + 1) N)) := by
  refine ⟨fun x y hxy ↦ ?_, fun ⟨⟨q, ⟨v, hvmem⟩⟩, hvnorm⟩ ↦ ?_⟩
  · have hv : x.val.2 = y.val.2 := Subtype.ext <|
      congrArg (fun z : sphereBundle (Fin ((r + 1 : ℕ+) : ℕ) → ℝ) (Tautological (r + 1) N) ↦
        z.val.snd.val) hxy
    have hsp : partialFlagSpan x = partialFlagSpan y :=
      congrArg (fun z : sphereBundle (Fin ((r + 1 : ℕ+) : ℕ) → ℝ) (Tautological (r + 1) N) ↦
        z.val.proj) hxy
    have hsub : x.val.1.proj = y.val.1.proj := finiteGrassmannian.toEuclidean_injective <| by
      rw [← sup_span_inf_orthogonal_eq x.property (mem_sphere_zero_iff_norm.1 x.val.2.property),
        ← toEuclidean_proj_partialFlagSpan, hsp, hv, toEuclidean_proj_partialFlagSpan,
        sup_span_inf_orthogonal_eq y.property (mem_sphere_zero_iff_norm.1 y.val.2.property)]
    rcases VectorBundleOrientationCover.eq_or_eq_deck (by simp) hsub with hp | hp
    · exact Subtype.ext (Prod.ext hp hv)
    · rcases x with ⟨⟨p, u⟩, hu⟩; rcases y with ⟨⟨q, v⟩, hv'⟩
      dsimp only at hv hp hsp; subst hv; subst hp
      exact absurd ((partialFlagSpan_deck q u hv').symm.trans hsp)
        (VectorBundleOrientationCover.deck_ne_self (partialFlagSpan ⟨(q, u), hv'⟩))
  · have hvU : v ∈ q.proj.toEuclidean := by
      rwa [← Submodule.range_starProjection q.proj.toEuclidean]
    have hvnorm' : ‖v‖ = 1 := mem_sphereBundle.1 hvnorm
    have hvne : v ≠ 0 := norm_ne_zero_iff.1 (by simp [hvnorm'])
    let P_euc : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
      q.proj.toEuclidean ⊓ (Submodule.span ℝ {v})ᗮ
    have hsup : P_euc ⊔ Submodule.span ℝ {v} = q.proj.toEuclidean :=
      inf_orthogonal_sup_span_eq hvU hvnorm'
    have hdisj : Disjoint P_euc (Submodule.span ℝ {v}) := Submodule.disjoint_def.2 fun w hw hws ↦
      inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 hw.2 w hws)
    have hdim : finrank ℝ P_euc = (r : ℕ) := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq P_euc (Submodule.span ℝ {v})
      rw [hsup, hdisj.eq_bot, finrank_bot, add_zero, finiteGrassmannian.finrank_toEuclidean,
        finrank_span_singleton hvne] at h
      exact Nat.succ.inj h.symm
    have hPdim : finrank ℝ (P_euc.map (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).toLinearMap) =
        (r : ℕ) := by rw [(WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).finrank_map_eq, hdim]
    let P : finiteGrassmannian ℝ r N := ⟨_, hPdim⟩
    have hP_euc : P.toEuclidean = P_euc := toEuclidean_of_map_ofLp P_euc hPdim
    have hv_orth : v ∈ P.toEuclideanᗮ := hP_euc ▸ (Submodule.mem_orthogonal _ _).2 fun w hw ↦ by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).1 hw.2 v (Submodule.subset_span rfl)
    obtain ⟨p₀, hp₀⟩ := VectorBundleOrientationCover.surjective_proj
      (F := Fin r → ℝ) (E := finiteGrassmannian.Tautological ℝ r N) (ι := Fin r) (by simp) P
    let vs : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 := ⟨v, mem_sphere_zero_iff_norm.2 hvnorm'⟩
    have hv_orth₀ : vs.val ∈ p₀.proj.toEuclideanᗮ := by simpa [hp₀] using hv_orth
    have hproj : (partialFlagSpan ⟨(p₀, vs), hv_orth₀⟩).proj = q.proj :=
      finiteGrassmannian.toEuclidean_injective <| by
        rw [toEuclidean_proj_partialFlagSpan, hp₀, hP_euc, hsup]
    rcases VectorBundleOrientationCover.eq_or_eq_deck
        (by rw [Fintype.card_fin, Module.finrank_fin_fun]) hproj with h | h
    · exact ⟨⟨(p₀, vs), hv_orth₀⟩,
        Subtype.ext (isEmbedding_totalSpace_tautological.injective (Prod.ext h rfl))⟩
    · refine ⟨⟨(VectorBundleOrientationCover.deck p₀, vs),
        VectorBundleOrientationCover.proj_deck p₀ ▸ hv_orth₀⟩,
        Subtype.ext (isEmbedding_totalSpace_tautological.injective (Prod.ext ?_ rfl))⟩
      change partialFlagSpan ⟨(VectorBundleOrientationCover.deck p₀, vs),
        VectorBundleOrientationCover.proj_deck p₀ ▸ hv_orth₀⟩ = q
      rw [partialFlagSpan_deck p₀ vs hv_orth₀, h, VectorBundleOrientationCover.deck_deck]

variable (r N) in
/-- Homeomorphism identifying `PartialFlagSpace r N` with the unit sphere bundle `S(γ̃_{N,r+1})`
of the oriented tautological bundle of rank `r + 1`, sending `(P, v)` to `⟨sp(P, v), v⟩` and
commuting with `partialFlagSpan`. -/
def partialFlagEquivTautologicalSphere :
    PartialFlagSpace r N ≃ₜ
      sphereBundle (Fin ((r + 1 : ℕ+) : ℕ) → ℝ) (Tautological (r + 1) N) :=
  continuous_partialFlagToTautologicalSphere.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ bijective_partialFlagToTautologicalSphere)

/-- Projection of `partialFlagEquivTautologicalSphere` agrees with `partialFlagSpan`. -/
theorem proj_partialFlagEquivTautologicalSphere (x : PartialFlagSpace r N) :
    (partialFlagEquivTautologicalSphere r N x).val.proj = partialFlagSpan x := rfl

/-- Fiber vector of `partialFlagEquivTautologicalSphere` agrees with the flag vector. -/
theorem coe_snd_partialFlagEquivTautologicalSphere (x : PartialFlagSpace r N) :
    (partialFlagEquivTautologicalSphere r N x).val.snd.val = x.val.2.val := rfl

/-- Applying `partialFlagSpan` after the inverse of `partialFlagEquivTautologicalSphere` recovers
the base `(r + 1)`-plane. -/
theorem partialFlagSpan_partialFlagEquivTautologicalSphere_symm
    (y : sphereBundle (Fin ((r + 1 : ℕ+) : ℕ) → ℝ) (Tautological (r + 1) N)) :
    partialFlagSpan ((partialFlagEquivTautologicalSphere r N).symm y) = y.val.proj := by
  simpa only [proj_partialFlagEquivTautologicalSphere] using
    congrArg (fun z : sphereBundle (Fin ((r + 1 : ℕ+) : ℕ) → ℝ) (Tautological (r + 1) N) ↦
      z.val.proj) ((partialFlagEquivTautologicalSphere r N).apply_symm_apply y)

/-- Fiber vector of the inverse of `partialFlagEquivTautologicalSphere`. -/
theorem coe_snd_partialFlagEquivTautologicalSphere_symm
    (y : sphereBundle (Fin ((r + 1 : ℕ+) : ℕ) → ℝ) (Tautological (r + 1) N)) :
    ((partialFlagEquivTautologicalSphere r N).symm y).val.2.val = y.val.snd.val := by
  simpa only [coe_snd_partialFlagEquivTautologicalSphere] using
    congrArg (fun z : sphereBundle (Fin ((r + 1 : ℕ+) : ℕ) → ℝ) (Tautological (r + 1) N) ↦
      z.val.snd.val) ((partialFlagEquivTautologicalSphere r N).apply_symm_apply y)

/-- The inverse of `partialFlagEquivTautologicalSphere` recovers the underlying `r`-plane of
`(U, v) ∈ S(γ̃_{N,r+1})` as the orthogonal complement `U ⊓ (ℝ ∙ v)ᗮ`. -/
theorem toEuclidean_proj_partialFlagEquivTautologicalSphere_symm
    (y : sphereBundle (Fin ((r + 1 : ℕ+) : ℕ) → ℝ) (Tautological (r + 1) N)) :
    ((partialFlagEquivTautologicalSphere r N).symm y).val.1.proj.toEuclidean =
      y.val.proj.proj.toEuclidean ⊓ (Submodule.span ℝ {y.val.snd.val})ᗮ := by
  set x := (partialFlagEquivTautologicalSphere r N).symm y
  rw [← sup_span_inf_orthogonal_eq x.property (mem_sphere_zero_iff_norm.1 x.val.2.property),
    ← toEuclidean_proj_partialFlagSpan,
    partialFlagSpan_partialFlagEquivTautologicalSphere_symm y,
    coe_snd_partialFlagEquivTautologicalSphere_symm y]

end PartialFlag

/-! ### 4. Non-vacuity, sharp emptiness dichotomy, and concrete witnesses -/

section NonVacuity

variable {r : ℕ+} {N : ℕ}

/-- The partial flag space `W_{r,1}^N` is nonempty if and only if `r + 1 ≤ N`. -/
theorem nonempty_partialFlagSpace_iff :
    Nonempty (PartialFlagSpace r N) ↔ (r : ℕ) + 1 ≤ N := by
  refine ⟨fun ⟨x⟩ ↦ (finiteGrassmannian.nonempty_iff_le (𝕜 := ℝ)
      (r := ((r + 1 : ℕ+) : ℕ)) (N := N)).1 ⟨(partialFlagSpan x).proj⟩, fun hle ↦ ?_⟩
  let f : finiteOrthonormalFrame ℝ r N := finiteOrthonormalFrame.standard ℝ (by omega : (r : ℕ) ≤ N)
  let v : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨(r : ℕ), hle⟩ (1 : ℝ)
  refine ⟨⟨(orientedFrameSpan f.toFullRankFrame, ⟨v, by simp [v]⟩),
    mem_orthogonal_orientedFrameSpan f v fun i ↦ ?_⟩⟩
  have hne : (Fin.castLE (by omega : (r : ℕ) ≤ N) i) ≠ ⟨(r : ℕ), hle⟩ :=
    fun heq ↦ i.isLt.ne (congrArg Fin.val heq)
  simp [f, v, PiLp.toLp_single, EuclideanSpace.inner_single_left, hne]

/-- The partial flag space `W_{r,1}^N` is empty if and only if `N ≤ r`. -/
theorem isEmpty_partialFlagSpace_iff : IsEmpty (PartialFlagSpace r N) ↔ N ≤ (r : ℕ) := by
  rw [← not_nonempty_iff, nonempty_partialFlagSpace_iff]; omega

/-- Whenever `N ≤ r`, the partial flag space `W_{r,1}^N` is empty. -/
theorem isEmpty_partialFlagSpace_of_le (h : N ≤ (r : ℕ)) : IsEmpty (PartialFlagSpace r N) :=
  isEmpty_partialFlagSpace_iff.2 h

/-- The partial flag space `W_{r,1}^N` is nontrivial if and only if `r + 1 ≤ N`. -/
theorem nontrivial_partialFlagSpace_iff :
    Nontrivial (PartialFlagSpace r N) ↔ (r : ℕ) + 1 ≤ N := by
  refine ⟨fun _ ↦ nonempty_partialFlagSpace_iff.1 inferInstance, fun hle ↦ ?_⟩
  obtain ⟨⟨⟨p, v⟩, hv⟩⟩ := nonempty_partialFlagSpace_iff.2 hle
  exact ⟨⟨(p, v), hv⟩, ⟨(VectorBundleOrientationCover.deck p, v),
    VectorBundleOrientationCover.proj_deck p ▸ hv⟩, fun h ↦
      VectorBundleOrientationCover.deck_ne_self p
        (congrArg (fun x : PartialFlagSpace r N ↦ x.val.1) h).symm⟩

/-- Concrete non-vacuity witness: `W_{1,1}^2` is nontrivial. -/
theorem nontrivial_partialFlagSpace_one_two : Nontrivial (PartialFlagSpace 1 2) :=
  nontrivial_partialFlagSpace_iff.2 (by decide)

/-- Concrete non-vacuity witness: `W_{3,1}^8` (base case `t = 3` of `W_{3,1}^{2^t}`) is nontrivial.
-/
theorem nontrivial_partialFlagSpace_three_eight : Nontrivial (PartialFlagSpace 3 8) :=
  nontrivial_partialFlagSpace_iff.2 (by decide)

/-- Concrete boundary witness: `W_{1,1}^1` is empty. -/
theorem isEmpty_partialFlagSpace_one_one : IsEmpty (PartialFlagSpace 1 1) :=
  isEmpty_partialFlagSpace_of_le (by decide)

/-- Concrete non-vacuity witness for oriented rank stabilization: the image of
`rankStabilization : G̃_{1,1} → G̃_{2,2}` is nontrivial. -/
theorem nontrivial_range_rankStabilization_one_one :
    Nontrivial (range (rankStabilization :
      finiteOrientedGrassmannian 1 1 → finiteOrientedGrassmannian 2 2)) := by
  let p : finiteOrientedGrassmannian 1 1 :=
    orientedFrameSpan
      (finiteOrthonormalFrame.standard ℝ (r := (1 : ℕ+)) (N := 1) le_rfl).toFullRankFrame
  refine ⟨⟨rankStabilization p, ⟨p, rfl⟩⟩,
    ⟨rankStabilization (VectorBundleOrientationCover.deck p), ⟨_, rfl⟩⟩, fun h ↦ ?_⟩
  have h' : rankStabilization p = rankStabilization (VectorBundleOrientationCover.deck p) :=
    congrArg Subtype.val h
  rw [rankStabilization_deck] at h'
  exact VectorBundleOrientationCover.deck_ne_self (rankStabilization p) h'.symm

end NonVacuity

end finiteOrientedGrassmannian

end TauCeti
