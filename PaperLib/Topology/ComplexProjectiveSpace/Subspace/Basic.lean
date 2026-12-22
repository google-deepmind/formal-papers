module

public import TauCeti.Geometry.Sphere.LinearIsometry
public import TauCeti.Topology.ComplexProjectiveSpace.Charts

import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.Dual
import TauCeti.Analysis.Normed.Lp.PiLp.Lipschitz
import TauCeti.Analysis.Normed.Lp.PiLp.ModuleTopology
import TauCeti.Analysis.Normed.Lp.PiLp.Sign
import TauCeti.Analysis.Normed.Lp.PiLp.Submodule
import TauCeti.Analysis.Normed.Lp.PiLp.Topology

/-!
# Isometric Projective Embeddings and Coordinate Hyperplanes of `CPⁿ`

Linear isometric embeddings between complex projective spaces, standard coordinate zero-extension
inclusions `CPᵐ ↪ CPⁿ` for `m ≤ n`, coordinate hyperplanes `H_k = (affineOpen k)ᶜ`, the canonical
homeomorphism `CPⁿ ≃ₜ H_{n+1}`, and the affine complement chart `H_kᶜ ≃ₜ (Fin n → ℂ)`.

## Main declarations

- `TauCeti.ComplexProjectiveSpace.mapLinearIsometry`,
  `TauCeti.ComplexProjectiveSpace.castLELinearIsometry`,
  `TauCeti.ComplexProjectiveSpace.castLEEmb`,
  `TauCeti.ComplexProjectiveSpace.castSuccEmb`: closed projective embeddings `CPᵐ ↪ CPⁿ` induced by
  `ℂ`-linear isometries `ℂᵐ⁺¹ →ₗᵢ[ℂ] ℂⁿ⁺¹` and standard coordinate zero-extensions (`m ≤ n`).
- `TauCeti.ComplexProjectiveSpace.hyperplane`,
  `TauCeti.ComplexProjectiveSpace.castSuccHomeomorphHyperplane`,
  `TauCeti.ComplexProjectiveSpace.complHyperplaneHomeomorph`: the `k`-th coordinate hyperplane
  `H_k = (affineOpen k)ᶜ`, `CPⁿ ≃ₜ H_{n+1}`, and `H_kᶜ ≃ₜ (Fin n → ℂ)`.
-/

public section

noncomputable section

open Metric Set Topology

namespace TauCeti.ComplexProjectiveSpace

/-! ### Isometric projective embeddings and standard coordinate inclusions -/

section IsometricEmbeddings

/-- Projective map `CPᵐ → CPⁿ` induced by a `ℂ`-linear isometry `ℂᵐ⁺¹ →ₗᵢ[ℂ] ℂⁿ⁺¹`. -/
def mapLinearIsometry {m n : ℕ}
    (L : EuclideanSpace ℂ (Fin (m + 1)) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1))) :
    ComplexProjectiveSpace m → ComplexProjectiveSpace n :=
  ComplexProjectiveSpace.lift m (fun v ↦ mk n (L.unitSphereMap v)) fun c v ↦ by
    rw [show L.unitSphereMap (c • v) = c • L.unitSphereMap v from
      Subtype.ext (by simp [Sphere.coe_sphere_smul]), mk_smul]

/-- Quotient-lift formula for `mapLinearIsometry`. -/
theorem mapLinearIsometry_def {m n : ℕ}
    (L : EuclideanSpace ℂ (Fin (m + 1)) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1))) :
    mapLinearIsometry L =
      ComplexProjectiveSpace.lift m (fun v ↦ mk n (L.unitSphereMap v)) (fun c v ↦ by
        rw [show L.unitSphereMap (c • v) = c • L.unitSphereMap v from
          Subtype.ext (by simp [Sphere.coe_sphere_smul]), mk_smul]) := (rfl)

@[simp, grind =]
theorem mapLinearIsometry_mk {m n : ℕ}
    (L : EuclideanSpace ℂ (Fin (m + 1)) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1)))
    (v : sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1) :
    mapLinearIsometry L (mk m v) = mk n (L.unitSphereMap v) :=
  ComplexProjectiveSpace.lift_mk m _ _ v

/-- Every `ℂ`-linear isometry induces a continuous map between complex projective spaces. -/
@[fun_prop]
theorem continuous_mapLinearIsometry {m n : ℕ}
    (L : EuclideanSpace ℂ (Fin (m + 1)) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1))) :
    Continuous (mapLinearIsometry L) :=
  (isOpenQuotientMap_mk m).isQuotientMap.continuous_iff.2 <|
    ((continuous_mk n).comp L.continuous_unitSphereMap).congr fun v ↦
      (mapLinearIsometry_mk L v).symm

/-- Every `ℂ`-linear isometry induces an injective map between complex projective spaces. -/
theorem mapLinearIsometry_injective {m n : ℕ}
    (L : EuclideanSpace ℂ (Fin (m + 1)) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1))) :
    Function.Injective (mapLinearIsometry L) := by
  intro p q hpq
  induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
  induction q using ComplexProjectiveSpace.inductionOn with | h w => ?_
  rw [mapLinearIsometry_mk, mapLinearIsometry_mk, mk_eq_mk_iff] at hpq
  obtain ⟨c, hc⟩ := hpq
  exact (mk_eq_mk_iff m v w).2
    ⟨c, Subtype.ext (L.injective (by simpa [Sphere.coe_sphere_smul] using congrArg Subtype.val hc))⟩

/-- Every `ℂ`-linear isometry induces a closed topological embedding `CPᵐ ↪ CPⁿ`. -/
theorem isClosedEmbedding_mapLinearIsometry {m n : ℕ}
    (L : EuclideanSpace ℂ (Fin (m + 1)) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1))) :
    Topology.IsClosedEmbedding (mapLinearIsometry L) :=
  (continuous_mapLinearIsometry L).isClosedEmbedding (mapLinearIsometry_injective L)

/-- The identity linear isometry induces the identity map on `CPⁿ`. -/
@[simp, grind =]
theorem mapLinearIsometry_id (n : ℕ) :
    mapLinearIsometry
      (LinearIsometry.id :
        EuclideanSpace ℂ (Fin (n + 1)) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1))) = id := by
  funext p; induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
  exact (mapLinearIsometry_mk _ v).trans <|
    congrArg (mk n) (Subtype.ext (LinearIsometry.coe_unitSphereMap_apply _ v))

/-- Projectivization of `ℂ`-linear isometries is covariant with respect to composition. -/
theorem mapLinearIsometry_comp {m k n : ℕ}
    (L' : EuclideanSpace ℂ (Fin (k + 1)) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1)))
    (L : EuclideanSpace ℂ (Fin (m + 1)) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (k + 1))) :
    mapLinearIsometry (L'.comp L) = mapLinearIsometry L' ∘ mapLinearIsometry L := by
  funext p; induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
  simp only [Function.comp_apply, mapLinearIsometry_mk]
  exact congrArg (mk n) (Subtype.ext <| by simp)

@[simp, grind =]
theorem mapLinearIsometry_comp_apply {m k n : ℕ}
    (L' : EuclideanSpace ℂ (Fin (k + 1)) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1)))
    (L : EuclideanSpace ℂ (Fin (m + 1)) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (k + 1)))
    (p : ComplexProjectiveSpace m) :
    mapLinearIsometry (L'.comp L) p = mapLinearIsometry L' (mapLinearIsometry L p) :=
  congrFun (mapLinearIsometry_comp L' L) p

/-- Standard coordinate `ℂ`-linear isometry `ℂᵐ⁺¹ →ₗᵢ[ℂ] ℂⁿ⁺¹` for `m ≤ n`, extending by `0`. -/
def castLELinearIsometry {m n : ℕ} (h : m ≤ n) :
    EuclideanSpace ℂ (Fin (m + 1)) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1)) :=
  LinearIsometry.piLpExtendByZero 2 ℂ ℂ (Fin.castLEEmb (Nat.succ_le_succ h))

/-- Explicit `LinearIsometry.piLpExtendByZero` formula for `castLELinearIsometry`. -/
theorem castLELinearIsometry_def {m n : ℕ} (h : m ≤ n) :
    castLELinearIsometry h =
      LinearIsometry.piLpExtendByZero 2 ℂ ℂ (Fin.castLEEmb (Nat.succ_le_succ h)) := (rfl)

@[simp, grind =]
theorem castLELinearIsometry_apply_castLE {m n : ℕ} (h : m ≤ n)
    (v : EuclideanSpace ℂ (Fin (m + 1))) (i : Fin (m + 1)) :
    castLELinearIsometry h v (Fin.castLE (Nat.succ_le_succ h) i) = v i :=
  LinearIsometry.piLpExtendByZero_apply_apply (Fin.castLEEmb (Nat.succ_le_succ h)) v i

/-- Coordinates strictly above `m` of `castLELinearIsometry h v` vanish. -/
theorem castLELinearIsometry_apply_of_gt {m n : ℕ} (h : m ≤ n)
    (v : EuclideanSpace ℂ (Fin (m + 1))) {j : Fin (n + 1)} (hj : m < j.val) :
    castLELinearIsometry h v j = 0 := by
  rw [castLELinearIsometry_def,
    LinearIsometry.piLpExtendByZero_castLEEmb_apply (Nat.succ_le_succ h)]
  exact dite_eq_right (by omega)

/-- On the first `n + 1` coordinates, `castLELinearIsometry (Nat.le_succ n)` preserves entries. -/
theorem castLELinearIsometry_succ_apply_castSucc (n : ℕ)
    (v : EuclideanSpace ℂ (Fin (n + 1))) (i : Fin (n + 1)) :
    castLELinearIsometry (Nat.le_succ n) v i.castSucc = v i :=
  castLELinearIsometry_apply_castLE (Nat.le_succ n) v i

@[simp, grind =]
theorem castLELinearIsometry_succ_apply_last (n : ℕ) (v : EuclideanSpace ℂ (Fin (n + 1))) :
    castLELinearIsometry (Nat.le_succ n) v (Fin.last (n + 1)) = 0 :=
  castLELinearIsometry_apply_of_gt (Nat.le_succ n) v (Nat.lt_succ_self n)

/-- At `m = n`, `castLELinearIsometry` is the identity `ℂ`-linear isometry. -/
@[simp, grind =]
theorem castLELinearIsometry_refl (n : ℕ) :
    castLELinearIsometry (le_refl n) = LinearIsometry.id := by
  ext v i
  simpa [show Fin.castLE (Nat.succ_le_succ (le_refl n)) i = i from Fin.ext rfl] using
    castLELinearIsometry_apply_castLE (le_refl n) v i

/-- Standard coordinate zero-extension linear isometries compose transitively for `m ≤ k ≤ n`. -/
theorem castLELinearIsometry_trans {m k n : ℕ} (hmk : m ≤ k) (hkn : k ≤ n) :
    (castLELinearIsometry hkn).comp (castLELinearIsometry hmk) =
      castLELinearIsometry (hmk.trans hkn) := by
  ext v j; rw [LinearIsometry.coe_comp, Function.comp_apply]
  by_cases hjm : j.val < m + 1
  · have hjk : j.val < k + 1 := by omega
    conv_lhs =>
      rw [← show Fin.castLE (Nat.succ_le_succ hkn) ⟨j.val, hjk⟩ = j from Fin.ext rfl,
        castLELinearIsometry_apply_castLE,
        ← show Fin.castLE (Nat.succ_le_succ hmk) ⟨j.val, hjm⟩ = ⟨j.val, hjk⟩ from Fin.ext rfl,
        castLELinearIsometry_apply_castLE]
    conv_rhs =>
      rw [← show Fin.castLE (Nat.succ_le_succ (hmk.trans hkn)) ⟨j.val, hjm⟩ = j from Fin.ext rfl,
        castLELinearIsometry_apply_castLE]
  · rw [castLELinearIsometry_apply_of_gt (hmk.trans hkn) v (by omega)]
    by_cases hjk : j.val < k + 1
    · rw [← show Fin.castLE (Nat.succ_le_succ hkn) ⟨j.val, hjk⟩ = j from Fin.ext rfl,
        castLELinearIsometry_apply_castLE]
      exact castLELinearIsometry_apply_of_gt hmk v (j := ⟨j.val, hjk⟩) (by simpa using hjm)
    · exact castLELinearIsometry_apply_of_gt hkn _ (by omega)

/-- Standard linear projective embedding `CPᵐ → CPⁿ` for `m ≤ n` extending coordinates by zero. -/
def castLEEmb {m n : ℕ} (h : m ≤ n) : ComplexProjectiveSpace m → ComplexProjectiveSpace n :=
  mapLinearIsometry (castLELinearIsometry h)

/-- Definition of `castLEEmb` via `mapLinearIsometry` and `castLELinearIsometry`. -/
theorem castLEEmb_def {m n : ℕ} (h : m ≤ n) :
    castLEEmb h = mapLinearIsometry (castLELinearIsometry h) := (rfl)

@[simp, grind =]
theorem castLEEmb_mk {m n : ℕ} (h : m ≤ n) (v : sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1) :
    castLEEmb h (mk m v) = mk n ((castLELinearIsometry h).unitSphereMap v) :=
  mapLinearIsometry_mk (castLELinearIsometry h) v

/-- The standard projective inclusion `castLEEmb h` is continuous. -/
@[fun_prop]
theorem continuous_castLEEmb {m n : ℕ} (h : m ≤ n) : Continuous (castLEEmb h) :=
  continuous_mapLinearIsometry (castLELinearIsometry h)

/-- The standard projective inclusion `castLEEmb h` is injective. -/
theorem castLEEmb_injective {m n : ℕ} (h : m ≤ n) : Function.Injective (castLEEmb h) :=
  mapLinearIsometry_injective (castLELinearIsometry h)

/-- The standard projective inclusion `castLEEmb h` is a closed topological embedding. -/
theorem isClosedEmbedding_castLEEmb {m n : ℕ} (h : m ≤ n) :
    Topology.IsClosedEmbedding (castLEEmb h) :=
  isClosedEmbedding_mapLinearIsometry (castLELinearIsometry h)

/-- At `m = n`, `castLEEmb (le_refl n)` is the identity map on `CPⁿ`. -/
@[simp, grind =]
theorem castLEEmb_refl (n : ℕ) : castLEEmb (le_refl n) = id := by
  rw [castLEEmb_def, castLELinearIsometry_refl, mapLinearIsometry_id]

/-- Standard coordinate projective embeddings compose transitively for `m ≤ k ≤ n`. -/
theorem castLEEmb_trans {m k n : ℕ} (hmk : m ≤ k) (hkn : k ≤ n) :
    castLEEmb hkn ∘ castLEEmb hmk = castLEEmb (hmk.trans hkn) := by
  rw [castLEEmb_def, castLEEmb_def, ← mapLinearIsometry_comp, castLELinearIsometry_trans,
    castLEEmb_def]

@[simp, grind =]
theorem castLEEmb_trans_apply {m k n : ℕ} (hmk : m ≤ k) (hkn : k ≤ n)
    (p : ComplexProjectiveSpace m) :
    castLEEmb hkn (castLEEmb hmk p) = castLEEmb (hmk.trans hkn) p :=
  congrFun (castLEEmb_trans hmk hkn) p

/-- One-step standard projective hyperplane inclusion `CPⁿ ↪ CPⁿ⁺¹`, appending `0` at the end. -/
def castSuccEmb (n : ℕ) : ComplexProjectiveSpace n → ComplexProjectiveSpace (n + 1) :=
  castLEEmb (Nat.le_succ n)

/-- Explicit formula for `castSuccEmb` as `castLEEmb (Nat.le_succ n)`. -/
theorem castSuccEmb_def (n : ℕ) : castSuccEmb n = castLEEmb (Nat.le_succ n) := (rfl)

@[simp, grind =]
theorem castSuccEmb_mk (n : ℕ) (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    castSuccEmb n (mk n v) =
      mk (n + 1) ((castLELinearIsometry (Nat.le_succ n)).unitSphereMap v) :=
  castLEEmb_mk (Nat.le_succ n) v

/-- The one-step projective inclusion `castSuccEmb n` is continuous. -/
@[fun_prop]
theorem continuous_castSuccEmb (n : ℕ) : Continuous (castSuccEmb n) :=
  continuous_castLEEmb (Nat.le_succ n)

/-- The one-step projective inclusion `castSuccEmb n` is injective. -/
theorem castSuccEmb_injective (n : ℕ) : Function.Injective (castSuccEmb n) :=
  castLEEmb_injective (Nat.le_succ n)

/-- The one-step projective inclusion `castSuccEmb n` is a closed topological embedding. -/
theorem isClosedEmbedding_castSuccEmb (n : ℕ) :
    Topology.IsClosedEmbedding (castSuccEmb n) :=
  isClosedEmbedding_castLEEmb (Nat.le_succ n)

end IsometricEmbeddings

/-! ### Coordinate hyperplanes and hyperplane-complement decomposition -/

section Hyperplanes

/-- The `k`-th coordinate hyperplane `H_k = CPⁿ \ U_k` where coordinate `k` vanishes. -/
def hyperplane {n : ℕ} (k : Fin (n + 1)) : Set (ComplexProjectiveSpace n) := (affineOpen k)ᶜ

/-- Explicit complement formula `hyperplane k = (affineOpen k)ᶜ`. -/
theorem hyperplane_def {n : ℕ} (k : Fin (n + 1)) : hyperplane k = (affineOpen k)ᶜ := (rfl)

@[simp, grind =]
theorem mem_hyperplane_iff {n : ℕ} (k : Fin (n + 1)) (p : ComplexProjectiveSpace n) :
    p ∈ hyperplane k ↔ p ∉ affineOpen k := Iff.rfl

/-- A point lies in the `k`-th coordinate hyperplane iff `ratio k k` vanishes there. -/
theorem mem_hyperplane_iff_ratio_eq_zero {n : ℕ} (k : Fin (n + 1))
    (p : ComplexProjectiveSpace n) :
    p ∈ hyperplane k ↔ ratio k k p = 0 := by
  rw [mem_hyperplane_iff, mem_affineOpen_iff, not_not]

/-- The class of a unit vector `v` lies in `hyperplane k` iff its `k`-th coordinate vanishes. -/
@[grind =]
theorem mk_mem_hyperplane_iff {n : ℕ} (k : Fin (n + 1))
    (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    mk n v ∈ hyperplane k ↔ v.val k = 0 := by
  rw [mem_hyperplane_iff, mk_mem_affineOpen_iff, not_not]

/-- The complement of the `k`-th coordinate hyperplane is the `k`-th standard affine open. -/
@[simp]
theorem compl_hyperplane {n : ℕ} (k : Fin (n + 1)) : (hyperplane k)ᶜ = affineOpen k :=
  compl_compl (affineOpen k)

/-- Every coordinate hyperplane of `CPⁿ` is closed. -/
theorem isClosed_hyperplane {n : ℕ} (k : Fin (n + 1)) : IsClosed (hyperplane k) :=
  (isOpen_affineOpen k).isClosed_compl

/-- Every coordinate hyperplane of `CPⁿ` is compact. -/
theorem isCompact_hyperplane {n : ℕ} (k : Fin (n + 1)) : IsCompact (hyperplane k) :=
  (isClosed_hyperplane k).isCompact

/-- The intersection of all `n + 1` coordinate hyperplanes of `CPⁿ` is empty. -/
@[simp]
theorem iInter_hyperplane (n : ℕ) : (⋂ k : Fin (n + 1), hyperplane k) = ∅ := by
  ext p; simp only [mem_iInter, mem_hyperplane_iff, mem_empty_iff_false, iff_false, not_forall,
    not_not]
  exact exists_mem_affineOpen p

/-- For `n > 0`, every coordinate hyperplane `hyperplane k` and its complement are nonempty. -/
theorem nonempty_hyperplane_of_pos {n : ℕ} (hn : 0 < n) (k : Fin (n + 1)) :
    (hyperplane k).Nonempty ∧ ∃ p : ComplexProjectiveSpace n, p ∉ hyperplane k := by
  refine ⟨?_, ⟨affineParam k 0, by simp⟩⟩
  let j : Fin (n + 1) := if k.val = 0 then ⟨1, by omega⟩ else 0
  have hkj : k ≠ j := fun h ↦ by
    have hval := congrArg Fin.val h; by_cases hk0 : k.val = 0 <;> simp [j, hk0] at hval
  exact ⟨mk n ⟨EuclideanSpace.single j 1, by simp⟩,
    (mk_mem_hyperplane_iff k _).2 <| by rw [PiLp.single_apply, ite_eq_right hkj]⟩

/-- Every point in the image of `castSuccEmb n` lies in `hyperplane (Fin.last (n + 1))`. -/
theorem castSuccEmb_mem_hyperplane_last (n : ℕ) (p : ComplexProjectiveSpace n) :
    castSuccEmb n p ∈ hyperplane (Fin.last (n + 1)) := by
  induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
  rw [castSuccEmb_mk, mk_mem_hyperplane_iff, LinearIsometry.coe_unitSphereMap_apply,
    castLELinearIsometry_succ_apply_last]

@[simp, grind =]
theorem ratio_last_castSuccEmb (n : ℕ) (j : Fin (n + 2)) (p : ComplexProjectiveSpace n) :
    ratio (Fin.last (n + 1)) j (castSuccEmb n p) = 0 := by
  induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
  rw [castSuccEmb_mk, ratio_mk, LinearIsometry.coe_unitSphereMap_apply,
    castLELinearIsometry_succ_apply_last, div_zero]

/-- The image of `castSuccEmb n : CPⁿ ↪ CPⁿ⁺¹` is `hyperplane (Fin.last (n + 1))`. -/
theorem range_castSuccEmb (n : ℕ) :
    Set.range (castSuccEmb n) = hyperplane (Fin.last (n + 1)) := by
  ext q; refine ⟨fun ⟨p, hp⟩ ↦ hp ▸ castSuccEmb_mem_hyperplane_last n p, fun hq ↦ ?_⟩
  induction q using ComplexProjectiveSpace.inductionOn with | h w => ?_
  have hwlast : w.val (Fin.last (n + 1)) = 0 := (mk_mem_hyperplane_iff _ w).1 hq
  let vvec : EuclideanSpace ℂ (Fin (n + 1)) := WithLp.toLp 2 fun j : Fin (n + 1) ↦ w.val j.castSucc
  have hvnorm : ‖vvec‖ = 1 := by
    have hwnorm : ‖w.val‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 w.property, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, hwlast, norm_zero, sq, mul_zero,
      add_zero, ← EuclideanSpace.norm_sq_eq (x := vvec)] at hwnorm
    nlinarith [norm_nonneg vvec]
  refine ⟨mk n ⟨vvec, mem_sphere_zero_iff_norm.2 hvnorm⟩, (castSuccEmb_mk n _).trans ?_⟩
  refine congrArg (mk (n + 1)) (Subtype.ext <| PiLp.ext fun i ↦ Fin.lastCases ?_ (fun _ ↦ ?_) i)
  · rw [LinearIsometry.coe_unitSphereMap_apply, castLELinearIsometry_succ_apply_last, hwlast]
  · rw [LinearIsometry.coe_unitSphereMap_apply, castLELinearIsometry_succ_apply_castSucc]

/-- Canonical homeomorphism `CPⁿ ≃ₜ hyperplane (Fin.last (n + 1))` via `castSuccEmb n`. -/
def castSuccHomeomorphHyperplane (n : ℕ) :
    ComplexProjectiveSpace n ≃ₜ hyperplane (Fin.last (n + 1)) :=
  (isClosedEmbedding_castSuccEmb n).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_castSuccEmb n))

/-- Explicit definition of `castSuccHomeomorphHyperplane`. -/
theorem castSuccHomeomorphHyperplane_def (n : ℕ) :
    castSuccHomeomorphHyperplane n =
      (isClosedEmbedding_castSuccEmb n).toIsEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr (range_castSuccEmb n)) := (rfl)

@[simp, grind =]
theorem coe_castSuccHomeomorphHyperplane_apply (n : ℕ) (p : ComplexProjectiveSpace n) :
    (castSuccHomeomorphHyperplane n p : ComplexProjectiveSpace (n + 1)) = castSuccEmb n p := (rfl)

@[simp, grind =]
theorem castSuccHomeomorphHyperplane_symm_apply_castSuccEmb (n : ℕ)
    (p : ComplexProjectiveSpace n)
    (hp : castSuccEmb n p ∈ hyperplane (Fin.last (n + 1)) :=
      castSuccEmb_mem_hyperplane_last n p) :
    (castSuccHomeomorphHyperplane n).symm ⟨castSuccEmb n p, hp⟩ = p :=
  (castSuccHomeomorphHyperplane n).symm_apply_apply p

/-- Homeomorphism `(hyperplane k)ᶜ ≃ₜ (Fin n → ℂ)` induced by `affineChart k`. -/
def complHyperplaneHomeomorph {n : ℕ} (k : Fin (n + 1)) :
    ((hyperplane k)ᶜ : Set (ComplexProjectiveSpace n)) ≃ₜ (Fin n → ℂ) where
  toFun p := affineChart k p.val
  invFun z := ⟨affineParam k z, by simp⟩
  left_inv p := Subtype.ext <| by
    simpa only [affineChart_symm_apply] using
      (affineChart k).left_inv (by simpa [affineChart_source] using p.property)
  right_inv z := by
    simpa only [affineChart_symm_apply] using
      (affineChart k).right_inv ((affineChart_target k).symm ▸ mem_univ z)
  continuous_toFun := (affineChart k).continuousOn.comp_continuous continuous_subtypeVal fun p ↦ by
    simpa [affineChart_source] using p.property
  continuous_invFun := Continuous.subtype_mk (continuous_affineParam k) _

/-- Explicit `affineChart` formula for `complHyperplaneHomeomorph`. -/
@[simp, grind =]
theorem complHyperplaneHomeomorph_apply {n : ℕ} (k : Fin (n + 1))
    (p : ((hyperplane k)ᶜ : Set (ComplexProjectiveSpace n))) :
    complHyperplaneHomeomorph k p = affineChart k p.val := (rfl)

@[simp, grind =]
theorem coe_complHyperplaneHomeomorph_symm_apply {n : ℕ} (k : Fin (n + 1)) (z : Fin n → ℂ) :
    ((complHyperplaneHomeomorph k).symm z : ComplexProjectiveSpace n) = affineParam k z := (rfl)

end Hyperplanes

end TauCeti.ComplexProjectiveSpace

end
