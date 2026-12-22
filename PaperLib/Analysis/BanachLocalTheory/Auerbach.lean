module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Module.Alternating.TopDegree

/-!
# Auerbach Biorthogonal Systems, Determinant Extremals, and Taylor–Foguel Projections

This module develops Auerbach biorthogonal systems and Auerbach bases in finite-dimensional normed
spaces, together with their coordinate norm geometry, Hahn–Banach extension from subspaces to
ambient normed spaces, and the Taylor–Foguel linear projection bound `‖P‖ ≤ dim M`.

For a vector family `x = (xᵢ)_{i ∈ ι}` in a seminormed `𝕜`-vector space `E` and a continuous dual
family `f = (fᵢ)_{i ∈ ι}` in `StrongDual 𝕜 E`, `(x, f)` is an **Auerbach biorthogonal system**
(`TauCeti.IsAuerbachSystem`) if `‖xᵢ‖ = 1`, `‖fᵢ‖ = 1`, and `fᵢ(xⱼ) = δᵢⱼ` for all `i, j ∈ ι`.
When `E` is finite-dimensional over a complete nontrivially normed field `𝕜`, every algebraic
coordinate functional `b.coord i` of a basis `b` is continuous, and `b` is an **Auerbach basis**
(`Module.Basis.IsAuerbach`) if `(b, fun i ↦ (b.coord i).toContinuousLinearMap)` is an Auerbach
system.

Over `ℝ` or `ℂ`, maximizing `‖e.continuousDet u‖` on the compact `n`-fold Cartesian product of the
closed unit ball `B_E^n` produces an Auerbach basis of any `n`-dimensional normed space `E`.
Extending its dual coordinate functionals from a finite-dimensional subspace `M ⊆ X` by Hahn–Banach
yields an ambient Auerbach system and a continuous linear retraction `P : X →L[𝕜] M` with
`‖P‖ ≤ Module.finrank 𝕜 M`.

## Main declarations

- `TauCeti.IsAuerbachSystem`: Auerbach biorthogonal system `(x, f)` with unit vector norms, unit
  functional norms, and Kronecker pairing `f i (x j) = if i = j then 1 else 0`.
- `Module.Basis.IsAuerbach`: Auerbach basis predicate on `b : Module.Basis ι 𝕜 E` in a
  finite-dimensional normed space over a complete nontrivially normed field.
- `TauCeti.IsAuerbachSystem.linearIndependent`: linear independence of the primal family of an
  Auerbach system.
- `Module.Basis.IsAuerbach.norm_repr_le`, `Module.Basis.IsAuerbach.norm_le_sum_norm_repr`,
  `Module.Basis.IsAuerbach.norm_toLp_top_repr_le`,
  `Module.Basis.IsAuerbach.norm_le_norm_toLp_one_repr`:
  coordinate bounds and the `ℓ_∞`–`ℓ_1` (`PiLp ∞`–`PiLp 1`) coordinate norm sandwich.
- `TauCeti.IsAuerbachSystem.map`, `Module.Basis.IsAuerbach.map`: transport of Auerbach systems and
  Auerbach bases across linear isometric equivalences `E ≃ₗᵢ[𝕜] F`.
- `TauCeti.exists_isAuerbach_basis`: Auerbach's theorem giving an Auerbach basis indexed by
  `Fin (Module.finrank 𝕜 E)` for every finite-dimensional normed space over `[RCLike 𝕜]`.
- `Submodule.exists_isAuerbachSystem`: Hahn–Banach ambient Auerbach system for any
  finite-dimensional subspace `M` of a normed space `X`.
- `Submodule.exists_projection_norm_le_finrank`,
  `Submodule.exists_isIdempotentElem_range_eq_norm_le_finrank`: Taylor–Foguel finite-dimensional
  linear retraction and idempotent projection of operator norm at most `Module.finrank 𝕜 M`.
- `TauCeti.exists_orthonormal_fin_of_not_finiteDimensional`: every infinite-dimensional inner
  product space over `ℝ` or `ℂ` contains an orthonormal family of any finite length `n`.
- `TauCeti.exists_isAuerbach_euclideanSpace_fin_two`,
  `TauCeti.exists_not_isAuerbach_euclideanSpace_fin_two`: positive and negative non-vacuity
  witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References

* Arindam Chakraborty, *Bi-orthogonal spinors associated to T -pseudo-Hermitian Rashba
  Hamiltonian : Time reversal in Clifford Algebra Cl3(R) and Pseudo-Supersymmetry*,
  arXiv:2304.08097 (2023) (source licensed under CC BY 4.0).
-/

public section

open Module Metric Set
open scoped ENNReal

namespace TauCeti

section System

variable {𝕜 E F ι : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- An **Auerbach biorthogonal system** in a seminormed `𝕜`-vector space `E` consists of a family
of unit vectors `x : ι → E` and a family of unit-norm continuous linear functionals
`f : ι → StrongDual 𝕜 E` satisfying the Kronecker biorthogonality relation
`f i (x j) = if i = j then 1 else 0` for all `i, j : ι`. -/
def IsAuerbachSystem (x : ι → E) (f : ι → StrongDual 𝕜 E) : Prop :=
  have := Classical.typeDecidableEq ι
  (∀ i, ‖x i‖ = 1) ∧ (∀ i, ‖f i‖ = 1) ∧ ∀ i j, f i (x j) = if i = j then 1 else 0

/-- Defining formula for `TauCeti.IsAuerbachSystem`. -/
theorem isAuerbachSystem_def [DecidableEq ι] (x : ι → E) (f : ι → StrongDual 𝕜 E) :
    IsAuerbachSystem x f ↔
      (∀ i, ‖x i‖ = 1) ∧ (∀ i, ‖f i‖ = 1) ∧ ∀ i j, f i (x j) = if i = j then 1 else 0 := by
  unfold IsAuerbachSystem
  congr!

/-- Characterization of an Auerbach biorthogonal system via unit vector norms, unit functional
operator norms, and Kronecker biorthogonality. -/
@[simp, grind =]
theorem isAuerbachSystem_iff [DecidableEq ι] {x : ι → E} {f : ι → StrongDual 𝕜 E} :
    IsAuerbachSystem x f ↔
      (∀ i, ‖x i‖ = 1) ∧ (∀ i, ‖f i‖ = 1) ∧ ∀ i j, f i (x j) = if i = j then 1 else 0 :=
  isAuerbachSystem_def x f

namespace IsAuerbachSystem

/-- Every primal vector in an Auerbach system has norm `1`. -/
theorem norm_left {x : ι → E} {f : ι → StrongDual 𝕜 E} (h : IsAuerbachSystem x f) (i : ι) :
    ‖x i‖ = 1 :=
  h.1 i

/-- Every dual functional in an Auerbach system has operator norm `1`. -/
theorem norm_right {x : ι → E} {f : ι → StrongDual 𝕜 E} (h : IsAuerbachSystem x f) (i : ι) :
    ‖f i‖ = 1 :=
  h.2.1 i

/-- Kronecker biorthogonality pairing of an Auerbach system. -/
theorem apply [DecidableEq ι] {x : ι → E} {f : ι → StrongDual 𝕜 E} (h : IsAuerbachSystem x f)
    (i j : ι) : f i (x j) = if i = j then 1 else 0 :=
  (isAuerbachSystem_iff.1 h).2.2 i j

/-- Diagonal Kronecker pairing `f i (x i) = 1` of an Auerbach system. -/
theorem apply_self {x : ι → E} {f : ι → StrongDual 𝕜 E} (h : IsAuerbachSystem x f) (i : ι) :
    f i (x i) = 1 := by
  classical
  simpa using h.apply i i

/-- Off-diagonal Kronecker vanishing `f i (x j) = 0` (`i ≠ j`) of an Auerbach system. -/
theorem apply_ne {x : ι → E} {f : ι → StrongDual 𝕜 E} (h : IsAuerbachSystem x f) {i j : ι}
    (hij : i ≠ j) : f i (x j) = 0 := by
  classical
  simpa [hij] using h.apply i j

/-- **Linear independence of Auerbach systems.** The vector family `x` of any Auerbach biorthogonal
system `(x, f)` in a seminormed space over a nontrivially normed field is linearly independent. -/
theorem linearIndependent {x : ι → E} {f : ι → StrongDual 𝕜 E} (h : IsAuerbachSystem x f) :
    LinearIndependent 𝕜 x := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum i hi
  have hfi : f i (∑ j ∈ s, c j • x j) = 0 := by rw [hsum, map_zero]
  rw [map_sum] at hfi
  have hterm : ∑ j ∈ s, f i (c j • x j) = c i := by
    calc ∑ j ∈ s, f i (c j • x j)
        = ∑ j ∈ s, c j * (if i = j then (1 : 𝕜) else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, smul_eq_mul, h.apply i j]
      _ = ∑ j ∈ s, if i = j then c j else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> simp
      _ = c i := by simp [hi]
  exact hterm.symm.trans hfi

/-- **Isometric transport of Auerbach systems.** Any linear isometric equivalence `U : E ≃ₗᵢ[𝕜] F`
carries an Auerbach system `(x, f)` in `E` to the Auerbach system
`(fun i ↦ U (x i), fun i ↦ (f i).comp U.symm.toLinearIsometry.toContinuousLinearMap)` in `F`. -/
theorem map {x : ι → E} {f : ι → StrongDual 𝕜 E} (h : IsAuerbachSystem x f) (U : E ≃ₗᵢ[𝕜] F) :
    IsAuerbachSystem (fun i ↦ U (x i))
      (fun i ↦ (f i).comp U.symm.toLinearIsometry.toContinuousLinearMap) := by
  classical
  refine isAuerbachSystem_iff.2 ⟨fun i ↦ by rw [U.norm_map, h.norm_left i], fun i ↦ ?_,
    fun i j ↦ ?_⟩
  · refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
      calc ‖((f i).comp U.symm.toLinearIsometry.toContinuousLinearMap) y‖
          = ‖f i (U.symm y)‖ := rfl
        _ ≤ ‖f i‖ * ‖U.symm y‖ := (f i).le_opNorm _
        _ = 1 * ‖y‖ := by rw [h.norm_right i, U.symm.norm_map]
    · rw [← h.norm_right i]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      calc ‖f i v‖
          = ‖((f i).comp U.symm.toLinearIsometry.toContinuousLinearMap) (U v)‖ := by
            change ‖f i v‖ = ‖f i (U.symm (U v))‖
            rw [U.symm_apply_apply]
        _ ≤ ‖(f i).comp U.symm.toLinearIsometry.toContinuousLinearMap‖ * ‖U v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖(f i).comp U.symm.toLinearIsometry.toContinuousLinearMap‖ * ‖v‖ := by
            rw [U.norm_map]
  · change f i (U.symm (U (x j))) = if i = j then 1 else 0
    rw [U.symm_apply_apply, h.apply i j]

end IsAuerbachSystem

end System

end TauCeti

namespace Module.Basis

section AuerbachBasis

variable {𝕜 E F ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- A basis `b` of a finite-dimensional normed `𝕜`-vector space `E` over a complete nontrivially
normed field `𝕜` is an **Auerbach basis** if `(b, b^*)` is an Auerbach biorthogonal system, where
`b^* i = (b.coord i).toContinuousLinearMap` are the continuous dual coordinate functionals. -/
def IsAuerbach (b : Module.Basis ι 𝕜 E) : Prop :=
  TauCeti.IsAuerbachSystem (fun i ↦ b i) (fun i ↦ (b.coord i).toContinuousLinearMap)

/-- Defining equivalence for `Module.Basis.IsAuerbach` in terms of `TauCeti.IsAuerbachSystem`. -/
theorem isAuerbach_def (b : Module.Basis ι 𝕜 E) :
    b.IsAuerbach ↔
      TauCeti.IsAuerbachSystem (fun i ↦ b i) (fun i ↦ (b.coord i).toContinuousLinearMap) :=
  Iff.rfl

/-- A basis is an Auerbach basis if and only if every basis vector and every continuous dual
coordinate functional has norm `1`. -/
@[simp, grind =]
theorem isAuerbach_iff {b : Module.Basis ι 𝕜 E} :
    b.IsAuerbach ↔
      (∀ i, ‖b i‖ = 1) ∧ ∀ i, ‖(b.coord i).toContinuousLinearMap‖ = 1 := by
  classical
  rw [isAuerbach_def, TauCeti.isAuerbachSystem_iff]
  refine and_congr_right fun _ ↦ and_iff_left fun i j ↦ ?_
  simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

namespace IsAuerbach

/-- Every vector of an Auerbach basis has norm `1`. -/
theorem norm_apply {b : Module.Basis ι 𝕜 E} (hb : b.IsAuerbach) (i : ι) : ‖b i‖ = 1 :=
  (isAuerbach_iff.1 hb).1 i

/-- Every continuous coordinate functional of an Auerbach basis has operator norm `1`. -/
theorem norm_coord {b : Module.Basis ι 𝕜 E} (hb : b.IsAuerbach) (i : ι) :
    ‖(b.coord i).toContinuousLinearMap‖ = 1 :=
  (isAuerbach_iff.1 hb).2 i

/-- The basis vectors and continuous coordinate functionals of an Auerbach basis form an Auerbach
biorthogonal system. -/
theorem isAuerbachSystem {b : Module.Basis ι 𝕜 E} (hb : b.IsAuerbach) :
    TauCeti.IsAuerbachSystem (fun i ↦ b i) (fun i ↦ (b.coord i).toContinuousLinearMap) :=
  hb

/-- **Coordinate lower bound for Auerbach bases.** Every coordinate `b.repr v i` of a vector
`v ∈ E` in an Auerbach basis `b` has norm at most `‖v‖`. -/
theorem norm_repr_le {b : Module.Basis ι 𝕜 E} (hb : b.IsAuerbach) (v : E) (i : ι) :
    ‖b.repr v i‖ ≤ ‖v‖ := by
  have h := ((b.coord i).toContinuousLinearMap).le_opNorm v
  simpa [hb.norm_coord i] using h

/-- **Supremum coordinate bound for Auerbach bases.** For any index type `ι` (with the supremum
over the empty type equal to `0` in `ℝ`), `⨆ i, ‖b.repr v i‖ ≤ ‖v‖`. -/
theorem ciSup_norm_repr_le {b : Module.Basis ι 𝕜 E} (hb : b.IsAuerbach) (v : E) :
    ⨆ i, ‖b.repr v i‖ ≤ ‖v‖ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · exact ciSup_le (hb.norm_repr_le v)

/-- **`ℓ_1` coordinate upper bound for Auerbach bases.** Over a finite index type `ι`, every vector
`v ∈ E` satisfies `‖v‖ ≤ ∑ i, ‖b.repr v i‖`. -/
theorem norm_le_sum_norm_repr [Fintype ι] {b : Module.Basis ι 𝕜 E} (hb : b.IsAuerbach) (v : E) :
    ‖v‖ ≤ ∑ i, ‖b.repr v i‖ := by
  conv_lhs => rw [← b.sum_repr v]
  calc ‖∑ i, b.repr v i • b i‖
      ≤ ∑ i, ‖b.repr v i • b i‖ := norm_sum_le _ _
    _ = ∑ i, ‖b.repr v i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, hb.norm_apply i, mul_one]

/-- **`PiLp ∞` coordinate lower bound for Auerbach bases.** Over a finite index type `ι`, the
`ℓ_∞` norm of the coordinate tuple of `v` in an Auerbach basis `b` is at most `‖v‖`. -/
theorem norm_toLp_top_repr_le [Fintype ι] {b : Module.Basis ι 𝕜 E} (hb : b.IsAuerbach) (v : E) :
    ‖WithLp.toLp ∞ (fun i ↦ b.repr v i)‖ ≤ ‖v‖ := by
  rw [PiLp.norm_eq_ciSup]
  exact hb.ciSup_norm_repr_le v

/-- **`PiLp 1` coordinate upper bound for Auerbach bases.** Over a finite index type `ι`, `‖v‖` is
at most the `ℓ_1` norm of the coordinate tuple of `v` in an Auerbach basis `b`. -/
theorem norm_le_norm_toLp_one_repr [Fintype ι] {b : Module.Basis ι 𝕜 E} (hb : b.IsAuerbach)
    (v : E) : ‖v‖ ≤ ‖WithLp.toLp 1 (fun i ↦ b.repr v i)‖ := by
  rw [PiLp.norm_eq_of_L1]
  exact hb.norm_le_sum_norm_repr v

/-- **Isometric transport of Auerbach bases.** Any linear isometric equivalence `U : E ≃ₗᵢ[𝕜] F`
transports an Auerbach basis `b` of `E` to the Auerbach basis `b.map U.toLinearEquiv` of `F`. -/
theorem map {b : Module.Basis ι 𝕜 E} (hb : b.IsAuerbach) (U : E ≃ₗᵢ[𝕜] F) :
    (b.map U.toLinearEquiv).IsAuerbach := by
  have hsys := hb.isAuerbachSystem.map U
  have hcoord : (fun i ↦ ((b.map U.toLinearEquiv).coord i).toContinuousLinearMap) =
      fun i ↦ ((b.coord i).toContinuousLinearMap).comp
        U.symm.toLinearIsometry.toContinuousLinearMap := by
    funext i
    apply ContinuousLinearMap.ext
    intro y
    change ((b.map U.toLinearEquiv).coord i) y = (b.coord i) (U.symm y)
    simp [Module.Basis.coord_apply]
  rw [isAuerbach_def, hcoord]
  exact hsys

end IsAuerbach

end AuerbachBasis

end Module.Basis

namespace TauCeti

section Existence

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- **Auerbach's theorem (existence of Auerbach bases).** Every finite-dimensional normed space `E`
over `𝕜 ∈ {ℝ, ℂ}` of dimension `n = Module.finrank 𝕜 E` admits an Auerbach basis indexed by
`Fin n`. -/
theorem exists_isAuerbach_basis :
    ∃ b : Module.Basis (Fin (Module.finrank 𝕜 E)) 𝕜 E, b.IsAuerbach := by
  classical
  set n := Module.finrank 𝕜 E
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · let e : Module.Basis (Fin n) 𝕜 E := Module.finBasis 𝕜 E
    refine ⟨e, Module.Basis.isAuerbach_iff.2 ⟨fun i ↦ Fin.elim0 (hn0 ▸ i),
      fun i ↦ Fin.elim0 (hn0 ▸ i)⟩⟩
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
    have : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
    let e : Module.Basis (Fin n) 𝕜 E := Module.finBasis 𝕜 E
    let K : Set (Fin n → E) := Set.pi Set.univ fun _ ↦ closedBall (0 : E) 1
    have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1
    have hKne : K.Nonempty := ⟨0, fun _ _ ↦ mem_closedBall_zero_iff.2 (by simp)⟩
    let φ : (Fin n → E) → ℝ := fun u ↦ ‖e.continuousDet u‖
    have hφ : Continuous φ := e.continuousDet.cont.norm
    have hφ_apply : ∀ v, φ v = ‖e.det v‖ := fun v ↦ by simp [φ]
    obtain ⟨u, huK, hmax⟩ := hK.exists_isMaxOn hKne hφ.continuousOn
    -- Construct a normalized tuple `w` from `e` to show `e.det u ≠ 0`.
    let w : Fin n → E := fun i ↦ ((‖e i‖⁻¹ : ℝ) : 𝕜) • e i
    have he_pos : ∀ i, 0 < ‖e i‖ := fun i ↦ norm_pos_iff.2 (e.ne_zero i)
    have hwK : w ∈ K := by
      intro i _
      rw [mem_closedBall_zero_iff]
      simp [w, norm_smul, inv_mul_cancel₀ (he_pos i).ne']
    have hdet_w : e.det w = ∏ i : Fin n, ((‖e i‖⁻¹ : ℝ) : 𝕜) := by
      rw [e.det_apply]
      have hmat : e.toMatrix w = Matrix.diagonal fun i ↦ ((‖e i‖⁻¹ : ℝ) : 𝕜) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [w, Module.Basis.toMatrix_apply, Module.Basis.repr_self]
        · simp [w, Module.Basis.toMatrix_apply, Module.Basis.repr_self, hij]
      rw [hmat, Matrix.det_diagonal]
    have hφw_pos : 0 < φ w := by
      rw [hφ_apply, hdet_w, norm_prod]
      refine Finset.prod_pos fun i _ ↦ ?_
      simp [he_pos i]
    have hdet_u_ne : e.det u ≠ 0 := by
      intro h0
      have hle : φ w ≤ φ u := hmax hwK
      rw [hφ_apply, hφ_apply, h0, norm_zero] at hle
      exact (hφ_apply w ▸ hφw_pos).not_ge hle
    have hbasis_u := (e.is_basis_iff_det (v := u)).2 (isUnit_iff_ne_zero.2 hdet_u_ne)
    let b : Module.Basis (Fin n) 𝕜 E := Module.Basis.mk hbasis_u.1 hbasis_u.2.ge
    have hb_apply : ∀ i, b i = u i := fun i ↦ Module.Basis.mk_apply hbasis_u.1 hbasis_u.2.ge i
    have hb_le_one : ∀ i, ‖b i‖ ≤ 1 := fun i ↦ by
      rw [hb_apply i]
      exact mem_closedBall_zero_iff.1 (huK i (mem_univ i))
    -- Identify `b.coord i y` with `e.det (Function.update u i y) / e.det u`.
    have hcoord_det : ∀ (i : Fin n) (y : E),
        b.coord i y * e.det u = e.det (Function.update u i y) := by
      intro i y
      have hy : y = ∑ j, b.repr y j • u j := by
        conv_lhs => rw [← b.sum_repr y]
        simp_rw [hb_apply]
      conv_rhs => rw [hy]
      change b.coord i y * e.det u =
        e.det.toMultilinearMap (Function.update u i (∑ j, b.repr y j • u j))
      rw [MultilinearMap.map_update_sum]
      have hsingle : ∑ j : Fin n, e.det.toMultilinearMap (Function.update u i (b.repr y j • u j)) =
          e.det.toMultilinearMap (Function.update u i (b.repr y i • u i)) := by
        refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
        rw [MultilinearMap.map_update_smul]
        change b.repr y j • e.det (Function.update u i (u j)) = 0
        have heq : Function.update u i (u j) i = Function.update u i (u j) j := by
          rw [Function.update_self, Function.update_of_ne hji]
        rw [e.det.map_eq_zero_of_eq _ heq hji.symm, smul_zero]
      rw [hsingle, MultilinearMap.map_update_smul, Function.update_eq_self]
      change b.coord i y * e.det u = b.repr y i • e.det u
      rw [Module.Basis.coord_apply, smul_eq_mul]
    have hcoord_norm_le : ∀ i, ‖(b.coord i).toContinuousLinearMap‖ ≤ 1 := by
      intro i
      refine ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one fun y hy ↦ ?_
      have hupdK : Function.update u i y ∈ K := by
        intro j _
        by_cases hji : j = i
        · subst hji
          simpa [mem_closedBall_zero_iff] using hy.le
        · simpa [hji] using huK j (mem_univ j)
      have hle : φ (Function.update u i y) ≤ φ u := hmax hupdK
      rw [hφ_apply, hφ_apply, ← hcoord_det i y, norm_mul] at hle
      have hpos : 0 < ‖e.det u‖ := norm_pos_iff.2 hdet_u_ne
      exact le_of_mul_le_mul_right (by simpa using hle) hpos
    refine ⟨b, Module.Basis.isAuerbach_iff.2 ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
    · refine le_antisymm (hb_le_one i) ?_
      have hself : ((b.coord i).toContinuousLinearMap) (b i) = 1 := by
        simp [Module.Basis.coord_apply]
      have h1 : (1 : ℝ) ≤ ‖(b.coord i).toContinuousLinearMap‖ * ‖b i‖ := by
        calc (1 : ℝ) = ‖((b.coord i).toContinuousLinearMap) (b i)‖ := by rw [hself, norm_one]
          _ ≤ ‖(b.coord i).toContinuousLinearMap‖ * ‖b i‖ := ContinuousLinearMap.le_opNorm _ _
      nlinarith [hcoord_norm_le i, norm_nonneg (b i)]
    · refine le_antisymm (hcoord_norm_le i) ?_
      have hself : ((b.coord i).toContinuousLinearMap) (b i) = 1 := by
        simp [Module.Basis.coord_apply]
      have h1 : (1 : ℝ) ≤ ‖(b.coord i).toContinuousLinearMap‖ * ‖b i‖ := by
        calc (1 : ℝ) = ‖((b.coord i).toContinuousLinearMap) (b i)‖ := by rw [hself, norm_one]
          _ ≤ ‖(b.coord i).toContinuousLinearMap‖ * ‖b i‖ := ContinuousLinearMap.le_opNorm _ _
      nlinarith [hb_le_one i, norm_nonneg ((b.coord i).toContinuousLinearMap)]

end Existence

end TauCeti

namespace Submodule

section Ambient

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Hahn–Banach extension of Auerbach bases from subspaces.** For every finite-dimensional
subspace `M` of a normed `𝕜`-vector space `X` over `𝕜 ∈ {ℝ, ℂ}` of dimension
`n = Module.finrank 𝕜 M`, there exist an Auerbach basis `b` of `M` indexed by `Fin n` and ambient
continuous linear functionals `φ : Fin n → StrongDual 𝕜 X` extending the coordinate functionals of
`b` such that `(fun i ↦ (b i : X), φ)` is an Auerbach system in `X`. -/
theorem exists_isAuerbachSystem (M : Submodule 𝕜 X) [FiniteDimensional 𝕜 M] :
    ∃ (b : Module.Basis (Fin (Module.finrank 𝕜 M)) 𝕜 M)
      (φ : Fin (Module.finrank 𝕜 M) → StrongDual 𝕜 X),
      b.IsAuerbach ∧ (∀ i (y : M), φ i y = b.coord i y) ∧
      TauCeti.IsAuerbachSystem (fun i ↦ (b i : X)) φ := by
  obtain ⟨b, hb⟩ := TauCeti.exists_isAuerbach_basis (𝕜 := 𝕜) (E := M)
  choose φ hφ hφ_norm using fun i ↦
    exists_extension_norm_eq M ((b.coord i).toContinuousLinearMap)
  refine ⟨b, φ, hb, fun i y ↦ hφ i y, ?_⟩
  refine TauCeti.isAuerbachSystem_iff.2 ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · rw [Submodule.norm_coe, hb.norm_apply i]
  · rw [hφ_norm i, hb.norm_coord i]
  · rw [hφ i (b j)]
    exact hb.isAuerbachSystem.apply i j

/-- **Taylor–Foguel finite-dimensional projection bound (retraction form).** Every
finite-dimensional subspace `M` of a normed `𝕜`-vector space `X` over `𝕜 ∈ {ℝ, ℂ}` admits a
continuous linear retraction `P : X →L[𝕜] M` with `P y = y` for all `y ∈ M` and
`‖P‖ ≤ Module.finrank 𝕜 M`. -/
theorem exists_projection_norm_le_finrank (M : Submodule 𝕜 X) [FiniteDimensional 𝕜 M] :
    ∃ P : X →L[𝕜] M, (∀ y : M, P y = y) ∧ ‖P‖ ≤ Module.finrank 𝕜 M := by
  obtain ⟨b, φ, hb, hφ, hsys⟩ := M.exists_isAuerbachSystem
  let P : X →L[𝕜] M := ∑ i, (φ i).smulRight (b i)
  refine ⟨P, fun y ↦ ?_, ?_⟩
  · simp only [P, _root_.sum_apply, ContinuousLinearMap.smulRight_apply, hφ]
    exact b.sum_repr y
  · refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg _) fun x ↦ ?_
    simp only [P, _root_.sum_apply, ContinuousLinearMap.smulRight_apply]
    calc ‖∑ i, φ i x • b i‖
        ≤ ∑ i, ‖φ i x • b i‖ := norm_sum_le _ _
      _ = ∑ i, ‖φ i x‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, hb.norm_apply i, mul_one]
      _ ≤ ∑ _i : Fin (Module.finrank 𝕜 M), ‖x‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simpa [hsys.norm_right i] using (φ i).le_opNorm x
      _ = (Module.finrank 𝕜 M : ℝ) * ‖x‖ := by simp

/-- **Taylor–Foguel finite-dimensional projection bound (idempotent endomorphism form).** Every
finite-dimensional subspace `M` of a normed `𝕜`-vector space `X` over `𝕜 ∈ {ℝ, ℂ}` is the range of
an idempotent continuous linear operator `Q : X →L[𝕜] X` (`Q^2 = Q`) satisfying `‖Q‖ ≤ dim M`. -/
theorem exists_isIdempotentElem_range_eq_norm_le_finrank (M : Submodule 𝕜 X)
    [FiniteDimensional 𝕜 M] :
    ∃ Q : X →L[𝕜] X, IsIdempotentElem Q ∧ LinearMap.range Q.toLinearMap = M ∧
      ‖Q‖ ≤ Module.finrank 𝕜 M := by
  obtain ⟨P, hP, hPnorm⟩ := M.exists_projection_norm_le_finrank
  let Q : X →L[𝕜] X := M.subtypeL.comp P
  refine ⟨Q, ContinuousLinearMap.ext fun x ↦ by simp [Q, hP (P x)], ?_, ?_⟩
  · ext x
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Q, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply]
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ (P y).property, fun hx ↦ ⟨x, congrArg Subtype.val (hP ⟨x, hx⟩)⟩⟩
  · calc ‖Q‖ ≤ ‖M.subtypeL‖ * ‖P‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖P‖ := by
        gcongr
        exact M.subtypeₗᵢ.norm_toContinuousLinearMap_le
      _ = ‖P‖ := one_mul _
      _ ≤ Module.finrank 𝕜 M := hPnorm

end Ambient

end Submodule

namespace TauCeti

/-- Every infinite-dimensional inner product space `H` over `ℝ` or `ℂ` contains an orthonormal
family of any finite length `n`. -/
theorem exists_orthonormal_fin_of_not_finiteDimensional {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (hH : ¬FiniteDimensional 𝕜 H) (n : ℕ) :
    ∃ v : Fin n → H, Orthonormal 𝕜 v := by
  have hrank : (n : Cardinal) ≤ Module.rank 𝕜 H :=
    Cardinal.natCast_lt_aleph0.le.trans <| by
      by_contra! hlt
      exact hH (Module.rank_lt_aleph0_iff.1 hlt)
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_rank hrank
  let M : Submodule 𝕜 H := Submodule.span 𝕜 (Set.range f)
  have : FiniteDimensional 𝕜 M := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range f)
  let b : OrthonormalBasis (Fin n) 𝕜 M :=
    (stdOrthonormalBasis 𝕜 M).reindex (finCongr (by rw [finrank_span_eq_card hf, Fintype.card_fin]))
  exact ⟨fun i ↦ (b i : H), orthonormal_iff_ite.2 fun i j ↦ by
    simpa using orthonormal_iff_ite.1 b.orthonormal i j⟩

section Witnesses

/-- **Positive non-vacuity witness.** The standard orthonormal basis of `EuclideanSpace ℝ (Fin 2)`
is an Auerbach basis. -/
theorem exists_isAuerbach_euclideanSpace_fin_two :
    ∃ b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)), b.IsAuerbach := by
  let e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℝ
  refine ⟨e.toBasis, Module.Basis.isAuerbach_iff.2 ⟨fun i ↦ e.orthonormal.1 i, fun i ↦ ?_⟩⟩
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    have hcoord : (e.toBasis.coord i).toContinuousLinearMap x = x i := by
      simp [e, EuclideanSpace.basisFun_repr]
    rw [hcoord, one_mul]
    exact PiLp.norm_apply_le x i
  · have hself : ((e.toBasis.coord i).toContinuousLinearMap) (e i) = 1 := by
      simp [Module.Basis.coord_apply]
    calc (1 : ℝ) = ‖((e.toBasis.coord i).toContinuousLinearMap) (e i)‖ := by rw [hself, norm_one]
      _ ≤ ‖(e.toBasis.coord i).toContinuousLinearMap‖ * ‖e i‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖(e.toBasis.coord i).toContinuousLinearMap‖ := by rw [e.orthonormal.1 i, mul_one]

/-- **Negative non-tautology witness.** `EuclideanSpace ℝ (Fin 2)` admits a basis that is *not* an
Auerbach basis (scaling the first standard basis vector by `2` violates the unit-norm law). -/
theorem exists_not_isAuerbach_euclideanSpace_fin_two :
    ∃ b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)), ¬ b.IsAuerbach := by
  let e : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let u : Fin 2 → ℝˣ := fun i ↦ if i = 0 then Units.mk0 2 two_ne_zero else 1
  refine ⟨e.unitsSMul u, fun hb ↦ ?_⟩
  have h0 : ‖(e.unitsSMul u) 0‖ = 1 := hb.norm_apply 0
  have he0 : ‖e 0‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0
  rw [Module.Basis.unitsSMul_apply, Units.smul_def, norm_smul] at h0
  simp [u, he0] at h0

end Witnesses

end TauCeti
