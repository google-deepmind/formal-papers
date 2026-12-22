module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PaperLib.Analysis.Convex.Majorization
public import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
public import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Basic

import PaperLib.Analysis.Matrix.Interlacing
import PaperLib.Analysis.Matrix.PosSemidefProjection
import PaperLib.Analysis.Matrix.UnitarilyInvariantNorm
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Gauge
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Wielandt Flag Theorem, Lidskii's Inequality, Mirsky's Bound, and Li–Tsing Best Approximation

For symmetric operators and Hermitian matrices over `[RCLike 𝕜]` (`ℝ` or `ℂ`), this module
establishes:

1. **Wielandt's extremal trace characterization (1955, Theorem 2)**:
   For a symmetric operator `T` on a finite-dimensional inner product space `E`, strictly
   increasing eigen-indices `0 ≤ i₀ < ⋯ < i_{k-1} < n`, and an antitone subspace flag
   `W₀ ≥ ⋯ ≥ W_{k-1}` with `finrank 𝕜 (W r) = n - iᵣ`, there exists an orthonormal family
   `(v r)` with `v r ∈ W r` satisfying `∑ r, λ_{iᵣ}(T) ≤ ∑ r, re ⟪T (v r), v r⟫`.
2. **Lidskii's eigenvalue majorization inequality**:
   For Hermitian matrices `A, B : Matrix ι ι 𝕜` and any strict index tuple `idx : Fin k → Fin |ι|`,
   `∑ r, λ_{idx r}(A + B) ≤ ∑ r, λ_{idx r}(A) + ∑_{j < k} λ_j(B)`, together with the dual
   lower bound.
3. **Mirsky's unitarily invariant norm inequality for Hermitian matrices**:
   `decSort |λ(A) - λ(B)|` is weakly submajorized by the singular values of `A - B`, so
   `N (diag (λ(A) - λ(B))) ≤ N (A - B)` for every unitarily invariant seminorm `N`.
4. **Hermitian Li–Tsing nearest-matrix theorem**:
   For a nonempty closed antitone spectrum set `Y ⊆ Fin n → ℝ`, any Hermitian matrix
   `A = Uᴴ diag(a) U` (`Antitone a`) has a nearest element `Uᴴ diag(b) U` (`b ∈ Y`) in the
   unitary orbit `S_Y = {Vᴴ diag(x) V | V ∈ U(n), x ∈ Y}` with respect to any unitarily
   invariant seminorm `N`.
5. **Non-vacuity and sharpness witnesses (`Fin 2`)**:
   Strict inequality in Lidskii's bound and failure of Mirsky's diagonal bound without antitone
   ordering.

## Main declarations

- `LinearMap.IsSymmetric.exists_orthonormal_mem_flag_sum_eigenvalues_le`
- `Matrix.IsHermitian.sum_eigenvalues₀_add_le_sum_add`
- `Matrix.IsHermitian.le_sum_eigenvalues₀_add`
- `Matrix.IsHermitian.isWeaklyMajorizedBy_abs_eigenvalues₀_sub_singularValues`
- `Matrix.IsHermitian.unitarilyInvariantSeminorm_diagonal_eigenvalues₀_sub_le`
- `Matrix.IsHermitian.exists_unitarilyInvariantSeminorm_nearest_diagonal_spectrum`
- `Matrix.exists_strict_lidskii_witness_fin_two`
- `Matrix.exists_non_antitone_fails_mirsky_fin_two`

## References

* Tim Zander, Jürgen Beyerer, *The Mueller matrix cone and its application to filtering*,
  arXiv:1910.12653 (2019) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Module InnerProductSpace
open scoped ComplexOrder InnerProductSpace Matrix

/-! ### 1. Wielandt's Extremal Trace Flag Theorem -/

namespace LinearMap.IsSymmetric

section SubmoduleHelpers

private lemma finrank_comap_subtype_eq {𝕜 E : Type*} [DivisionRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] (V W : Submodule 𝕜 E) :
    finrank 𝕜 ↥(W.comap V.subtype) = finrank 𝕜 ↥(W ⊓ V) := by
  have heq : (W.comap V.subtype).map V.subtype = W ⊓ V := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_comm]
  rw [← heq]
  exact (Submodule.equivMapOfInjective V.subtype (Submodule.injective_subtype V)
    (W.comap V.subtype)).finrank_eq

private lemma exists_le_finrank_eq {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {A B : Submodule 𝕜 E} (hAB : A ≤ B) {d : ℕ}
    (hd1 : finrank 𝕜 A ≤ d) (hd2 : d ≤ finrank 𝕜 B) :
    ∃ C : Submodule 𝕜 E, A ≤ C ∧ C ≤ B ∧ finrank 𝕜 C = d := by
  let A' : Submodule 𝕜 B := A.comap B.subtype
  have hA'_dim : finrank 𝕜 A' = finrank 𝕜 A := by
    rw [finrank_comap_subtype_eq, inf_of_le_left hAB]
  obtain ⟨K', hK'⟩ := Submodule.exists_isCompl A'
  have hdim_sum : finrank 𝕜 A' + finrank 𝕜 K' = finrank 𝕜 B :=
    Submodule.finrank_add_eq_of_isCompl hK'
  have hk_le : d - finrank 𝕜 A ≤ finrank 𝕜 K' := by omega
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hk_le
  let L' : Submodule 𝕜 B := Submodule.span 𝕜 (Set.range fun i ↦ (v i : B))
  have hv_B : LinearIndependent 𝕜 (fun i ↦ (v i : B)) :=
    hv.map' K'.subtype (Submodule.ker_subtype _)
  have hL'_le : L' ≤ K' := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (v i).property)
  have hL'_dim : finrank 𝕜 L' = d - finrank 𝕜 A := by
    rw [finrank_span_eq_card hv_B, Fintype.card_fin]
  have hdisj : Disjoint A' L' := hK'.disjoint.mono_right hL'_le
  let C' : Submodule 𝕜 B := A' ⊔ L'
  have hC'_dim : finrank 𝕜 C' = d := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq A' L'
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hsup
    dsimp [C']
    omega
  refine ⟨C'.map B.subtype, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨⟨x, hAB hx⟩, Submodule.mem_sup_left hx, rfl⟩
  · rintro _ ⟨y, _, rfl⟩
    exact y.property
  · rw [← (Submodule.equivMapOfInjective B.subtype (Submodule.injective_subtype B) C').finrank_eq]
    exact hC'_dim

private lemma exists_antitone_subflag {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
    ∀ {m : ℕ} (U : Fin m → Submodule 𝕜 E) (d : Fin m → ℕ),
      Antitone U → Antitone d → (∀ r, d r ≤ finrank 𝕜 (U r)) →
      ∃ W : Fin m → Submodule 𝕜 E,
        Antitone W ∧ (∀ r, W r ≤ U r) ∧ (∀ r, finrank 𝕜 (W r) = d r)
  | 0, _, _, _, _, _ => ⟨Fin.elim0, fun i _ _ ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i⟩
  | 1, U, d, _, _, hdU => by
    have hbot : finrank 𝕜 (⊥ : Submodule 𝕜 E) ≤ d 0 := by
      rw [finrank_bot]; exact Nat.zero_le _
    obtain ⟨C, _, hCU, hCd⟩ :=
      exists_le_finrank_eq (A := (⊥ : Submodule 𝕜 E)) bot_le hbot (hdU 0)
    refine ⟨fun _ ↦ C, fun _ _ _ ↦ le_rfl, fun r ↦ ?_, fun r ↦ ?_⟩
    · fin_cases r; exact hCU
    · fin_cases r; exact hCd
  | m + 2, U, d, hU, hd, hdU => by
    let U' : Fin (m + 1) → Submodule 𝕜 E := fun r ↦ U r.succ
    let d' : Fin (m + 1) → ℕ := fun r ↦ d r.succ
    have hU' : Antitone U' := fun _ _ hij ↦ hU (Fin.succ_le_succ_iff.mpr hij)
    have hd' : Antitone d' := fun _ _ hij ↦ hd (Fin.succ_le_succ_iff.mpr hij)
    obtain ⟨W', hW'anti, hW'sub, hW'dim⟩ :=
      exists_antitone_subflag U' d' hU' hd' fun r ↦ hdU r.succ
    have hA_le_U0 : W' 0 ≤ U 0 :=
      (hW'sub 0).trans (hU (Fin.zero_le _))
    have hd_mono0 : finrank 𝕜 (W' 0) ≤ d 0 := by
      rw [hW'dim 0]
      exact hd (Fin.zero_le _)
    obtain ⟨W0, hW'0_le, hW0_le, hW0_dim⟩ := exists_le_finrank_eq hA_le_U0 hd_mono0 (hdU 0)
    let W : Fin (m + 2) → Submodule 𝕜 E := Fin.cons W0 W'
    refine ⟨W, ?_, ?_, ?_⟩
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact le_rfl
        | succ j' => exact (hW'anti (Fin.zero_le j')).trans hW'0_le
      | succ i' =>
        induction j using Fin.cases with
        | zero => exact absurd hij (Fin.succ_pos i').not_ge
        | succ j' => exact hW'anti (Fin.succ_le_succ_iff.mp hij)
    · intro r
      induction r using Fin.cases with
      | zero => exact hW0_le
      | succ r' => exact hW'sub r'
    · intro r
      induction r using Fin.cases with
      | zero => exact hW0_dim
      | succ r' => exact hW'dim r'

private def compressOp {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] E) (V : Submodule 𝕜 E) : V →ₗ[𝕜] V :=
  V.orthogonalProjectionOnto.toLinearMap ∘ₗ T ∘ₗ V.subtype

private lemma compressOp_inner {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] E) (V : Submodule 𝕜 E) (x y : V) :
    ⟪compressOp T V x, y⟫_𝕜 = ⟪T (x : E), (y : E)⟫_𝕜 := by
  simp only [compressOp, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Submodule.coe_subtype]
  have hadj : LinearMap.adjoint V.subtypeₗᵢ.toLinearMap =
      V.orthogonalProjectionOnto.toLinearMap := by
    simpa only [Submodule.subtypeₗᵢ_toLinearMap] using V.adjoint_subtype
  change ⟪(V.orthogonalProjectionOnto.toLinearMap) (T (x : E)), y⟫_𝕜 =
    ⟪T (x : E), V.subtypeₗᵢ y⟫_𝕜
  rw [← hadj, LinearMap.adjoint_inner_left]
  rfl

private lemma isSymmetric_compressOp {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (V : Submodule 𝕜 E) :
    (compressOp T V).IsSymmetric := fun x y ↦ by
  rw [compressOp_inner, hT (x : E) (y : E), ← inner_conj_symm (x : E) (T (y : E)),
    ← compressOp_inner, inner_conj_symm]

private lemma re_trace_eq_inner_add_re_trace_orthogonal {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {T : E →ₗ[𝕜] E} {n' : ℕ} {u : E} (hu : ‖u‖ = 1)
    (hn' : finrank 𝕜 (𝕜 ∙ u)ᗮ = n') (hn : finrank 𝕜 E = n' + 1) :
    RCLike.re (T.trace 𝕜 E) =
      RCLike.re ⟪T u, u⟫_𝕜 + RCLike.re ((compressOp T (𝕜 ∙ u)ᗮ).trace 𝕜 (𝕜 ∙ u)ᗮ) := by
  let V := (𝕜 ∙ u)ᗮ
  let bV : OrthonormalBasis (Fin n') 𝕜 V :=
    (stdOrthonormalBasis 𝕜 V).reindex (finCongr hn')
  let f : Option (Fin n') → E := fun
    | none => u
    | some j => (bV j : E)
  have hf_ortho : Orthonormal 𝕜 f := by
    refine orthonormal_iff_ite.mpr fun a b ↦ ?_
    match a, b with
    | none, none => simp [f, inner_self_eq_norm_sq_to_K, hu]
    | none, some j =>
      simp only [f, reduceCtorEq, ↓reduceIte]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (bV j).property
    | some i, none =>
      simp only [f, reduceCtorEq, ↓reduceIte]
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bV i).property
    | some i, some j =>
      simp only [f, Option.some.injEq]
      exact orthonormal_iff_ite.mp bV.orthonormal i j
  let b_lin : Basis (Option (Fin n')) 𝕜 E :=
    basisOfLinearIndependentOfCardEqFinrank hf_ortho.linearIndependent
      (by rw [Fintype.card_option, Fintype.card_fin, hn])
  let b : OrthonormalBasis (Option (Fin n')) 𝕜 E :=
    b_lin.toOrthonormalBasis (by simpa [b_lin] using hf_ortho)
  have hb_coe : ∀ x, b x = f x := fun x ↦ by
    simp [b, b_lin, Module.Basis.coe_toOrthonormalBasis]
  rw [T.trace_eq_sum_inner b, (compressOp T V).trace_eq_sum_inner bV, Fintype.sum_option]
  have hbV : ∀ j : Fin n', ⟪b (some j), T (b (some j))⟫_𝕜 =
      ⟪bV j, compressOp T V (bV j)⟫_𝕜 := fun j ↦ by
    rw [hb_coe (some j)]
    change ⟪(bV j : E), T (bV j : E)⟫_𝕜 = ⟪bV j, compressOp T V (bV j)⟫_𝕜
    rw [← inner_conj_symm (bV j : E) (T (bV j : E)), ← compressOp_inner, inner_conj_symm]
  have hnone : RCLike.re ⟪b none, T (b none)⟫_𝕜 = RCLike.re ⟪T u, u⟫_𝕜 := by
    rw [hb_coe none]
    change RCLike.re ⟪u, T u⟫_𝕜 = RCLike.re ⟪T u, u⟫_𝕜
    rw [← inner_conj_symm, RCLike.conj_re]
  simp_rw [map_add, map_sum, hnone, hbV]

end SubmoduleHelpers

/-- **Wielandt's extremal trace flag theorem (1955, Theorem 2)**: given a symmetric linear operator
`T` on an `n`-dimensional inner product space `E`, strictly increasing eigenvalue indices
`0 ≤ idx 0 < ⋯ < idx (k - 1) < n`, and an antitone subspace flag `W 0 ≥ ⋯ ≥ W (k - 1)` with
`finrank 𝕜 (W r) = n - (idx r : ℕ)`, there exists an orthonormal family `v : Fin k → E` with
`v r ∈ W r` for all `r` such that `∑ r, hT.eigenvalues hn (idx r) ≤ ∑ r, re ⟪T (v r), v r⟫_𝕜`. -/
theorem exists_orthonormal_mem_flag_sum_eigenvalues_le {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) :
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
      [FiniteDimensional 𝕜 E] {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n)
      {k : ℕ} {idx : Fin k → Fin n}, StrictMono idx → ∀ {W : Fin k → Submodule 𝕜 E},
      Antitone W → (∀ r : Fin k, finrank 𝕜 (W r) = n - (idx r : ℕ)) →
      ∃ v : Fin k → E, Orthonormal 𝕜 v ∧ (∀ r : Fin k, v r ∈ W r) ∧
        ∑ r : Fin k, hT.eigenvalues hn (idx r) ≤
          ∑ r : Fin k, RCLike.re ⟪T (v r), v r⟫_𝕜 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E _ _ _ T hT hn k idx hidx W hW_anti hW_dim
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact ⟨Fin.elim0, orthonormal_iff_ite.mpr fun i ↦ Fin.elim0 i,
        fun r ↦ Fin.elim0 r, by simp⟩
    have : NeZero k := ⟨hk_pos.ne'⟩
    let r0 : Fin k := ⟨0, hk_pos⟩
    let rlast : Fin k := ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩
    have hn_pos : 0 < n := (idx r0).pos
    by_cases h0 : 0 < (idx r0 : ℕ)
    · -- Case 1: `idx 0 > 0`. Compress `T` onto `W 0` (dimension `n - idx 0 < n`).
      let E' := W r0
      let n' := n - (idx r0 : ℕ)
      have hn' : finrank 𝕜 E' = n' := hW_dim r0
      have hn'_lt : n' < n := by omega
      let T' := compressOp T (W r0)
      have hT' : T'.IsSymmetric := isSymmetric_compressOp hT (W r0)
      let idx' : Fin k → Fin n' := fun r ↦
        ⟨(idx r : ℕ) - (idx r0 : ℕ), by
          have := hidx.monotone (Fin.zero_le r)
          have := (idx r).isLt
          omega⟩
      have hidx' : StrictMono idx' := fun a b hab ↦ by
        have hle : (idx r0 : ℕ) ≤ (idx a : ℕ) := hidx.monotone (Fin.zero_le a)
        have hlt := hidx hab
        simp only [idx', Fin.lt_def] at hlt ⊢
        omega
      let W' : Fin k → Submodule 𝕜 E' := fun r ↦ (W r).comap (W r0).subtype
      have hW'_anti : Antitone W' := fun a b hab ↦ Submodule.comap_mono (hW_anti hab)
      have hW'_dim : ∀ r : Fin k, finrank 𝕜 (W' r) = n' - (idx' r : ℕ) := fun r ↦ by
        have hsub : W r ≤ W r0 := hW_anti (Fin.zero_le r)
        have hle0 : (idx r0 : ℕ) ≤ (idx r : ℕ) := hidx.monotone (Fin.zero_le r)
        rw [finrank_comap_subtype_eq, inf_of_le_left hsub, hW_dim r]
        simp only [idx', n']
        omega
      obtain ⟨v', hv'_ortho, hv'_mem, hv'_sum⟩ :=
        ih n' hn'_lt hT' hn' hidx' hW'_anti hW'_dim
      refine ⟨fun r ↦ (v' r : E), hv'_ortho.comp_linearIsometry (W r0).subtypeₗᵢ,
        fun r ↦ hv'_mem r, ?_⟩
      have h_inter : ∀ r : Fin k,
          hT.eigenvalues hn (idx r) ≤ hT'.eigenvalues hn' (idx' r) := fun r ↦ by
        have hm_le : n' ≤ n := Nat.sub_le n _
        have hcomp := hT.eigenvalues_le_eigenvalues_of_isometry' hT' hn hn' (W r0).subtypeₗᵢ
          (fun x ↦ compressOp_inner T (W r0) x x) hm_le (idx' r)
        have hcast : Fin.cast (Nat.add_sub_of_le hm_le) ((idx' r).addNat (n - n')) = idx r := by
          ext
          have hle0 : (idx r0 : ℕ) ≤ (idx r : ℕ) := hidx.monotone (Fin.zero_le r)
          simp only [Fin.val_cast, Fin.val_addNat, idx', n']
          have := (idx r0).isLt
          omega
        rwa [hcast] at hcomp
      have h_inner : ∀ r : Fin k,
          RCLike.re ⟪T' (v' r), v' r⟫_𝕜 = RCLike.re ⟪T (v' r : E), (v' r : E)⟫_𝕜 :=
        fun r ↦ congrArg RCLike.re (compressOp_inner T (W r0) (v' r) (v' r))
      calc ∑ r : Fin k, hT.eigenvalues hn (idx r)
          ≤ ∑ r : Fin k, hT'.eigenvalues hn' (idx' r) := Finset.sum_le_sum fun r _ ↦ h_inter r
        _ ≤ ∑ r : Fin k, RCLike.re ⟪T' (v' r), v' r⟫_𝕜 := hv'_sum
        _ = ∑ r : Fin k, RCLike.re ⟪T (v' r : E), (v' r : E)⟫_𝕜 :=
            Finset.sum_congr rfl fun r _ ↦ h_inner r
    · by_cases hlast : (idx rlast : ℕ) < n - 1
      · -- Case 2: `idx (k - 1) < n - 1`. Compress `T` onto the top `idx (k - 1) + 1` eigenspace.
        let n' : ℕ := (idx rlast : ℕ) + 1
        have hn'_lt : n' < n := by omega
        let sV : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < n'
        let V : Submodule 𝕜 E := (hT.eigenvectorBasis hn).spanIndices (sV : Set (Fin n))
        have hV_card : sV.card = n' := by
          have : sV = (Finset.Iic (idx rlast)) := by
            ext j
            simp only [sV, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic,
              Fin.le_def, n']
            omega
          rw [this, Fin.card_Iic]
        have hn' : finrank 𝕜 V = n' := by
          rw [OrthonormalBasis.finrank_spanIndices, hV_card]
        let T' := compressOp T V
        have hT' : T'.IsSymmetric := isSymmetric_compressOp hT V
        let eV : Fin n' ≃ {j : Fin n // (j : ℕ) < n'} :=
          { toFun := fun i ↦ ⟨⟨i.val, i.isLt.trans hn'_lt⟩, i.isLt⟩
            invFun := fun j ↦ ⟨j.val.val, j.property⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        let w : Fin n' → V := fun i ↦
          ⟨hT.eigenvectorBasis hn (eV i).val,
            OrthonormalBasis.mem_spanIndices_of_mem _
              (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eV i).property⟩))⟩
        have hw_ortho : Orthonormal 𝕜 w := by
          refine orthonormal_iff_ite.mpr fun a b ↦ ?_
          by_cases hab : a = b
          · subst hab
            have h1 := (hT.eigenvectorBasis hn).orthonormal.1 (eV a).val
            simp [w, h1]
          · simp only [hab, ↓reduceIte]
            exact (hT.eigenvectorBasis hn).orthonormal.2
              (fun h ↦ hab (eV.injective (Subtype.ext h)))
        let bw_lin : Basis (Fin n') 𝕜 V :=
          basisOfLinearIndependentOfCardEqFinrank hw_ortho.linearIndependent
            (by rw [Fintype.card_fin, hn'])
        let bw : OrthonormalBasis (Fin n') 𝕜 V :=
          bw_lin.toOrthonormalBasis (by simpa [bw_lin] using hw_ortho)
        have hbw_coe : ∀ i, bw i = w i := fun i ↦ by
          simp [bw, bw_lin, Module.Basis.coe_toOrthonormalBasis]
        have hbw_eig : ∀ i : Fin n',
            T' (bw i) = (hT.eigenvalues hn (eV i).val : 𝕜) • bw i := fun i ↦ by
          rw [hbw_coe i]
          apply Subtype.ext
          have hinv : T (hT.eigenvectorBasis hn (eV i).val) =
              (hT.eigenvalues hn (eV i).val : 𝕜) • hT.eigenvectorBasis hn (eV i).val :=
            hT.apply_eigenvectorBasis hn (eV i).val
          have hmem : (hT.eigenvalues hn (eV i).val : 𝕜) • hT.eigenvectorBasis hn (eV i).val ∈ V :=
            V.smul_mem _ (OrthonormalBasis.mem_spanIndices_of_mem _
              (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eV i).property⟩)))
          change (V.orthogonalProjectionOnto
            (T (hT.eigenvectorBasis hn (eV i).val)) : E) =
              ((hT.eigenvalues hn (eV i).val : 𝕜) • w i : E)
          rw [hinv, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hmem⟩]
        have hT'_eig : ∀ i : Fin n',
            hT'.eigenvalues hn' i = hT.eigenvalues hn (eV i).val := fun i ↦ by
          have heq := hT'.eigenvalues_eq_of_eigenbasis hn' bw.toBasis
            (fun a b hab ↦ hT.eigenvalues_antitone hn
              (show (eV a).val ≤ (eV b).val from Fin.mk_le_mk.mpr hab))
            (fun j ↦ by simpa using hbw_eig j)
          exact congrFun heq i
        let idx' : Fin k → Fin n' := fun r ↦
          ⟨(idx r : ℕ), by
            have := hidx.monotone (show r ≤ rlast from by
              rw [Fin.le_def]; exact Nat.le_sub_one_of_lt r.isLt)
            simp only [Fin.le_def] at this
            omega⟩
        have hidx' : StrictMono idx' := fun a b hab ↦ hidx hab
        let U' : Fin k → Submodule 𝕜 V := fun r ↦ (W r ⊓ V).comap V.subtype
        have hU'_anti : Antitone U' := fun a b hab ↦
          Submodule.comap_mono (inf_le_inf_right V (hW_anti hab))
        have hU'_dim : ∀ r : Fin k, n' - (idx' r : ℕ) ≤ finrank 𝕜 (U' r) := fun r ↦ by
          rw [finrank_comap_subtype_eq, inf_of_le_left inf_le_right]
          have hdim_sup : finrank 𝕜 ↥(W r ⊔ V) ≤ n := by
            rw [← hn]; exact Submodule.finrank_le _
          have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq (W r) V
          rw [hW_dim r, hn'] at hdim_sum
          simp only [idx']
          omega
        obtain ⟨W', hW'_anti, hW'_sub, hW'_dim⟩ := exists_antitone_subflag U'
          (fun r ↦ n' - (idx' r : ℕ)) hU'_anti
          (fun a b hab ↦ Nat.sub_le_sub_left (hidx'.monotone hab) n') hU'_dim
        obtain ⟨v', hv'_ortho, hv'_mem, hv'_sum⟩ :=
          ih n' hn'_lt hT' hn' hidx' hW'_anti hW'_dim
        refine ⟨fun r ↦ (v' r : E), hv'_ortho.comp_linearIsometry V.subtypeₗᵢ,
          fun r ↦ (hW'_sub r (hv'_mem r)).1, ?_⟩
        have h_eig : ∀ r : Fin k, hT.eigenvalues hn (idx r) = hT'.eigenvalues hn' (idx' r) :=
          fun r ↦ by
          rw [hT'_eig (idx' r)]
          congr 1
        have h_inner : ∀ r : Fin k,
            RCLike.re ⟪T' (v' r), v' r⟫_𝕜 = RCLike.re ⟪T (v' r : E), (v' r : E)⟫_𝕜 :=
          fun r ↦ congrArg RCLike.re (compressOp_inner T V (v' r) (v' r))
        calc ∑ r : Fin k, hT.eigenvalues hn (idx r)
            = ∑ r : Fin k, hT'.eigenvalues hn' (idx' r) :=
                Finset.sum_congr rfl fun r _ ↦ h_eig r
          _ ≤ ∑ r : Fin k, RCLike.re ⟪T' (v' r), v' r⟫_𝕜 := hv'_sum
          _ = ∑ r : Fin k, RCLike.re ⟪T (v' r : E), (v' r : E)⟫_𝕜 :=
              Finset.sum_congr rfl fun r _ ↦ h_inner r
      · -- Case 3: `idx 0 = 0` and `idx (k - 1) = n - 1`.
        have hidx0 : (idx r0 : ℕ) = 0 := by omega
        have hidxlast : (idx rlast : ℕ) = n - 1 := by
          have := (idx rlast).isLt
          omega
        have hWlast_pos : 0 < finrank 𝕜 (W rlast) := by
          rw [hW_dim rlast, hidxlast]; omega
        obtain ⟨u0_sub, hu0_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hWlast_pos
        let u0 : E := u0_sub.val
        have hu0_mem : u0 ∈ W rlast := u0_sub.property
        have hu0_ne' : u0 ≠ 0 := fun h ↦ hu0_ne (Subtype.ext h)
        let u : E := ((‖u0‖⁻¹ : ℝ) : 𝕜) • u0
        have hu_mem : u ∈ W rlast := (W rlast).smul_mem _ hu0_mem
        have hu_norm : ‖u‖ = 1 := by
          have hnz : ‖u0‖ ≠ 0 := norm_ne_zero_iff.mpr hu0_ne'
          rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ hnz]
        have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_pos) with hk1 | hk_ge2
        · -- `k = 1` and `n = 1`
          have hk1' : k = 1 := hk1.symm
          subst hk1'
          have hr0 : r0 = 0 := by ext; simp [r0]
          have hrl : rlast = 0 := by ext; simp [rlast]
          rw [hr0] at hidx0; rw [hrl] at hidxlast
          have hn1 : n = 1 := by omega
          subst hn1
          have hfin1 : RCLike.re (T.trace 𝕜 E) = RCLike.re ⟪T u, u⟫_𝕜 := by
            have hn' : finrank 𝕜 (𝕜 ∙ u)ᗮ = 0 := by
              rw [Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one hu_ne, hn]
            have htr := re_trace_eq_inner_add_re_trace_orthogonal (T := T) hu_norm hn' hn
            have h0_sub : Subsingleton (↥(𝕜 ∙ u)ᗮ) := finrank_zero_iff.mp hn'
            have hT'0 : compressOp T (𝕜 ∙ u)ᗮ = 0 := Subsingleton.elim _ _
            simpa [hT'0] using htr
          have htr_eig : RCLike.re (T.trace 𝕜 E) = hT.eigenvalues hn (idx 0) := by
            rw [hT.re_trace_eq_sum_eigenvalues hn, Fin.sum_univ_one]
            congr 1; exact Fin.ext hidx0.symm
          refine ⟨fun _ ↦ u, orthonormal_iff_ite.mpr fun a b ↦ ?_,
            fun r ↦ ?_, ?_⟩
          · fin_cases a; fin_cases b; simp [inner_self_eq_norm_sq_to_K, hu_norm]
          · fin_cases r; exact hu_mem
          · rw [Fin.sum_univ_one, Fin.sum_univ_one, ← htr_eig, hfin1]
        · -- `k ≥ 2`, `n ≥ 2`. Deflate onto `E' = (𝕜 ∙ u)ᗮ` of dimension `n' = n - 1`.
          let n' := n - 1
          have hn'_lt : n' < n := by omega
          let E' := (𝕜 ∙ u)ᗮ
          have hn' : finrank 𝕜 E' = n' := by
            rw [Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one hu_ne, hn]
          let T' := compressOp T E'
          have hT' : T'.IsSymmetric := isSymmetric_compressOp hT E'
          let k' := k - 1
          have hk' : k' + 1 = k := Nat.sub_add_cancel hk_pos
          let idx' : Fin k' → Fin n' := fun r ↦
            ⟨(idx (Fin.cast hk' r.castSucc) : ℕ), by
              have hlt : Fin.cast hk' r.castSucc < rlast := by
                rw [Fin.lt_def]; simp [rlast]; omega
              have hlt2 := hidx hlt
              rw [Fin.lt_def, hidxlast] at hlt2
              exact hlt2⟩
          have hidx' : StrictMono idx' := fun a b hab ↦
            hidx (Fin.lt_def.mpr (Fin.lt_def.mp hab))
          let W' : Fin k' → Submodule 𝕜 E' := fun r ↦
            (W (Fin.cast hk' r.castSucc)).comap E'.subtype
          have hW'_anti : Antitone W' := fun a b hab ↦
            Submodule.comap_mono (hW_anti (Fin.le_def.mpr (Fin.le_def.mp hab)))
          have hW'_dim : ∀ r : Fin k', finrank 𝕜 (W' r) = n' - (idx' r : ℕ) := fun r ↦ by
            let r_up : Fin k := Fin.cast hk' r.castSucc
            have hu_in_Wr : u ∈ W r_up :=
              hW_anti (Fin.le_def.mpr (by simp [r_up, rlast]; omega)) hu_mem
            have hsup : W r_up ⊔ E' = ⊤ := by
              have hle : E' ≤ W r_up ⊔ E' := le_sup_right
              have hu_sup : u ∈ W r_up ⊔ E' := Submodule.mem_sup_left hu_in_Wr
              have hspan_u : (𝕜 ∙ u) ≤ W r_up ⊔ E' :=
                Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_sup)
              have htop : (𝕜 ∙ u) ⊔ E' = ⊤ := Submodule.sup_orthogonal_of_hasOrthogonalProjection
              rw [eq_top_iff, ← htop]
              exact sup_le hspan_u hle
            have hlt_n' : (idx r_up : ℕ) < n' := (idx' r).isLt
            have hsum := Submodule.finrank_sup_add_finrank_inf_eq (W r_up) E'
            rw [hsup, finrank_top, hn, hW_dim r_up, hn'] at hsum
            rw [finrank_comap_subtype_eq]
            change finrank 𝕜 ↥(W r_up ⊓ E') = n' - (idx r_up : ℕ)
            omega
          obtain ⟨v', hv'_ortho, hv'_mem, hv'_sum⟩ :=
            ih n' hn'_lt hT' hn' hidx' hW'_anti hW'_dim
          let v : Fin k → E := fun r ↦
            if hr : (r : ℕ) < k' then (v' ⟨r.val, hr⟩ : E) else u
          have hv_ortho : Orthonormal 𝕜 v := by
            refine orthonormal_iff_ite.mpr fun a b ↦ ?_
            by_cases ha : (a : ℕ) < k' <;> by_cases hb : (b : ℕ) < k'
            · have h := orthonormal_iff_ite.mp hv'_ortho ⟨a.val, ha⟩ ⟨b.val, hb⟩
              simpa [Fin.ext_iff, v, ha, hb] using h
            · have hab : a ≠ b := by intro h; subst h; exact hb ha
              have hva : v a = (v' ⟨a.val, ha⟩ : E) := by simp [v, ha]
              have hvb : v b = u := by simp [v, hb]
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab), hva, hvb]
              exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (v' ⟨a.val, ha⟩).property
            · have hab : a ≠ b := by intro h; subst h; exact ha hb
              have hva : v a = u := by simp [v, ha]
              have hvb : v b = (v' ⟨b.val, hb⟩ : E) := by simp [v, hb]
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab), hva, hvb]
              exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (v' ⟨b.val, hb⟩).property
            · have hab : a = b := by ext; omega
              have hva : v a = u := by simp [v, ha]
              have hvb : v b = u := by simp [v, hb]
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd hab h), hva, hvb, inner_self_eq_norm_sq_to_K,
                hu_norm, RCLike.ofReal_one, one_pow]
          have hv_mem : ∀ r : Fin k, v r ∈ W r := fun r ↦ by
            by_cases hr : (r : ℕ) < k'
            · simp only [v, hr, ↓reduceDIte]
              simpa [W', Fin.ext_iff] using hv'_mem ⟨r.val, hr⟩
            · have hrlast : r = rlast := by ext; simp [rlast]; omega
              have hvr : v r = u := by simp [v, hr]
              rw [hvr, hrlast]
              exact hu_mem
          have htr := re_trace_eq_inner_add_re_trace_orthogonal (T := T) hu_norm hn'
            (by rw [hn]; omega)
          rw [hT.re_trace_eq_sum_eigenvalues hn, hT'.re_trace_eq_sum_eigenvalues hn'] at htr
          have h_inter : ∀ j : Fin n',
              hT'.eigenvalues hn' j ≤ hT.eigenvalues hn (Fin.castLE (Nat.sub_le n 1) j) :=
            fun j ↦ hT.eigenvalues_le_eigenvalues_of_isometry hT' hn hn' E'.subtypeₗᵢ
              (fun x ↦ by
                simpa [Submodule.coe_subtypeₗᵢ] using compressOp_inner T E' x x)
              (Nat.sub_le n 1) j
          let S_idx : Finset (Fin n') := Finset.univ.image idx'
          have hinj : Function.Injective idx' := hidx'.injective
          have hsum_idx' : ∑ j ∈ S_idx, hT'.eigenvalues hn' j =
              ∑ r : Fin k', hT'.eigenvalues hn' (idx' r) := by
            rw [Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
          let inc : Fin n' → Fin n := Fin.castLE (Nat.sub_le n 1)
          have hinc_inj : Function.Injective inc := Fin.castLE_injective _
          let T_idx : Finset (Fin n) := Finset.univ.image idx
          have hsum_T : ∑ i ∈ T_idx, hT.eigenvalues hn i =
              ∑ r : Fin k, hT.eigenvalues hn (idx r) := by
            rw [Finset.sum_image (fun a _ b _ hab ↦ hidx.injective hab)]
          have h_trace_T : ∑ i : Fin n, hT.eigenvalues hn i =
              ∑ r : Fin k, hT.eigenvalues hn (idx r) +
                ∑ i ∈ Finset.univ \ T_idx, hT.eigenvalues hn i := by
            rw [← hsum_T, Finset.sum_sdiff_eq_sub (Finset.subset_univ _)]
            ring
          have h_trace_T' : ∑ j : Fin n', hT'.eigenvalues hn' j =
              ∑ r : Fin k', hT'.eigenvalues hn' (idx' r) +
                ∑ j ∈ Finset.univ \ S_idx, hT'.eigenvalues hn' j := by
            rw [← hsum_idx', Finset.sum_sdiff_eq_sub (Finset.subset_univ _)]
            ring
          have hbij : Finset.image inc (Finset.univ \ S_idx) = Finset.univ \ T_idx := by
            ext i
            simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and,
              S_idx, T_idx, not_exists]
            constructor
            · rintro ⟨j, hj, rfl⟩ r hr
              have hr_lt : (r : ℕ) < k' := by
                by_contra hge
                have hrl : r = rlast := by ext; simp [rlast]; omega
                rw [hrl] at hr
                have := congrArg Fin.val hr
                rw [hidxlast] at this
                exact j.isLt.ne this.symm
              refine hj ⟨r.val, hr_lt⟩ ?_
              ext
              have := congrArg Fin.val hr
              simpa [idx', inc] using this
            · intro hi
              have hi_lt : (i : ℕ) < n' := by
                by_contra hge
                have hil : i = idx rlast := by ext; rw [hidxlast]; omega
                exact hi rlast hil.symm
              refine ⟨⟨i.val, hi_lt⟩, fun r hr ↦ hi (Fin.cast hk' r.castSucc) ?_, by ext; rfl⟩
              ext
              simpa [idx', inc] using congrArg Fin.val hr
          have hdiff_nonpos : ∑ j ∈ Finset.univ \ S_idx, hT'.eigenvalues hn' j ≤
              ∑ i ∈ Finset.univ \ T_idx, hT.eigenvalues hn i := by
            rw [← hbij, Finset.sum_image (fun a _ b _ hab ↦ hinc_inj hab)]
            exact Finset.sum_le_sum fun j _ ↦ h_inter j
          have h_eig_le : ∑ r : Fin k, hT.eigenvalues hn (idx r) ≤
              RCLike.re ⟪T u, u⟫_𝕜 + ∑ r : Fin k', hT'.eigenvalues hn' (idx' r) := by
            linarith
          have h_rhs : ∑ r : Fin k, RCLike.re ⟪T (v r), v r⟫_𝕜 =
              RCLike.re ⟪T u, u⟫_𝕜 + ∑ r : Fin k', RCLike.re ⟪T' (v' r), v' r⟫_𝕜 := by
            have hk_split : ∑ r : Fin k, RCLike.re ⟪T (v r), v r⟫_𝕜 =
                ∑ r : Fin k', RCLike.re ⟪T (v (Fin.cast hk' r.castSucc)),
                  v (Fin.cast hk' r.castSucc)⟫_𝕜 +
                RCLike.re ⟪T (v (Fin.cast hk' (Fin.last k'))),
                  v (Fin.cast hk' (Fin.last k'))⟫_𝕜 := by
              rw [← Fin.sum_univ_castSucc (fun r : Fin (k' + 1) ↦
                RCLike.re ⟪T (v (Fin.cast hk' r)), v (Fin.cast hk' r)⟫_𝕜)]
              exact Fintype.sum_equiv (finCongr hk'.symm) _ _ fun r ↦ by simp
            rw [hk_split]
            have hlast_v : v (Fin.cast hk' (Fin.last k')) = u := by
              simp only [v, Fin.val_cast, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
            have hcast_v : ∀ r : Fin k',
                RCLike.re ⟪T (v (Fin.cast hk' r.castSucc)), v (Fin.cast hk' r.castSucc)⟫_𝕜 =
                  RCLike.re ⟪T' (v' r), v' r⟫_𝕜 := fun r ↦ by
              have hr : (Fin.cast hk' r.castSucc : ℕ) < k' := by simp
              simp only [v, hr, ↓reduceDIte]
              exact congrArg RCLike.re (compressOp_inner T E' (v' r) (v' r)).symm
            rw [hlast_v, Finset.sum_congr rfl fun r _ ↦ hcast_v r]
            ring
          exact ⟨v, hv_ortho, hv_mem, by linarith⟩

end LinearMap.IsSymmetric

/-! ### 2. Lidskii's Inequality and Mirsky's Bound for Hermitian Matrices -/

namespace Matrix

section Lidskii

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- **Lidskii's inequality (upper form)**: for Hermitian matrices `A, B : Matrix ι ι 𝕜` and any
strictly increasing index map `idx : Fin k → Fin (Fintype.card ι)`:
`∑ r, (hA.add hB).eigenvalues₀ (idx r) ≤ ∑ r, hA.eigenvalues₀ (idx r) + ∑_{j < k} λ_j(B)`.
-/
theorem IsHermitian.sum_eigenvalues₀_add_le_sum_add
    {A B : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {k : ℕ} {idx : Fin k → Fin (Fintype.card ι)} (hidx : StrictMono idx) :
    ∑ r : Fin k, (hA.add hB).eigenvalues₀ (idx r) ≤
      ∑ r : Fin k, hA.eigenvalues₀ (idx r) +
        ∑ j ∈ Finset.univ.filter fun j : Fin (Fintype.card ι) ↦ (j : ℕ) < k,
          hB.eigenvalues₀ j := by
  let n := Fintype.card ι
  let TA := toEuclideanLin A
  let TB := toEuclideanLin B
  let TC := toEuclideanLin (A + B)
  have hTA : TA.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA
  have hTB : TB.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hB
  have hTC : TC.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr (hA.add hB)
  have hn : finrank 𝕜 (EuclideanSpace 𝕜 ι) = n := finrank_euclideanSpace
  let W : Fin k → Submodule 𝕜 (EuclideanSpace 𝕜 ι) := fun r ↦
    (hTA.eigenvectorBasis hn).spanIndices {j : Fin n | idx r ≤ j}
  have hW_anti : Antitone W := fun a b hab ↦
    OrthonormalBasis.spanIndices_mono _ fun _ hj ↦ (hidx.monotone hab).trans hj
  have hW_dim : ∀ r : Fin k, finrank 𝕜 (W r) = n - (idx r : ℕ) := fun r ↦ by
    have hs : ({j : Fin n | idx r ≤ j} : Set (Fin n)) = ↑(Finset.Ici (idx r)) := by
      ext j; simp
    rw [show W r = (hTA.eigenvectorBasis hn).spanIndices ↑(Finset.Ici (idx r)) from by simp [W, hs],
      OrthonormalBasis.finrank_spanIndices, Fin.card_Ici]
  obtain ⟨v, hv_ortho, hv_mem, hv_sum⟩ :=
    LinearMap.IsSymmetric.exists_orthonormal_mem_flag_sum_eigenvalues_le
      n hTC hn hidx hW_anti hW_dim
  have hA_bound : ∑ r : Fin k, RCLike.re ⟪TA (v r), v r⟫_𝕜 ≤
      ∑ r : Fin k, hA.eigenvalues₀ (idx r) := by
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hv1 : ‖v r‖ = 1 := hv_ortho.1 r
    have hle := hTA.re_inner_apply_self_le_of_mem_spanIndices hn
      (fun j hj ↦ hTA.eigenvalues_antitone hn hj) (hv_mem r)
    rw [hv1, one_pow, mul_one] at hle
    exact hle
  have hB_bound : ∑ r : Fin k, RCLike.re ⟪TB (v r), v r⟫_𝕜 ≤
      ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k, hB.eigenvalues₀ j := by
    simpa [IsHermitian.eigenvalues₀, Fintype.card_fin] using
      hTB.sum_re_inner_apply_self_le_sum_eigenvalues hn hv_ortho
  have hC_split : ∑ r : Fin k, RCLike.re ⟪TC (v r), v r⟫_𝕜 =
      ∑ r : Fin k, RCLike.re ⟪TA (v r), v r⟫_𝕜 +
        ∑ r : Fin k, RCLike.re ⟪TB (v r), v r⟫_𝕜 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hadd : TC (v r) = TA (v r) + TB (v r) := by
      simp [TC, TA, TB, map_add, LinearMap.add_apply]
    rw [hadd, inner_add_left, map_add]
  have hC_eig : ∀ r : Fin k, (hA.add hB).eigenvalues₀ (idx r) = hTC.eigenvalues hn (idx r) :=
    fun _ ↦ rfl
  simp_rw [hC_eig]
  linarith

private lemma eigenvalues₀_neg_eq {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (i : Fin (Fintype.card ι)) :
    hA.neg.eigenvalues₀ i = -hA.eigenvalues₀ i.rev := by
  rw [← hA.neg.eigenvaluesInc_rev_eq_eigenvalues₀ i, hA.eigenvaluesInc_neg,
    hA.eigenvaluesInc_rev_eq_eigenvalues₀]

/-- **Lidskii's inequality (lower form)**: for Hermitian matrices `A, B : Matrix ι ι 𝕜` and any
strictly increasing index map `idx : Fin k → Fin (Fintype.card ι)`,
`∑ r, hA.eigenvalues₀ (idx r) + ∑_{n - k ≤ j} hB.eigenvalues₀ j ≤`
`∑ r, (hA.add hB).eigenvalues₀ (idx r)`. -/
theorem IsHermitian.le_sum_eigenvalues₀_add
    {A B : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {k : ℕ} {idx : Fin k → Fin (Fintype.card ι)} (hidx : StrictMono idx) :
    ∑ r : Fin k, hA.eigenvalues₀ (idx r) +
        ∑ j ∈ Finset.univ.filter fun j : Fin (Fintype.card ι) ↦
          Fintype.card ι - k ≤ (j : ℕ), hB.eigenvalues₀ j ≤
      ∑ r : Fin k, (hA.add hB).eigenvalues₀ (idx r) := by
  let idx' : Fin k → Fin (Fintype.card ι) := fun r ↦ (idx r.rev).rev
  have hidx' : StrictMono idx' := fun a b hab ↦
    Fin.rev_lt_rev.mpr (hidx (Fin.rev_lt_rev.mpr hab))
  have hup := hA.neg.sum_eigenvalues₀_add_le_sum_add hB.neg hidx'
  have hC_eq : -(A + B) = (-A) + (-B) := neg_add A B
  have hsumC : ∑ r : Fin k, (hA.neg.add hB.neg).eigenvalues₀ (idx' r) =
      -∑ r : Fin k, (hA.add hB).eigenvalues₀ (idx r) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun r ↦ ?_
    have hcongr : (hA.neg.add hB.neg).eigenvalues₀ (idx' r) =
        (hA.add hB).neg.eigenvalues₀ (idx' r) := by
      congr 1; exact hC_eq.symm
    rw [hcongr, eigenvalues₀_neg_eq (hA.add hB)]
    simp [idx']
  have hsumA : ∑ r : Fin k, hA.neg.eigenvalues₀ (idx' r) =
      -∑ r : Fin k, hA.eigenvalues₀ (idx r) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun r ↦ ?_
    rw [eigenvalues₀_neg_eq hA]
    simp [idx']
  have hsumB : ∑ j ∈ Finset.univ.filter fun j : Fin (Fintype.card ι) ↦ (j : ℕ) < k,
      hB.neg.eigenvalues₀ j =
      -∑ j ∈ Finset.univ.filter fun j : Fin (Fintype.card ι) ↦
          Fintype.card ι - k ≤ (j : ℕ), hB.eigenvalues₀ j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ ↦ j.rev) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hj ⊢
      omega
    · intro a _ b _ hab
      exact Fin.rev_injective hab
    · intro j hj
      refine ⟨j.rev, ?_, Fin.rev_rev j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hj ⊢
      omega
    · intro j _
      exact eigenvalues₀_neg_eq hB j
  rw [hsumC, hsumA, hsumB] at hup
  linarith

end Lidskii

section Mirsky

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

private lemma card_filter_lt_le (n m : ℕ) :
    (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < m).card ≤ m := by
  have hinj : ∀ a ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m),
      ∀ b ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m),
        (a : ℕ) = b → a = b := fun _ _ _ _ h ↦ Fin.ext h
  have himg : (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < m).image
      (Fin.val : Fin n → ℕ) ⊆ Finset.range m := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  simpa [Finset.card_image_of_injOn hinj] using Finset.card_le_card himg

private lemma eigenvalues₀_le_add_posSemidef {A Q : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hQ : Q.PosSemidef) (i : Fin (Fintype.card ι)) :
    hA.eigenvalues₀ i ≤ (hA.add hQ.isHermitian).eigenvalues₀ i := by
  have hA' : (toEuclideanLin A).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA
  have hAQ' : (toEuclideanLin (A + Q)).IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr (hA.add hQ.isHermitian)
  exact hA'.eigenvalue_mono hAQ' finrank_euclideanSpace (fun x ↦ by
    rw [map_add, LinearMap.add_apply, inner_add_left, map_add]
    have hq : 0 ≤ RCLike.re ⟪toEuclideanLin Q x, x⟫_𝕜 := by
      have hquad : ⟪toEuclideanLin Q x, x⟫_𝕜 = star x.ofLp ⬝ᵥ Q *ᵥ x.ofLp := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply]
        simp only [dotProduct_mulVec, star_mulVec]
        rw [hQ.isHermitian.eq]
        exact dotProduct_comm _ _
      rw [hquad]
      exact hQ.re_dotProduct_nonneg x.ofLp
    linarith) i

private lemma eigenvalues₀_sum_abs_sub_le_kyFanSum {A B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (S : Finset (Fin (Fintype.card ι))) :
    ∑ i ∈ S, |hA.eigenvalues₀ i - hB.eigenvalues₀ i| ≤
      (toEuclideanLin (A - B)).kyFanSum S.card := by
  classical
  let C := A - B
  have hC : C.IsHermitian := hA.sub hB
  let P := hC.posSemidefPart
  let Q := hC.neg.posSemidefPart
  have hP : P.PosSemidef := hC.posSemidef_posSemidefPart
  have hQ : Q.PosSemidef := hC.neg.posSemidef_posSemidefPart
  have hPQ : P - Q = C := hC.posSemidefPart_sub_neg
  have hA_eq : A + Q = B + P := by
    calc A + Q = B + (A - B) + Q := by abel
      _ = B + (P - Q) + Q := by rw [show A - B = C from rfl, ← hPQ]
      _ = B + P := by abel
  let Sp := S.filter fun i ↦ hB.eigenvalues₀ i ≤ hA.eigenvalues₀ i
  let Sm := S.filter fun i ↦ hA.eigenvalues₀ i < hB.eigenvalues₀ i
  have hdisj_S : Disjoint Sp Sm := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Sp, Sm, Finset.mem_filter] at hi1 hi2
    linarith
  have hunion_S : Sp ∪ Sm = S := by
    ext i
    simp only [Sp, Sm, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hi
      rcases le_or_gt (hB.eigenvalues₀ i) (hA.eigenvalues₀ i) with hle | hlt
      · exact Or.inl ⟨hi, hle⟩
      · exact Or.inr ⟨hi, hlt⟩
  have hS_split : ∑ i ∈ S, |hA.eigenvalues₀ i - hB.eigenvalues₀ i| =
      ∑ i ∈ Sp, (hA.eigenvalues₀ i - hB.eigenvalues₀ i) +
        ∑ i ∈ Sm, (hB.eigenvalues₀ i - hA.eigenvalues₀ i) := by
    rw [← hunion_S, Finset.sum_union hdisj_S]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hi).2)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [abs_of_neg (sub_neg.mpr (Finset.mem_filter.mp hi).2), neg_sub]
  have hcard_sum : Sp.card + Sm.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj_S, hunion_S]
  have hSp_le : ∑ i ∈ Sp, (hA.eigenvalues₀ i - hB.eigenvalues₀ i) ≤
      ∑ j ∈ Finset.univ.filter fun j : Fin (Fintype.card ι) ↦ (j : ℕ) < Sp.card,
        hP.isHermitian.eigenvalues₀ j := by
    let ordP := Sp.orderEmbOfFin rfl
    have hle1 : ∑ i ∈ Sp, hA.eigenvalues₀ i ≤ ∑ i ∈ Sp, (hB.add hP.isHermitian).eigenvalues₀ i :=
      Finset.sum_le_sum fun i _ ↦ by
        calc hA.eigenvalues₀ i ≤ (hA.add hQ.isHermitian).eigenvalues₀ i :=
              eigenvalues₀_le_add_posSemidef hA hQ i
          _ = (hB.add hP.isHermitian).eigenvalues₀ i := by congr 1
    have hlid := hB.sum_eigenvalues₀_add_le_sum_add hP.isHermitian (idx := ordP) ordP.strictMono
    have hsum_ord1 : ∑ r : Fin Sp.card, (hB.add hP.isHermitian).eigenvalues₀ (ordP r) =
        ∑ i ∈ Sp, (hB.add hP.isHermitian).eigenvalues₀ i := by
      rw [← Finset.sum_coe_sort Sp]
      exact Fintype.sum_equiv (Sp.orderIsoOfFin rfl).toEquiv _ _ fun _ ↦ rfl
    have hsum_ord2 : ∑ r : Fin Sp.card, hB.eigenvalues₀ (ordP r) = ∑ i ∈ Sp, hB.eigenvalues₀ i := by
      rw [← Finset.sum_coe_sort Sp]
      exact Fintype.sum_equiv (Sp.orderIsoOfFin rfl).toEquiv _ _ fun _ ↦ rfl
    rw [hsum_ord1, hsum_ord2] at hlid
    rw [Finset.sum_sub_distrib]
    linarith
  have hSm_le : ∑ i ∈ Sm, (hB.eigenvalues₀ i - hA.eigenvalues₀ i) ≤
      ∑ j ∈ Finset.univ.filter fun j : Fin (Fintype.card ι) ↦ (j : ℕ) < Sm.card,
        hQ.isHermitian.eigenvalues₀ j := by
    let ordM := Sm.orderEmbOfFin rfl
    have hle1 : ∑ i ∈ Sm, hB.eigenvalues₀ i ≤ ∑ i ∈ Sm, (hA.add hQ.isHermitian).eigenvalues₀ i :=
      Finset.sum_le_sum fun i _ ↦ by
        calc hB.eigenvalues₀ i ≤ (hB.add hP.isHermitian).eigenvalues₀ i :=
              eigenvalues₀_le_add_posSemidef hB hP i
          _ = (hA.add hQ.isHermitian).eigenvalues₀ i := by congr 1; exact hA_eq.symm
    have hlid := hA.sum_eigenvalues₀_add_le_sum_add hQ.isHermitian (idx := ordM) ordM.strictMono
    have hsum_ord1 : ∑ r : Fin Sm.card, (hA.add hQ.isHermitian).eigenvalues₀ (ordM r) =
        ∑ i ∈ Sm, (hA.add hQ.isHermitian).eigenvalues₀ i := by
      rw [← Finset.sum_coe_sort Sm]
      exact Fintype.sum_equiv (Sm.orderIsoOfFin rfl).toEquiv _ _ fun _ ↦ rfl
    have hsum_ord2 : ∑ r : Fin Sm.card, hA.eigenvalues₀ (ordM r) = ∑ i ∈ Sm, hA.eigenvalues₀ i := by
      rw [← Finset.sum_coe_sort Sm]
      exact Fintype.sum_equiv (Sm.orderIsoOfFin rfl).toEquiv _ _ fun _ ↦ rfl
    rw [hsum_ord1, hsum_ord2] at hlid
    rw [Finset.sum_sub_distrib]
    linarith
  let Jp := Finset.univ.filter fun j : Fin (Fintype.card ι) ↦
    (j : ℕ) < Sp.card ∧ 0 < hC.eigenvalues₀ j
  let Jm := Finset.univ.filter fun j : Fin (Fintype.card ι) ↦
    (j : ℕ) < Sm.card ∧ 0 < hC.neg.eigenvalues₀ j
  have hP_sum : ∑ j ∈ Finset.univ.filter fun j : Fin (Fintype.card ι) ↦ (j : ℕ) < Sp.card,
      hP.isHermitian.eigenvalues₀ j = ∑ j ∈ Jp, hC.eigenvalues₀ j := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hlt : (j : ℕ) < Sp.card
    · by_cases hpos : 0 < hC.eigenvalues₀ j
      · simp [hlt, hpos, P, hC.eigenvalues₀_posSemidefPart j, max_eq_left hpos.le]
      · simp [hlt, hpos, P, hC.eigenvalues₀_posSemidefPart j, max_eq_right (not_lt.mp hpos)]
    · simp [hlt]
  have hQ_sum : ∑ j ∈ Finset.univ.filter fun j : Fin (Fintype.card ι) ↦ (j : ℕ) < Sm.card,
      hQ.isHermitian.eigenvalues₀ j = ∑ j ∈ Jm, hC.neg.eigenvalues₀ j := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hlt : (j : ℕ) < Sm.card
    · by_cases hpos : 0 < hC.neg.eigenvalues₀ j
      · simp [hlt, hpos, Q, hC.neg.eigenvalues₀_posSemidefPart j, max_eq_left hpos.le]
      · simp [hlt, hpos, Q, hC.neg.eigenvalues₀_posSemidefPart j, max_eq_right (not_lt.mp hpos)]
    · simp [hlt]
  let Jm' : Finset (Fin (Fintype.card ι)) := Jm.image Fin.rev
  have hdisj_J : Disjoint Jp Jm' := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rcases Finset.mem_image.mp hi2 with ⟨j, hj, rfl⟩
    have hp : 0 < hC.eigenvalues₀ j.rev := (Finset.mem_filter.mp hi1).2.2
    have hm : 0 < hC.neg.eigenvalues₀ j := (Finset.mem_filter.mp hj).2.2
    rw [eigenvalues₀_neg_eq hC j] at hm
    linarith
  have hQ_rev : ∑ j ∈ Jm, hC.neg.eigenvalues₀ j = ∑ i ∈ Jm', -hC.eigenvalues₀ i := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.rev_injective h)]
    exact Finset.sum_congr rfl fun j _ ↦ eigenvalues₀_neg_eq hC j
  let n := Fintype.card ι
  have hn : finrank 𝕜 (EuclideanSpace 𝕜 ι) = n := finrank_euclideanSpace
  let TC := toEuclideanLin C
  have hTC : TC.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hC
  let b := hTC.eigenvectorBasis hn
  let J := Jp ∪ Jm'
  let v : ↥J → EuclideanSpace 𝕜 ι := fun x ↦ b x.val
  let u : ↥J → EuclideanSpace 𝕜 ι := fun x ↦ if x.val ∈ Jp then b x.val else -b x.val
  have hv : Orthonormal 𝕜 v := b.orthonormal.comp _ Subtype.coe_injective
  have hu : Orthonormal 𝕜 u := by
    refine orthonormal_iff_ite.mpr fun x y ↦ ?_
    by_cases hxy : x = y
    · subst hxy
      by_cases hx : x.val ∈ Jp <;> simp [u, hx, b.orthonormal.1 x.val]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxy)]
      have hcoe : x.val ≠ y.val := fun h ↦ hxy (Subtype.ext h)
      have h0 : ⟪b x.val, b y.val⟫_𝕜 = 0 := b.orthonormal.2 hcoe
      by_cases hx : x.val ∈ Jp <;> by_cases hy : y.val ∈ Jp <;>
        simp [u, hx, hy, h0]
  have hky := TC.sum_re_inner_apply_le_kyFanSum u v hu hv
  have hsum_inner : ∑ x : ↥J, RCLike.re ⟪u x, TC (v x)⟫_𝕜 =
      ∑ j ∈ Jp, hC.eigenvalues₀ j + ∑ i ∈ Jm', -hC.eigenvalues₀ i := by
    have hterm : ∀ x : ↥J, RCLike.re ⟪u x, TC (v x)⟫_𝕜 =
        if x.val ∈ Jp then hC.eigenvalues₀ x.val else -hC.eigenvalues₀ x.val := fun x ↦ by
      have heig : TC (b x.val) = (hC.eigenvalues₀ x.val : 𝕜) • b x.val :=
        hTC.apply_eigenvectorBasis hn x.val
      have hbb : ⟪b x.val, b x.val⟫_𝕜 = 1 := by
        rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 x.val, RCLike.ofReal_one, one_pow]
      by_cases hx : x.val ∈ Jp
      · simp only [u, v, hx, ↓reduceIte, heig, inner_smul_right, hbb, mul_one, RCLike.ofReal_re]
      · simp only [u, v, hx, ↓reduceIte, heig, inner_neg_left, inner_smul_right, hbb]
        simp
    simp_rw [hterm]
    rw [Finset.sum_coe_sort J (fun i ↦ if i ∈ Jp then hC.eigenvalues₀ i else -hC.eigenvalues₀ i)]
    rw [Finset.sum_union hdisj_J]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
    · exact Finset.sum_congr rfl fun i hi ↦ by
        have hnot : i ∉ Jp := Finset.disjoint_right.mp hdisj_J hi
        simp [hnot]
  have hJp_card : Jp.card ≤ Sp.card :=
    (Finset.card_le_card fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩).trans
      (card_filter_lt_le _ _)
  have hJm_card : Jm.card ≤ Sm.card :=
    (Finset.card_le_card fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩).trans
      (card_filter_lt_le _ _)
  have hJ_card : Fintype.card ↥J ≤ S.card := by
    rw [Fintype.card_coe]
    calc J.card = Jp.card + Jm'.card := Finset.card_union_of_disjoint hdisj_J
      _ = Jp.card + Jm.card := by rw [Finset.card_image_of_injective _ Fin.rev_injective]
      _ ≤ Sp.card + Sm.card := add_le_add hJp_card hJm_card
      _ = S.card := hcard_sum
  have hky_mono : TC.kyFanSum (Fintype.card ↥J) ≤ TC.kyFanSum S.card := TC.kyFanSum_mono hJ_card
  linarith

/-- **Mirsky's inequality (weak majorization form)**: for Hermitian matrices `A, B : Matrix ι ι 𝕜`,
the decreasing rearrangement of `(|λ_i(A) - λ_i(B)|)` is weakly submajorized by the singular
values of `A - B`. -/
theorem IsHermitian.isWeaklyMajorizedBy_abs_eigenvalues₀_sub_singularValues
    {A B : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    TauCeti.IsWeaklyMajorizedBy
      (TauCeti.decSort fun i : Fin (Fintype.card ι) ↦ |hA.eigenvalues₀ i - hB.eigenvalues₀ i|)
      (fun i : Fin (Fintype.card ι) ↦ (toEuclideanLin (A - B)).singularValues i) := by
  let x : Fin (Fintype.card ι) → ℝ := fun i ↦ |hA.eigenvalues₀ i - hB.eigenvalues₀ i|
  let y : Fin (Fintype.card ι) → ℝ := fun i ↦ (toEuclideanLin (A - B)).singularValues i
  refine ⟨TauCeti.decSort_antitone x,
    fun _ _ hij ↦ (toEuclideanLin (A - B)).singularValues_antitone hij,
    fun i ↦ by rw [TauCeti.decSort_eq_comp_sortDesc]; exact abs_nonneg _,
    fun i ↦ (toEuclideanLin (A - B)).singularValues_nonneg i, fun k ↦ ?_⟩
  let T_k : Finset (Fin (Fintype.card ι)) :=
    Finset.univ.filter fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < k
  rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
  let S : Finset (Fin (Fintype.card ι)) := T_k.map (Tuple.sortDesc x).toEmbedding
  have hS_sum : ∑ i ∈ T_k, TauCeti.decSort x i = ∑ i ∈ S, x i := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [TauCeti.decSort_eq_comp_sortDesc]; rfl
  have hS_card : S.card = T_k.card := Finset.card_map _
  have hky := eigenvalues₀_sum_abs_sub_le_kyFanSum hA hB S
  rw [LinearMap.kyFanSum_def, hS_card] at hky
  have hT_le_n : T_k.card ≤ Fintype.card ι := by
    simpa using Finset.card_le_univ T_k
  have hT_le_k : T_k.card ≤ k := card_filter_lt_le _ _
  have hT_eq_min : T_k.card = min k (Fintype.card ι) := by
    have hbij : T_k = Finset.univ.filter fun i : Fin (Fintype.card ι) ↦
        (i : ℕ) < min k (Fintype.card ι) := by
      ext i
      simp only [T_k, Finset.mem_filter, Finset.mem_univ, true_and, lt_min_iff, i.isLt, and_true]
    have hmin_le : min k (Fintype.card ι) ≤ Fintype.card ι := min_le_right _ _
    have hbij2 : (Finset.univ.filter fun i : Fin (Fintype.card ι) ↦
        (i : ℕ) < min k (Fintype.card ι)) = Finset.univ.map (Fin.castLEEmb hmin_le) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply]
      exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hbij, hbij2, Finset.card_map, Finset.card_fin]
  have hsum_y : ∑ i ∈ Finset.range T_k.card, (toEuclideanLin (A - B)).singularValues i =
      ∑ i ∈ T_k, y i := by
    refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_range.mp hj).trans_le hT_le_n⟩)
      ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_range.mp hj).trans_le hT_le_k⟩
    · intro a _ b _ hab
      exact congrArg Fin.val hab
    · intro i hi
      have hlt : (i : ℕ) < T_k.card := by
        rw [hT_eq_min]
        exact lt_min (Finset.mem_filter.mp hi).2 i.isLt
      exact ⟨i.val, Finset.mem_range.mpr hlt, Fin.ext rfl⟩
    · intro _ _; rfl
  linarith

private lemma unitarilyInvariantSeminorm_diagonal_apply {d : ι → ℝ}
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι))
    (e : Fin (min (finrank 𝕜 (EuclideanSpace 𝕜 ι)) (finrank 𝕜 (EuclideanSpace 𝕜 ι))) ≃ ι) :
    N (toEuclideanLin (diagonal fun i ↦ (d i : 𝕜))) = N.gauge fun i ↦ d (e i) := by
  let D := toEuclideanLin (diagonal fun i ↦ (d i : 𝕜))
  let m := min (finrank 𝕜 (EuclideanSpace 𝕜 ι)) (finrank 𝕜 (EuclideanSpace 𝕜 ι))
  have hm : m = Fintype.card ι := by
    simp [m, finrank_euclideanSpace]
  let abs_d : Fin m → ℝ := fun i ↦ |d (e i)|
  let σ : Equiv.Perm (Fin m) := Tuple.sortDesc abs_d
  let π : Fin m ≃ ι := σ.trans e
  have hπ : Antitone fun k : Fin m ↦ ‖((d (π k) : ℝ) : 𝕜)‖ := by
    have hfun : (fun k : Fin m ↦ ‖((d (π k) : ℝ) : 𝕜)‖) = TauCeti.decSort abs_d := by
      ext k
      rw [TauCeti.decSort_eq_comp_sortDesc]
      simp [abs_d, π, σ]
    rw [hfun]
    exact TauCeti.decSort_antitone abs_d
  have htoLin : D = Matrix.toLin (EuclideanSpace.basisFun ι 𝕜).toBasis
      (EuclideanSpace.basisFun ι 𝕜).toBasis (diagonal fun i ↦ (d i : 𝕜)) := by
    dsimp only [D]
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  have hsing : ∀ k : Fin m, D.singularValues k = |d (π k)| := fun k ↦ by
    rw [htoLin]
    simpa [RCLike.norm_ofReal] using
      Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun ι 𝕜)
        (fun i ↦ (d i : 𝕜)) π hπ k
  rw [N.map_eq_gauge_singularValues D]
  have heq_abs : (fun k : Fin m ↦ D.singularValues k) = (fun k : Fin m ↦ |d (e k)|) ∘ σ := by
    ext k
    rw [hsing k]
    rfl
  rw [heq_abs, N.isSymmetricGauge_gauge.map_comp_perm σ,
    show (fun k : Fin m ↦ |d (e k)|) = |fun k : Fin m ↦ d (e k)| from rfl,
    N.isSymmetricGauge_gauge.map_abs]

/-- **Mirsky's inequality (unitarily invariant norm form)**: for Hermitian matrices
`A, B : Matrix ι ι 𝕜`, any bijection `e : Fin (Fintype.card ι) ≃ ι`, and any unitarily invariant
seminorm `N`, `N (diag (λ(A) - λ(B))) ≤ N (A - B)`. -/
theorem IsHermitian.unitarilyInvariantSeminorm_diagonal_eigenvalues₀_sub_le
    {A B : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (e : Fin (Fintype.card ι) ≃ ι)
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι)) :
    N (toEuclideanLin (diagonal fun i : ι ↦
        ((hA.eigenvalues₀ (e.symm i) - hB.eigenvalues₀ (e.symm i) : ℝ) : 𝕜))) ≤
      N (toEuclideanLin (A - B)) := by
  let m := min (finrank 𝕜 (EuclideanSpace 𝕜 ι)) (finrank 𝕜 (EuclideanSpace 𝕜 ι))
  have hm : m = Fintype.card ι := by simp [m, finrank_euclideanSpace]
  let em : Fin m ≃ ι := (finCongr hm).trans e
  have hdiag : N (toEuclideanLin (diagonal fun i : ι ↦
        ((hA.eigenvalues₀ (e.symm i) - hB.eigenvalues₀ (e.symm i) : ℝ) : 𝕜))) =
      N.gauge fun i : Fin m ↦
        TauCeti.decSort (fun j ↦ |hA.eigenvalues₀ j - hB.eigenvalues₀ j|) (finCongr hm i) := by
    rw [unitarilyInvariantSeminorm_diagonal_apply N em]
    let x : Fin (Fintype.card ι) → ℝ := fun j ↦ |hA.eigenvalues₀ j - hB.eigenvalues₀ j|
    let τ := Tuple.sortDesc x
    let τm : Equiv.Perm (Fin m) := (finCongr hm).trans (τ.trans (finCongr hm).symm)
    have h1 : (fun i : Fin m ↦ hA.eigenvalues₀ (e.symm (em i)) - hB.eigenvalues₀ (e.symm (em i))) =
        fun i : Fin m ↦ hA.eigenvalues₀ (finCongr hm i) - hB.eigenvalues₀ (finCongr hm i) := by
      ext i
      simp [em]
    rw [h1, ← N.isSymmetricGauge_gauge.map_abs]
    have h2 : (|fun i : Fin m ↦
          hA.eigenvalues₀ (finCongr hm i) - hB.eigenvalues₀ (finCongr hm i)|) ∘
        τm = fun i : Fin m ↦ TauCeti.decSort x (finCongr hm i) := by
      ext i
      rw [TauCeti.decSort_eq_comp_sortDesc]
      simp [x, τ, τm]
    rw [← h2, N.isSymmetricGauge_gauge.map_comp_perm]
  rw [hdiag, N.map_eq_gauge_singularValues (toEuclideanLin (A - B))]
  let g' : Seminorm ℝ (Fin (Fintype.card ι) → ℝ) :=
    N.gauge.comp (LinearMap.funLeft ℝ ℝ (finCongr hm))
  have hg' : g'.IsSymmetricGauge := N.isSymmetricGauge_gauge.comp_funLeft (finCongr hm)
  have h1 : (N.gauge fun i : Fin m ↦
      TauCeti.decSort (fun j ↦ |hA.eigenvalues₀ j - hB.eigenvalues₀ j|) (finCongr hm i)) =
      g' (TauCeti.decSort fun i ↦ |hA.eigenvalues₀ i - hB.eigenvalues₀ i|) := rfl
  have h2 : (N.gauge fun i : Fin m ↦ (toEuclideanLin (A - B)).singularValues ↑i) =
      g' (fun i ↦ (toEuclideanLin (A - B)).singularValues ↑i) := by
    simp only [g', Seminorm.comp_apply]; rfl
  rw [h1, h2]
  exact (hA.isWeaklyMajorizedBy_abs_eigenvalues₀_sub_singularValues hB).apply_le hg'

end Mirsky

section LiTsing

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma unitaryGroup_coe_inv {n : ℕ} (U : unitaryGroup (Fin n) 𝕜) :
    ((U⁻¹ : unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) =
      star (U : Matrix (Fin n) (Fin n) 𝕜) := by
  have h1 : (U : Matrix (Fin n) (Fin n) 𝕜) *
      ((U⁻¹ : unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) = 1 := by
    change ((U * U⁻¹ : unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) = 1
    rw [mul_inv_cancel, OneMemClass.coe_one]
  calc ((U⁻¹ : unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)
      = 1 * ((U⁻¹ : unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) := (one_mul _).symm
    _ = (star (U : Matrix (Fin n) (Fin n) 𝕜) * (U : Matrix (Fin n) (Fin n) 𝕜)) *
          ((U⁻¹ : unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) := by
        rw [Unitary.coe_star_mul_self U]
    _ = star (U : Matrix (Fin n) (Fin n) 𝕜) := by rw [mul_assoc, h1, mul_one]

private lemma isHermitian_unitary_conj_diagonal {n : ℕ}
    (U : unitaryGroup (Fin n) 𝕜) (d : Fin n → ℝ) :
    ((star (U : Matrix (Fin n) (Fin n) 𝕜)) * diagonal (fun i ↦ (d i : 𝕜)) *
      (U : Matrix (Fin n) (Fin n) 𝕜)).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, star_eq_conjTranspose,
    conjTranspose_conjTranspose, mul_assoc]
  congr 2
  exact isHermitian_diagonal_iff.mpr fun i ↦ RCLike.conj_ofReal _

private lemma diagonal_mulVec_single_basisFun {n : ℕ} (d : Fin n → ℝ) (j : Fin n) :
    diagonal (fun x ↦ (d x : 𝕜)) *ᵥ (EuclideanSpace.basisFun (Fin n) 𝕜 j).ofLp =
      (d j : 𝕜) • (EuclideanSpace.basisFun (Fin n) 𝕜 j).ofLp := by
  ext i
  simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply]
  by_cases hij : i = j <;> simp [hij]

private lemma eigenvalues₀_unitary_conj_diagonal {n : ℕ}
    (U : unitaryGroup (Fin n) 𝕜) {d : Fin n → ℝ} (hd : Antitone d)
    (i : Fin (Fintype.card (Fin n))) :
    (isHermitian_unitary_conj_diagonal (𝕜 := 𝕜) U d).eigenvalues₀ i =
      d (finCongr (Fintype.card_fin n) i) := by
  let B := (star (U : Matrix (Fin n) (Fin n) 𝕜)) * diagonal (fun j ↦ (d j : 𝕜)) *
    (U : Matrix (Fin n) (Fin n) 𝕜)
  have hB : B.IsHermitian := isHermitian_unitary_conj_diagonal U d
  let TB := toEuclideanLin B
  have hTB : TB.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hB
  let hm : finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = Fintype.card (Fin n) := finrank_euclideanSpace
  let eU : EuclideanSpace 𝕜 (Fin n) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin n) :=
    UnitaryGroup.toLinearIsometryEquiv U⁻¹
  let b0 : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
    (EuclideanSpace.basisFun (Fin n) 𝕜).map eU
  let b : OrthonormalBasis (Fin (Fintype.card (Fin n))) 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
    b0.reindex (finCongr (Fintype.card_fin n)).symm
  have hb_eig : ∀ k : Fin (Fintype.card (Fin n)),
      TB (b k) = (d (finCongr (Fintype.card_fin n) k) : 𝕜) • b k := fun k ↦ by
    let j := finCongr (Fintype.card_fin n) k
    have hbk : b k = eU (EuclideanSpace.basisFun (Fin n) 𝕜 j) := by
      simp [b, b0, j]
    rw [hbk]
    apply PiLp.ext
    intro r
    have hUe : (eU (EuclideanSpace.basisFun (Fin n) 𝕜 j)).ofLp =
        (star (U : Matrix (Fin n) (Fin n) 𝕜)) *ᵥ (EuclideanSpace.basisFun (Fin n) 𝕜 j).ofLp := by
      rw [UnitaryGroup.toLinearIsometryEquiv_apply, unitaryGroup_coe_inv]
    have hUmul : (U : Matrix (Fin n) (Fin n) 𝕜) * star (U : Matrix (Fin n) (Fin n) 𝕜) = 1 :=
      Unitary.coe_mul_star_self U
    have hB_mul : B * star (U : Matrix (Fin n) (Fin n) 𝕜) =
        star (U : Matrix (Fin n) (Fin n) 𝕜) * diagonal (fun x ↦ (d x : 𝕜)) := by
      simp only [B, mul_assoc, hUmul, mul_one]
    have hmulVec : B *ᵥ (eU (EuclideanSpace.basisFun (Fin n) 𝕜 j)).ofLp =
        (d j : 𝕜) • (eU (EuclideanSpace.basisFun (Fin n) 𝕜 j)).ofLp := by
      rw [hUe, mulVec_mulVec, hB_mul, ← mulVec_mulVec, diagonal_mulVec_single_basisFun, mulVec_smul]
    change (B *ᵥ (eU (EuclideanSpace.basisFun (Fin n) 𝕜 j)).ofLp) r =
      ((d j : 𝕜) • eU (EuclideanSpace.basisFun (Fin n) 𝕜 j)).ofLp r
    rw [hmulVec]
    rfl
  have heq := hTB.eigenvalues_eq_of_eigenbasis hm b.toBasis
    (fun a b hab ↦ hd (Fin.le_def.mp hab)) (fun k ↦ by simpa using hb_eig k)
  exact congrFun heq i

/-- **Hermitian Li–Tsing nearest-matrix theorem**: given a nonempty closed set
`Y ⊆ {x : Fin n → ℝ | Antitone x}`, a unitarily invariant seminorm `N`, a unitary matrix
`U : unitaryGroup (Fin n) 𝕜`, and an antitone tuple `a : Fin n → ℝ`, there exists `b ∈ Y`
such that `N (A - Uᴴ * diag(b) * U) ≤ N (A - Vᴴ * diag(x) * V)` for all `V ∈ U(n, 𝕜)` and
`x ∈ Y`, where `A = Uᴴ * diag(a) * U`. -/
theorem IsHermitian.exists_unitarilyInvariantSeminorm_nearest_diagonal_spectrum
    {n : ℕ} {Y : Set (Fin n → ℝ)} (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y)
    (hY_anti : ∀ x ∈ Y, Antitone x) (U : unitaryGroup (Fin n) 𝕜) {a : Fin n → ℝ}
    (ha : Antitone a)
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 (Fin n))
      (EuclideanSpace 𝕜 (Fin n))) :
    ∃ b ∈ Y, ∀ (V : unitaryGroup (Fin n) 𝕜) (x : Fin n → ℝ), x ∈ Y →
      N (toEuclideanLin ((star (U : Matrix (Fin n) (Fin n) 𝕜) *
          diagonal (fun i ↦ (a i : 𝕜)) * (U : Matrix (Fin n) (Fin n) 𝕜)) -
          (star (U : Matrix (Fin n) (Fin n) 𝕜) *
            diagonal (fun i ↦ (b i : 𝕜)) * (U : Matrix (Fin n) (Fin n) 𝕜)))) ≤
        N (toEuclideanLin ((star (U : Matrix (Fin n) (Fin n) 𝕜) *
          diagonal (fun i ↦ (a i : 𝕜)) * (U : Matrix (Fin n) (Fin n) 𝕜)) -
          (star (V : Matrix (Fin n) (Fin n) 𝕜) *
            diagonal (fun i ↦ (x i : 𝕜)) * (V : Matrix (Fin n) (Fin n) 𝕜)))) := by
  let A : Matrix (Fin n) (Fin n) 𝕜 :=
    star (U : Matrix (Fin n) (Fin n) 𝕜) * diagonal (fun i ↦ (a i : 𝕜)) *
      (U : Matrix (Fin n) (Fin n) 𝕜)
  have hA : A.IsHermitian := isHermitian_unitary_conj_diagonal U a
  have hU_dist : ∀ (x : Fin n → ℝ),
      N (toEuclideanLin (A - (star (U : Matrix (Fin n) (Fin n) 𝕜) *
          diagonal (fun i ↦ (x i : 𝕜)) * (U : Matrix (Fin n) (Fin n) 𝕜)))) =
        N (toEuclideanLin (diagonal fun i : Fin n ↦ ((a i - x i : ℝ) : 𝕜))) := fun x ↦ by
    have heq : A - (star (U : Matrix (Fin n) (Fin n) 𝕜) *
        diagonal (fun i ↦ (x i : 𝕜)) * (U : Matrix (Fin n) (Fin n) 𝕜)) =
        ((U⁻¹ : unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) *
          diagonal (fun i ↦ ((a i - x i : ℝ) : 𝕜)) * (U : Matrix (Fin n) (Fin n) 𝕜) := by
      simp only [A, unitaryGroup_coe_inv, ← sub_mul, ← mul_sub, diagonal_sub]
      congr 2; ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [heq]
    refine N.map_eq_of_singularValues_eq ?_
    rw [Matrix.singularValues_toEuclideanLin_mul_unitary,
      Matrix.singularValues_toEuclideanLin_unitary_mul]
  let φ : (Fin n → ℝ) → ℝ := fun x ↦
    N (toEuclideanLin (diagonal fun i : Fin n ↦ ((a i - x i : ℝ) : 𝕜)))
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · obtain ⟨b, hb⟩ := hY_ne
    refine ⟨b, hb, fun V x _ ↦ ?_⟩
    have hsub : Subsingleton (EuclideanSpace 𝕜 (Fin 0) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 0)) := by
      infer_instance
    rw [Subsingleton.elim (toEuclideanLin (_ - _)) 0,
      Subsingleton.elim (toEuclideanLin (_ - _)) 0]
  · by_cases hN0 : ∀ T, N T = 0
    · obtain ⟨b, hb⟩ := hY_ne
      exact ⟨b, hb, fun V x _ ↦ by rw [hN0, hN0]⟩
    · have hne : ∃ T, N T ≠ 0 := by
        by_contra h
        exact hN0 fun T ↦ by_contra fun ht ↦ h ⟨T, ht⟩
      have : NeZero n := ⟨hn_pos.ne'⟩
      let m := min (finrank 𝕜 (EuclideanSpace 𝕜 (Fin n))) (finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)))
      have hm : m = n := by simp [m]
      have : NeZero m := ⟨hm.symm ▸ hn_pos.ne'⟩
      let em : Fin m ≃ Fin n := finCongr hm
      have hφ_gauge : ∀ x : Fin n → ℝ, φ x = N.gauge fun i ↦ a (em i) - x (em i) := fun x ↦
        unitarilyInvariantSeminorm_diagonal_apply N em
      have hg_def : ∀ z : Fin m → ℝ, N.gauge z = 0 → z = 0 :=
        (N.eq_zero_iff_gauge).mp (N.forall_eq_zero_of_ne_zero hne)
      let c₀ : ℝ := N.gauge (Pi.single 0 1)
      have hc₀ : 0 < c₀ := N.isSymmetricGauge_gauge.pos_single_zero hg_def
      have hcoord : ∀ (x : Fin n → ℝ) (i : Fin n), |a i - x i| * c₀ ≤ φ x := fun x i ↦ by
        rw [hφ_gauge]
        simpa [em] using N.isSymmetricGauge_gauge.abs_mul_single_zero_le
          (fun j ↦ a (em j) - x (em j)) (em.symm i)
      have hφ_lip : ∀ x y : Fin n → ℝ, |φ x - φ y| ≤ (m : ℝ) * c₀ * ‖x - y‖ := fun x y ↦ by
        let Tx := toEuclideanLin (diagonal fun i : Fin n ↦ ((a i - x i : ℝ) : 𝕜))
        let Ty := toEuclideanLin (diagonal fun i : Fin n ↦ ((a i - y i : ℝ) : 𝕜))
        have hdiff_sub : Ty - Tx =
            toEuclideanLin (diagonal fun i : Fin n ↦ ((x i - y i : ℝ) : 𝕜)) := by
          rw [← map_sub, diagonal_sub]
          congr 1; ext i j
          by_cases hij : i = j <;> simp [hij]
        have htri1 :
            φ x - φ y ≤ N (toEuclideanLin (diagonal fun i : Fin n ↦ ((x i - y i : ℝ) : 𝕜))) := by
          have h1 : N Tx = N (Ty + (Tx - Ty)) := by rw [add_sub_cancel]
          have h2 : N (Ty + (Tx - Ty)) ≤ N Ty + N (Tx - Ty) := map_add_le_add N Ty (Tx - Ty)
          have h3 : N (Tx - Ty) = N (Ty - Tx) := by
            rw [← neg_sub Ty Tx, map_neg_eq_map N]
          change N Tx - N Ty ≤ _
          linarith [show N (Ty - Tx) =
              N (toEuclideanLin (diagonal fun i : Fin n ↦ ((x i - y i : ℝ) : 𝕜))) by
            rw [hdiff_sub]]
        have htri2 :
            φ y - φ x ≤ N (toEuclideanLin (diagonal fun i : Fin n ↦ ((x i - y i : ℝ) : 𝕜))) := by
          have h1 : N Ty = N (Tx + (Ty - Tx)) := by rw [add_sub_cancel]
          have h2 : N (Tx + (Ty - Tx)) ≤ N Tx + N (Ty - Tx) := map_add_le_add N Tx (Ty - Tx)
          change N Ty - N Tx ≤ _
          linarith [show N (Ty - Tx) =
              N (toEuclideanLin (diagonal fun i : Fin n ↦ ((x i - y i : ℝ) : 𝕜))) by
            rw [hdiff_sub]]
        have hN_bound : N (toEuclideanLin (diagonal fun i : Fin n ↦ ((x i - y i : ℝ) : 𝕜))) ≤
            (m : ℝ) * c₀ * ‖x - y‖ := by
          rw [unitarilyInvariantSeminorm_diagonal_apply N em]
          have hsum := N.isSymmetricGauge_gauge.apply_le_sum_abs_mul_single_zero
            (fun i ↦ x (em i) - y (em i))
          have hsum_le : ∑ i : Fin m, |x (em i) - y (em i)| ≤ (m : ℝ) * ‖x - y‖ := by
            calc ∑ i : Fin m, |x (em i) - y (em i)|
                ≤ ∑ _i : Fin m, ‖x - y‖ := Finset.sum_le_sum fun i _ ↦ by
                    simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) (em i)
              _ = (m : ℝ) * ‖x - y‖ := by simp
          calc N.gauge (fun i ↦ x (em i) - y (em i))
              ≤ (∑ i : Fin m, |x (em i) - y (em i)|) * c₀ := hsum
            _ ≤ ((m : ℝ) * ‖x - y‖) * c₀ := mul_le_mul_of_nonneg_right hsum_le hc₀.le
            _ = (m : ℝ) * c₀ * ‖x - y‖ := by ring
        exact abs_sub_le_iff.mpr ⟨htri1.trans hN_bound, htri2.trans hN_bound⟩
      have hφ_cont : Continuous φ := Metric.continuous_iff.mpr fun x ε hε ↦ by
        refine ⟨ε / ((m : ℝ) * c₀ + 1), div_pos hε (by positivity), fun y hy ↦ ?_⟩
        rw [dist_eq_norm] at hy
        rw [Real.dist_eq]
        have h1 := hφ_lip y x
        have h2 : (m : ℝ) * c₀ * ‖y - x‖ ≤ (m : ℝ) * c₀ * (ε / ((m : ℝ) * c₀ + 1)) :=
          mul_le_mul_of_nonneg_left hy.le (by positivity)
        have h3 : (m : ℝ) * c₀ * (ε / ((m : ℝ) * c₀ + 1)) < ε := by
          have hden : 0 < (m : ℝ) * c₀ + 1 := by positivity
          rw [mul_div_assoc', div_lt_iff₀ hden]
          nlinarith
        exact h1.trans_lt (h2.trans_lt h3)
      obtain ⟨y₀, hy₀⟩ := hY_ne
      let R : ℝ := φ y₀
      let rad : ℝ := R / c₀ + 1
      let K : Set (Fin n → ℝ) := Y ∩ Metric.closedBall a rad
      have hK_compact : IsCompact K := (isCompact_closedBall a rad).inter_left hY_closed
      have hy₀_mem : y₀ ∈ K := by
        refine ⟨hy₀, Metric.mem_closedBall.mpr ?_⟩
        rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by
          have hR : 0 ≤ R := apply_nonneg N _
          have : 0 ≤ R / c₀ := div_nonneg hR hc₀.le
          linarith)]
        intro i
        have hci := hcoord y₀ i
        have hsub : ‖(y₀ - a) i‖ = |a i - y₀ i| := by
          rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
        rw [hsub]
        have hdiv : |a i - y₀ i| ≤ R / c₀ := (le_div_iff₀ hc₀).mpr hci
        linarith
      obtain ⟨b, hbK, hb_min⟩ := hK_compact.exists_isMinOn ⟨y₀, hy₀_mem⟩ hφ_cont.continuousOn
      have hb_global : ∀ x ∈ Y, φ b ≤ φ x := fun x hx ↦ by
        by_cases hxK : x ∈ Metric.closedBall a rad
        · exact hb_min ⟨hx, hxK⟩
        · have hx_far : rad < dist x a := lt_of_not_ge fun hle ↦ hxK (Metric.mem_closedBall.mpr hle)
          rw [dist_eq_norm] at hx_far
          have hrad0 : 0 ≤ rad := by
            have hR : 0 ≤ R := apply_nonneg N _
            have : 0 ≤ R / c₀ := div_nonneg hR hc₀.le
            linarith
          have hex : ∃ i : Fin n, rad < |a i - x i| := by
            by_contra hno
            have hle : ‖x - a‖ ≤ rad := (pi_norm_le_iff_of_nonneg hrad0).mpr fun i ↦ by
              have hi : |a i - x i| ≤ rad := by
                by_contra hgt
                exact hno ⟨i, lt_of_not_ge hgt⟩
              simpa [Real.norm_eq_abs, abs_sub_comm] using hi
            linarith
          obtain ⟨i, hi⟩ := hex
          have h1 : R < |a i - x i| * c₀ := by
            have hmul : rad * c₀ < |a i - x i| * c₀ := mul_lt_mul_of_pos_right hi hc₀
            have hrad_mul : rad * c₀ = R + c₀ := by
              simp only [rad, add_mul, one_mul, div_mul_cancel₀ _ hc₀.ne']
            linarith
          have h2 : φ b ≤ R := hb_min hy₀_mem
          exact (h2.trans_lt (h1.trans_le (hcoord x i))).le
      refine ⟨b, hbK.1, fun V x hx ↦ ?_⟩
      rw [hU_dist b]
      change φ b ≤ _
      refine (hb_global x hx).trans ?_
      let X : Matrix (Fin n) (Fin n) 𝕜 :=
        star (V : Matrix (Fin n) (Fin n) 𝕜) * diagonal (fun i ↦ (x i : 𝕜)) *
          (V : Matrix (Fin n) (Fin n) 𝕜)
      have hX : X.IsHermitian := isHermitian_unitary_conj_diagonal V x
      let e0 : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
      have hmir := hA.unitarilyInvariantSeminorm_diagonal_eigenvalues₀_sub_le hX e0 N
      have heig : (fun i : Fin n ↦
            ((hA.eigenvalues₀ (e0.symm i) - hX.eigenvalues₀ (e0.symm i) : ℝ) : 𝕜)) =
          fun i : Fin n ↦ ((a i - x i : ℝ) : 𝕜) := by
        ext i
        rw [eigenvalues₀_unitary_conj_diagonal U ha,
          eigenvalues₀_unitary_conj_diagonal V (hY_anti x hx)]
        simp [e0]
      rwa [heig] at hmir

end LiTsing

section Witnesses

private lemma eigenvalues₀_diagonal_fin_two {d₀ d₁ : ℝ} (hd : d₁ ≤ d₀) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![d₀, d₁]
    have hA : A.IsHermitian := by
      rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
    hA.eigenvalues₀ = ![d₀, d₁] ∘ finCongr (Fintype.card_fin 2) := by
  intro A hA
  let TA := toEuclideanLin A
  have hTA : TA.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA
  let hm : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = Fintype.card (Fin 2) := finrank_euclideanSpace
  let b : OrthonormalBasis (Fin (Fintype.card (Fin 2))) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).reindex (finCongr (Fintype.card_fin 2)).symm
  have hb_eig : ∀ k : Fin (Fintype.card (Fin 2)),
      TA (b k) = (![d₀, d₁] (finCongr (Fintype.card_fin 2) k)) • b k := fun k ↦ by
    let j := finCongr (Fintype.card_fin 2) k
    have hbk : b k = EuclideanSpace.basisFun (Fin 2) ℝ j := by simp [b, j]
    rw [hbk]
    apply PiLp.ext
    intro r
    change (A *ᵥ (EuclideanSpace.basisFun (Fin 2) ℝ j).ofLp) r =
      ((![d₀, d₁] j : ℝ) • EuclideanSpace.basisFun (Fin 2) ℝ j).ofLp r
    dsimp only [A]
    simp [Pi.single_apply]
  have hanti : Antitone fun k : Fin (Fintype.card (Fin 2)) ↦
      ![d₀, d₁] (finCongr (Fintype.card_fin 2) k) := fun i j hij ↦ by
    have hij' : finCongr (Fintype.card_fin 2) i ≤ finCongr (Fintype.card_fin 2) j := hij
    fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact hd | exact absurd hij' (by decide)
  exact hTA.eigenvalues_eq_of_eigenbasis hm b.toBasis hanti (fun k ↦ by simpa using hb_eig k)

/-- Concrete `Fin 2` non-vacuity witness showing Lidskii's upper bound can hold with strict
inequality: for `A = diag(2, 0)` and `B = diag(1, 0)`, `λ₁(A + B) = 0 < 0 + 1 = λ₁(A) + λ₀(B)`.
-/
theorem exists_strict_lidskii_witness_fin_two :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian),
      (hA.add hB).eigenvalues₀ ⟨1, by simp⟩ <
        hA.eigenvalues₀ ⟨1, by simp⟩ + hB.eigenvalues₀ ⟨0, by simp⟩ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 0]
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  have hA : A.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
  have hB : B.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
  have hAB : A + B = diagonal ![3, 0] := by
    rw [diagonal_add]
    congr 1; ext i; fin_cases i <;> norm_num
  have hAeig : hA.eigenvalues₀ ⟨1, by simp⟩ = 0 := by
    rw [eigenvalues₀_diagonal_fin_two (by norm_num : (0 : ℝ) ≤ 2)]; simp
  have hBeig : hB.eigenvalues₀ ⟨0, by simp⟩ = 1 := by
    rw [eigenvalues₀_diagonal_fin_two (by norm_num : (0 : ℝ) ≤ 1)]; simp
  have hABeig : (hA.add hB).eigenvalues₀ ⟨1, by simp⟩ = 0 := by
    have hcongr : (hA.add hB).eigenvalues₀ =
        (by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, diagonal_transpose] :
          (diagonal ![((3 : ℝ)), 0]).IsHermitian).eigenvalues₀ := by congr 1
    rw [hcongr, eigenvalues₀_diagonal_fin_two (by norm_num : (0 : ℝ) ≤ 3)]; simp
  refine ⟨A, B, hA, hB, ?_⟩
  rw [hABeig, hAeig, hBeig]; norm_num

/-- Sharpness witness for Mirsky's bound in `Fin 2`: pairing the eigenvalues of `A = diag(1, 0)`
with a non-antitone ordering `b' = (0, 1)` of the eigenvalues of `B = diag(1, 0)` violates
Mirsky's norm inequality `N(diag(a - b')) ≤ N(A - B)`. -/
theorem exists_non_antitone_fails_mirsky_fin_two :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (a b' : Fin 2 → ℝ)
      (N : TauCeti.UnitarilyInvariantSeminorm ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))),
      A = diagonal a ∧ Antitone a ∧
      B = diagonal (TauCeti.decSort b') ∧ ¬ Antitone b' ∧
      N (toEuclideanLin (A - B)) < N (toEuclideanLin (diagonal (a - b'))) := by
  let a : Fin 2 → ℝ := ![1, 0]
  let b' : Fin 2 → ℝ := ![0, 1]
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal a
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal (TauCeti.decSort b')
  let g : Seminorm ℝ (Fin 2 → ℝ) := normSeminorm ℝ (Fin 2 → ℝ)
  let hg : g.IsSymmetricGauge := Seminorm.isSymmetricGauge_normSeminorm
  let N : TauCeti.UnitarilyInvariantSeminorm ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) :=
    TauCeti.UnitarilyInvariantSeminorm.ofIsSymmetricGauge g hg
  have ha : Antitone a := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [a]
  have hb'_not : ¬ Antitone b' := fun h ↦ by
    have h01 := h (show (0 : Fin 2) ≤ 1 by decide); norm_num [b'] at h01
  have hdec : TauCeti.decSort b' = a := by
    have heq : b' ∘ Equiv.swap 0 1 = a := by ext i; fin_cases i <;> simp [a, b']
    calc TauCeti.decSort b'
        = TauCeti.decSort (b' ∘ Equiv.swap 0 1) := (TauCeti.decSort_comp_perm b' _).symm
      _ = TauCeti.decSort a := by rw [heq]
      _ = a := TauCeti.decSort_eq_self_of_antitone ha
  have hAB : A - B = 0 := by simp [A, B, hdec]
  let m := min (finrank ℝ (EuclideanSpace ℝ (Fin 2))) (finrank ℝ (EuclideanSpace ℝ (Fin 2)))
  have hm : m = 2 := by simp [m]
  have hpos : 0 < N (toEuclideanLin (diagonal (a - b'))) := by
    have hu : N (toEuclideanLin (diagonal (a - b'))) =
        N.gauge fun i ↦ (a - b') (finCongr hm i) := by
      have hdiag : (diagonal (a - b') : Matrix (Fin 2) (Fin 2) ℝ) =
          diagonal fun i ↦ a i - b' i := rfl
      rw [hdiag]
      simpa [RCLike.ofReal_real_eq_id] using
        unitarilyInvariantSeminorm_diagonal_apply (𝕜 := ℝ) (d := a - b') N (finCongr hm)
    rw [hu]
    have hcomp :
        (N : TauCeti.UnitarilyInvariantSeminorm ℝ (EuclideanSpace ℝ (Fin 2))
            (EuclideanSpace ℝ (Fin 2))) =
          TauCeti.UnitarilyInvariantSeminorm.ofIsSymmetricGauge
            (g.comp (LinearMap.funLeft ℝ ℝ (finCongr hm).symm))
            (hg.comp_funLeft (finCongr hm).symm) := by
      ext T
      simp only [N, TauCeti.UnitarilyInvariantSeminorm.ofIsSymmetricGauge_apply,
        Seminorm.comp_apply]
      rfl
    rw [hcomp, TauCeti.UnitarilyInvariantSeminorm.gauge_ofIsSymmetricGauge]
    simp only [Seminorm.comp_apply, g, coe_normSeminorm]
    exact norm_pos_iff.mpr fun h ↦ by
      have h0 := congrFun h 0
      change ((a - b') (finCongr hm ((finCongr hm).symm 0))) = 0 at h0
      simp [a, b'] at h0
  refine ⟨A, B, a, b', N, rfl, ha, rfl, hb'_not, ?_⟩
  simpa [hAB] using hpos

end Witnesses

end Matrix
