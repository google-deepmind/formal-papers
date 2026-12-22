module

public import PaperLib.Analysis.KasparovAssembly.IndexPairing.ShiftWitness
public import PaperLib.Analysis.NormaloidOperator.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Finite-Rank Self-Commutator Traces and Krylov Subspace Bounds

Finite-dimensional trace identities for the self-commutator `T^* T - T T^*` of a bounded linear
operator on a Hilbert space, compression trace bounds for positive operators, and Berger–Shaw-type
codimension-one and Krylov-subspace trace bounds for hyponormal operators.

All results are proved under standard Lean axioms.

## Main results

All public declarations live in `namespace PaperLib.ContinuousLinearMap`:

- `sum_re_inner_selfCommutator_eq_sub`: exact finite-rank trace identity expressing the trace of
  `T^* T - T T^*` on a finite-dimensional subspace `M` as the difference of Hilbert–Schmidt norms
  of the off-diagonal blocks `(1 - P_M) T P_M` and `(1 - P_M) T^* P_M`.
- `sum_re_inner_selfCommutator_le_sum_norm_sub_starProjection`: upper bound dropping the negative
  off-diagonal term.
- `IsPositive.sum_re_inner_starProjection_le_sum_basis`: for any positive operator `A`,
  finite-dimensional subspace `M`, orthonormal basis `b` of `M`, and finite orthonormal system `w`,
  the sum `∑ k, re ⟪A (P_M (w k)), P_M (w k)⟫` is bounded above by `∑ i, re ⟪A (b i), b i⟫`.
- `IsHyponormal.sum_re_inner_selfCommutator_starProjection_le_of_codim_le_one`: if `T` is
  hyponormal and `L ≤ M` with `T(L) ⊆ M` and `dim M ≤ dim L + 1`, then the projected
  self-commutator trace along any finite orthonormal system is at most `‖T‖ ^ 2`.
- `IsHyponormal.sum_re_inner_selfCommutator_starProjection_krylov_le`: specialization to finite
  Krylov subspaces `span {v, T v, ..., T^d v}`.
- `isHyponormal_unilateralShift`, `unilateralShift_krylov_selfCommutator_eq`: sharpness and
  non-vacuity witness showing equality `1 = ‖unilateralShift‖ ^ 2` on `ℓ²(ℕ)`.

## References

- C. A. Berger and B. I. Shaw, *Selfcommutators of multicyclic hyponormal operators are always
  trace class*, Bull. Amer. Math. Soc. **79** (1973), 1193–1199.
- D. Voiculescu, *A Hilbert space proof of Putnam's inequality*, in *Operator Algebras and
  Operator Theory*, Pitman Res. Notes Math. Ser. **271** (1992), 205–207.
-/

public section

open scoped InnerProductSpace ComplexConjugate

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section ProjectionHelpers

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma norm_sq_eq_starProjection_add_sub (M : Submodule 𝕜 H) [M.HasOrthogonalProjection]
    (y : H) :
    ‖y‖ ^ 2 = ‖M.starProjection y‖ ^ 2 + ‖y - M.starProjection y‖ ^ 2 := by
  have horth : ⟪M.starProjection y, y - M.starProjection y⟫_𝕜 = 0 :=
    (M.sub_starProjection_mem_orthogonal y) _ (M.starProjection_apply_mem y)
  have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (M.starProjection y) (y - M.starProjection y) horth
  simpa only [add_sub_cancel, sq] using hsq

private lemma inner_starProjection_right (M : Submodule 𝕜 H) [M.HasOrthogonalProjection]
    {u : H} (hu : u ∈ M) (y : H) :
    ⟪u, M.starProjection y⟫_𝕜 = ⟪u, y⟫_𝕜 := by
  have h0 : ⟪u, y - M.starProjection y⟫_𝕜 = 0 := (M.sub_starProjection_mem_orthogonal y) u hu
  rw [inner_sub_right, sub_eq_zero] at h0
  exact h0.symm

private lemma inner_starProjection_left (M : Submodule 𝕜 H) [M.HasOrthogonalProjection]
    (y : H) {u : H} (hu : u ∈ M) :
    ⟪M.starProjection y, u⟫_𝕜 = ⟪y, u⟫_𝕜 := by
  rw [← inner_conj_symm (M.starProjection y) u, inner_starProjection_right M hu y,
    inner_conj_symm]

private lemma norm_starProjection_sq_eq_sum (M : Submodule 𝕜 H) [M.HasOrthogonalProjection]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι 𝕜 M) (y : H) :
    ‖M.starProjection y‖ ^ 2 = ∑ j : ι, ‖⟪(b j : H), y⟫_𝕜‖ ^ 2 := by
  let p : M := ⟨M.starProjection y, M.starProjection_apply_mem y⟩
  have hpar := b.sum_sq_norm_inner_right p
  have hp : ‖p‖ = ‖M.starProjection y‖ := rfl
  rw [← hp, ← hpar]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Submodule.coe_inner, inner_starProjection_right M (b j).property y]

end ProjectionHelpers

section PositiveCompression

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- For a positive operator `A`, a finite-dimensional subspace `M` with orthonormal basis `b`,
and any finite orthonormal family `w`, the projected quadratic-form sum along `w` is bounded above
by the trace of the compression of `A` to `M`. -/
theorem IsPositive.sum_re_inner_starProjection_le_sum_basis {A : H →L[𝕜] H} (hA : A.IsPositive)
    (M : Submodule 𝕜 H) [FiniteDimensional 𝕜 M] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : OrthonormalBasis ι 𝕜 M) {w : κ → H} (hw : Orthonormal 𝕜 w) :
    ∑ k : κ, RCLike.re ⟪A (M.starProjection (w k)), M.starProjection (w k)⟫_𝕜 ≤
      ∑ i : ι, RCLike.re ⟪A (b i : H), (b i : H)⟫_𝕜 := by
  obtain ⟨hAsym, hAnonneg⟩ := (ContinuousLinearMap.isPositive_iff A).mp hA
  let AM : M →ₗ[𝕜] M :=
    { toFun := fun x ↦ ⟨M.starProjection (A (x : H)), M.starProjection_apply_mem _⟩
      map_add' := fun x y ↦ Subtype.ext (by simp)
      map_smul' := fun c x ↦ Subtype.ext (by simp) }
  have hAM_inner_left : ∀ x y : M, ⟪AM x, y⟫_𝕜 = ⟪A (x : H), (y : H)⟫_𝕜 := fun x y ↦ by
    rw [Submodule.coe_inner]
    exact inner_starProjection_left M (A (x : H)) y.property
  have hAM_inner_right : ∀ x y : M, ⟪x, AM y⟫_𝕜 = ⟪(x : H), A (y : H)⟫_𝕜 := fun x y ↦ by
    rw [Submodule.coe_inner]
    exact inner_starProjection_right M x.property (A (y : H))
  have hAM : AM.IsSymmetric := fun x y ↦ by
    rw [hAM_inner_left, hAM_inner_right]
    exact hAsym (x : H) (y : H)
  let n := Module.finrank 𝕜 M
  let e : OrthonormalBasis (Fin n) 𝕜 M := hAM.eigenvectorBasis rfl
  let ev : Fin n → ℝ := hAM.eigenvalues rfl
  have hev_nonneg : ∀ r : Fin n, 0 ≤ ev r := fun r ↦ by
    have h1 : ⟪A (e r : H), (e r : H)⟫_𝕜 = (ev r : 𝕜) := by
      rw [← hAM_inner_left (e r) (e r)]
      dsimp only [e, ev]
      rw [hAM.apply_eigenvectorBasis rfl r, inner_smul_left, RCLike.conj_ofReal,
        inner_self_eq_norm_sq_to_K, (hAM.eigenvectorBasis rfl).orthonormal.1 r]
      simp
    have hre := (RCLike.nonneg_iff.mp (hAnonneg (e r : H))).1
    rw [h1, RCLike.ofReal_re] at hre
    exact hre
  have hquad : ∀ u : M,
      RCLike.re ⟪A (u : H), (u : H)⟫_𝕜 = ∑ r : Fin n, ev r * ‖⟪e r, u⟫_𝕜‖ ^ 2 := fun u ↦ by
    have hAMu : AM u = ∑ r : Fin n, (⟪e r, u⟫_𝕜 * (ev r : 𝕜)) • e r := by
      conv_lhs => rw [← e.sum_repr' u]
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_smul]
      dsimp only [e, ev]
      rw [hAM.apply_eigenvectorBasis rfl r, smul_smul]
    have hinner : ⟪A (u : H), (u : H)⟫_𝕜 = ∑ r : Fin n, ((ev r * ‖⟪e r, u⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
      rw [← hAM_inner_left u u, hAM u u, hAMu, inner_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [inner_smul_right, ← inner_conj_symm u (e r)]
      have hmul : ⟪e r, u⟫_𝕜 * conj ⟪e r, u⟫_𝕜 = ((‖⟪e r, u⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
        rw [RCLike.mul_conj, ← RCLike.ofReal_pow]
      push_cast
      calc ⟪e r, u⟫_𝕜 * (ev r : 𝕜) * conj ⟪e r, u⟫_𝕜
          = (ev r : 𝕜) * (⟪e r, u⟫_𝕜 * conj ⟪e r, u⟫_𝕜) := by ring
        _ = (ev r : 𝕜) * ((‖⟪e r, u⟫_𝕜‖ : 𝕜) ^ 2) := by rw [hmul]; push_cast; rfl
    rw [hinner, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ RCLike.ofReal_re _
  have hlhs :
      ∑ k : κ, RCLike.re ⟪A (M.starProjection (w k)), M.starProjection (w k)⟫_𝕜 ≤
        ∑ r : Fin n, ev r := by
    have hrew :
        ∑ k : κ, RCLike.re ⟪A (M.starProjection (w k)), M.starProjection (w k)⟫_𝕜 =
          ∑ r : Fin n, ev r * ∑ k : κ, ‖⟪w k, (e r : H)⟫_𝕜‖ ^ 2 := by
      have hterm : ∀ k : κ,
          RCLike.re ⟪A (M.starProjection (w k)), M.starProjection (w k)⟫_𝕜 =
            ∑ r : Fin n, ev r * ‖⟪w k, (e r : H)⟫_𝕜‖ ^ 2 := fun k ↦ by
        let pk : M := ⟨M.starProjection (w k), M.starProjection_apply_mem (w k)⟩
        change RCLike.re ⟪A (pk : H), (pk : H)⟫_𝕜 = _
        rw [hquad pk]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Submodule.coe_inner, inner_starProjection_right M (e r).property (w k),
          ← inner_conj_symm (w k) (e r : H), RCLike.norm_conj]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hrew]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hbessel : ∑ k : κ, ‖⟪w k, (e r : H)⟫_𝕜‖ ^ 2 ≤ 1 := by
      have h1 := hw.sum_inner_products_le (s := Finset.univ) (x := (e r : H))
      have hnorm : ‖(e r : H)‖ = 1 := e.orthonormal.1 r
      simpa [hnorm] using h1
    calc ev r * ∑ k : κ, ‖⟪w k, (e r : H)⟫_𝕜‖ ^ 2
        ≤ ev r * 1 := mul_le_mul_of_nonneg_left hbessel (hev_nonneg r)
      _ = ev r := mul_one _
  have hrhs : ∑ i : ι, RCLike.re ⟪A (b i : H), (b i : H)⟫_𝕜 = ∑ r : Fin n, ev r := by
    simp_rw [hquad]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.mul_sum]
    have hpar : ∑ i : ι, ‖⟪e r, b i⟫_𝕜‖ ^ 2 = 1 := by
      have h1 := b.sum_sq_norm_inner_right (e r)
      have h2 : ∑ i : ι, ‖⟪e r, b i⟫_𝕜‖ ^ 2 = ∑ i : ι, ‖⟪b i, e r⟫_𝕜‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← inner_conj_symm (b i) (e r), RCLike.norm_conj]
      rw [h2, h1, e.orthonormal.1 r, one_pow]
    rw [hpar, mul_one]
  exact hrhs ▸ hlhs

end PositiveCompression

section SelfCommutatorTrace

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private lemma re_inner_selfCommutator (T : H →L[𝕜] H) (x : H) :
    RCLike.re ⟪(T.adjoint * T - T * T.adjoint) x, x⟫_𝕜 = ‖T x‖ ^ 2 - ‖T.adjoint x‖ ^ 2 := by
  have hinner : ⟪(T.adjoint * T - T * T.adjoint) x, x⟫_𝕜 =
      ((‖T x‖ ^ 2 - ‖T.adjoint x‖ ^ 2 : ℝ) : 𝕜) := by
    change ⟪T.adjoint (T x) - T (T.adjoint x), x⟫_𝕜 = _
    rw [inner_sub_left, adjoint_inner_left T x (T x), ← adjoint_inner_right T (T.adjoint x) x,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [hinner, RCLike.ofReal_re]

/-- Exact finite-rank self-commutator trace identity on a finite-dimensional subspace `M`:
the trace of `T^* T - T T^*` along any orthonormal basis `b` of `M` equals the difference of
squared Hilbert–Schmidt norms of `(1 - P_M) T P_M` and `(1 - P_M) T^* P_M`. -/
theorem sum_re_inner_selfCommutator_eq_sub (T : H →L[𝕜] H) (M : Submodule 𝕜 H)
    [FiniteDimensional 𝕜 M] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι 𝕜 M) :
    ∑ i : ι, RCLike.re ⟪(T.adjoint * T - T * T.adjoint) (b i : H), (b i : H)⟫_𝕜 =
      ∑ i : ι, ‖T (b i : H) - M.starProjection (T (b i : H))‖ ^ 2 -
        ∑ i : ι, ‖T.adjoint (b i : H) - M.starProjection (T.adjoint (b i : H))‖ ^ 2 := by
  have hproj :
      ∑ i : ι, ‖M.starProjection (T (b i : H))‖ ^ 2 =
        ∑ j : ι, ‖M.starProjection (T.adjoint (b j : H))‖ ^ 2 := by
    simp_rw [norm_starProjection_sq_eq_sum M b]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← adjoint_inner_left T (b i : H) (b j : H), ← inner_conj_symm (b i : H), RCLike.norm_conj]
  have hT :
      ∑ i : ι, ‖T (b i : H)‖ ^ 2 =
        ∑ i : ι, ‖M.starProjection (T (b i : H))‖ ^ 2 +
          ∑ i : ι, ‖T (b i : H) - M.starProjection (T (b i : H))‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ norm_sq_eq_starProjection_add_sub M (T (b i : H))
  have hTa :
      ∑ i : ι, ‖T.adjoint (b i : H)‖ ^ 2 =
        ∑ i : ι, ‖M.starProjection (T.adjoint (b i : H))‖ ^ 2 +
          ∑ i : ι, ‖T.adjoint (b i : H) - M.starProjection (T.adjoint (b i : H))‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ norm_sq_eq_starProjection_add_sub M (T.adjoint (b i : H))
  simp_rw [re_inner_selfCommutator]
  rw [Finset.sum_sub_distrib, hT, hTa, hproj]
  ring

/-- Upper bound on the finite-rank self-commutator trace obtained by dropping the nonpositive
adjoint off-diagonal term. -/
theorem sum_re_inner_selfCommutator_le_sum_norm_sub_starProjection (T : H →L[𝕜] H)
    (M : Submodule 𝕜 H) [FiniteDimensional 𝕜 M] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 M) :
    ∑ i : ι, RCLike.re ⟪(T.adjoint * T - T * T.adjoint) (b i : H), (b i : H)⟫_𝕜 ≤
      ∑ i : ι, ‖T (b i : H) - M.starProjection (T (b i : H))‖ ^ 2 := by
  rw [sum_re_inner_selfCommutator_eq_sub T M b]
  exact sub_le_self _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Codimension-one trace bound for a hyponormal operator: if `L ≤ M` is finite-dimensional,
`T` maps `L` into `M`, and `dim M ≤ dim L + 1`, then the projected self-commutator trace along any
finite orthonormal family is bounded above by `‖T‖ ^ 2`. -/
theorem IsHyponormal.sum_re_inner_selfCommutator_starProjection_le_of_codim_le_one
    {T : H →L[𝕜] H} (hT : T.IsHyponormal) {L M : Submodule 𝕜 H} [FiniteDimensional 𝕜 M]
    (hLM : L ≤ M) (hmap : ∀ x ∈ L, T x ∈ M)
    (hcodim : Module.finrank 𝕜 M ≤ Module.finrank 𝕜 L + 1)
    {κ : Type*} [Fintype κ] {w : κ → H} (hw : Orthonormal 𝕜 w) :
    ∑ k : κ, RCLike.re
        ⟪(T.adjoint * T - T * T.adjoint) (M.starProjection (w k)),
          M.starProjection (w k)⟫_𝕜 ≤ ‖T‖ ^ 2 := by
  have hpos : (T.adjoint * T - T * T.adjoint).IsPositive := le_def.mp hT
  let L' : Submodule 𝕜 M := L.comap M.subtype
  let n₁ := Module.finrank 𝕜 L'
  let n₂ := Module.finrank 𝕜 L'ᗮ
  have hsum_dim : n₁ + n₂ = Module.finrank 𝕜 M :=
    Submodule.finrank_add_eq_of_isCompl (Submodule.isCompl_orthogonal L')
  by_cases hne : Nonempty (Fin n₁ ⊕ Fin n₂)
  · let bL : OrthonormalBasis (Fin n₁) 𝕜 L' := stdOrthonormalBasis 𝕜 L'
    let bO : OrthonormalBasis (Fin n₂) 𝕜 L'ᗮ := stdOrthonormalBasis 𝕜 L'ᗮ
    let v : Fin n₁ ⊕ Fin n₂ → M := Sum.elim (fun i ↦ (bL i : M)) (fun j ↦ (bO j : M))
    have hv : Orthonormal 𝕜 v := by
      refine ⟨?_, ?_⟩
      · rintro (i | j)
        · exact bL.orthonormal.1 i
        · exact bO.orthonormal.1 j
      · rintro (i | j) (i' | j') hne'
        · exact bL.orthonormal.2 (fun h ↦ hne' (congrArg Sum.inl h))
        · exact (bO j').property (bL i : M) (bL i).property
        · exact inner_eq_zero_symm.mp ((bO j).property (bL i' : M) (bL i').property)
        · exact bO.orthonormal.2 (fun h ↦ hne' (congrArg Sum.inr h))
    have hcard : Fintype.card (Fin n₁ ⊕ Fin n₂) = Module.finrank 𝕜 M := by
      simpa [Fintype.card_sum, Fintype.card_fin] using hsum_dim
    let b_lin := basisOfOrthonormalOfCardEqFinrank hv hcard
    have hb_lin : (b_lin : Fin n₁ ⊕ Fin n₂ → M) = v := funext fun x ↦ by
      simp [b_lin]
    let b : OrthonormalBasis (Fin n₁ ⊕ Fin n₂) 𝕜 M :=
      b_lin.toOrthonormalBasis (by rw [hb_lin]; exact hv)
    have hb_apply : ∀ x, b x = v x := fun x ↦ by
      simp [b, b_lin]
    have hfinrank_L' : n₁ = Module.finrank 𝕜 L := by
      have hmap_eq : L'.map M.subtype = L := Submodule.map_comap_eq_of_le (by simpa using hLM)
      have heq : L' ≃ₗ[𝕜] L :=
        (Submodule.equivMapOfInjective M.subtype M.injective_subtype L').trans
          (LinearEquiv.ofEq _ _ hmap_eq)
      exact heq.finrank_eq
    have hn₂ : n₂ ≤ 1 := by omega
    calc ∑ k : κ, RCLike.re
            ⟪(T.adjoint * T - T * T.adjoint) (M.starProjection (w k)),
              M.starProjection (w k)⟫_𝕜
        ≤ ∑ x : Fin n₁ ⊕ Fin n₂,
            RCLike.re ⟪(T.adjoint * T - T * T.adjoint) (b x : H), (b x : H)⟫_𝕜 :=
          IsPositive.sum_re_inner_starProjection_le_sum_basis hpos M b hw
      _ ≤ ∑ x : Fin n₁ ⊕ Fin n₂, ‖T (b x : H) - M.starProjection (T (b x : H))‖ ^ 2 :=
          sum_re_inner_selfCommutator_le_sum_norm_sub_starProjection T M b
      _ = ∑ i : Fin n₁, ‖T (b (Sum.inl i) : H) - M.starProjection (T (b (Sum.inl i) : H))‖ ^ 2 +
          ∑ j : Fin n₂, ‖T (b (Sum.inr j) : H) - M.starProjection (T (b (Sum.inr j) : H))‖ ^ 2 :=
          Fintype.sum_sum_type _
      _ = 0 +
          ∑ j : Fin n₂, ‖T (b (Sum.inr j) : H) - M.starProjection (T (b (Sum.inr j) : H))‖ ^ 2 := by
          congr 1
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hmemL : (b (Sum.inl i) : H) ∈ L := by
            have : b (Sum.inl i) = (bL i : M) := hb_apply (Sum.inl i)
            rw [this]
            exact (bL i).property
          have hmemM : T (b (Sum.inl i) : H) ∈ M := hmap _ hmemL
          rw [Submodule.starProjection_eq_self_iff.mpr hmemM, sub_self, norm_zero,
            zero_pow two_ne_zero]
      _ ≤ ‖T‖ ^ 2 := by
          rw [zero_add]
          have hterm : ∀ j : Fin n₂,
              ‖T (b (Sum.inr j) : H) - M.starProjection (T (b (Sum.inr j) : H))‖ ^ 2 ≤
                ‖T‖ ^ 2 := by
            intro j
            have h1 : ‖T (b (Sum.inr j) : H) - M.starProjection (T (b (Sum.inr j) : H))‖ ^ 2 ≤
                ‖T (b (Sum.inr j) : H)‖ ^ 2 := by
              have hdec := norm_sq_eq_starProjection_add_sub M (T (b (Sum.inr j) : H))
              nlinarith [sq_nonneg ‖M.starProjection (T (b (Sum.inr j) : H))‖]
            have h2 : ‖T (b (Sum.inr j) : H)‖ ≤ ‖T‖ := by
              have hnorm1 : ‖(b (Sum.inr j) : H)‖ = 1 := b.orthonormal.1 (Sum.inr j)
              simpa [hnorm1] using T.le_opNorm (b (Sum.inr j) : H)
            exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) h2 2)
          calc ∑ j : Fin n₂, ‖T (b (Sum.inr j) : H) - M.starProjection (T (b (Sum.inr j) : H))‖ ^ 2
              ≤ ∑ _j : Fin n₂, ‖T‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ hterm j
            _ = (n₂ : ℝ) * ‖T‖ ^ 2 := by simp
            _ ≤ 1 * ‖T‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hn₂) (sq_nonneg ‖T‖)
            _ = ‖T‖ ^ 2 := one_mul _
  · have hdim0 : Module.finrank 𝕜 M = 0 := by
      have hcard0 : Fintype.card (Fin n₁ ⊕ Fin n₂) = 0 :=
        Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)
      simp only [Fintype.card_sum, Fintype.card_fin] at hcard0
      omega
    have hsub : Subsingleton M := Module.finrank_zero_iff.mp hdim0
    have hzero : ∀ k : κ, M.starProjection (w k) = 0 := fun k ↦ by
      have hp : (⟨M.starProjection (w k), M.starProjection_apply_mem (w k)⟩ : M) = 0 :=
        Subsingleton.elim _ _
      exact congrArg Subtype.val hp
    simp [hzero]

/-- Krylov-subspace trace bound for a hyponormal operator: on any finite Krylov subspace
`M = span {v, T v, ..., T^d v}`, the projected self-commutator trace along any finite orthonormal
system is bounded above by `‖T‖ ^ 2`. -/
theorem IsHyponormal.sum_re_inner_selfCommutator_starProjection_krylov_le
    {T : H →L[𝕜] H} (hT : T.IsHyponormal) (v : H) (d : ℕ)
    {M : Submodule 𝕜 H} [M.HasOrthogonalProjection]
    (hM : M = Submodule.span 𝕜 (Set.range fun k : Fin (d + 1) ↦ (T ^ (k : ℕ)) v))
    {κ : Type*} [Fintype κ] {w : κ → H} (hw : Orthonormal 𝕜 w) :
    ∑ k : κ, RCLike.re
        ⟪(T.adjoint * T - T * T.adjoint) (M.starProjection (w k)),
          M.starProjection (w k)⟫_𝕜 ≤ ‖T‖ ^ 2 := by
  subst hM
  have : FiniteDimensional 𝕜
      (Submodule.span 𝕜 (Set.range fun k : Fin (d + 1) ↦ (T ^ (k : ℕ)) v)) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
  let L : Submodule 𝕜 H := Submodule.span 𝕜 (Set.range fun k : Fin d ↦ (T ^ (k : ℕ)) v)
  let K : Submodule 𝕜 H := Submodule.span 𝕜 (Set.range fun k : Fin (d + 1) ↦ (T ^ (k : ℕ)) v)
  have hLM : L ≤ K := by
    refine Submodule.span_mono ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨k.castSucc, rfl⟩
  have hmap : ∀ x ∈ L, T x ∈ K := by
    change L ≤ K.comap T.toLinearMap
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    change T ((T ^ (k : ℕ)) v) ∈ K
    have hpow : T ((T ^ (k : ℕ)) v) = (T ^ ((k.succ : Fin (d + 1)) : ℕ)) v := by
      change (T * T ^ (k : ℕ)) v = (T ^ ((k : ℕ) + 1)) v
      rw [pow_succ']
    rw [hpow]
    exact Submodule.subset_span ⟨k.succ, rfl⟩
  have hcodim : Module.finrank 𝕜 K ≤ Module.finrank 𝕜 L + 1 := by
    have : FiniteDimensional 𝕜 L := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
    let S : Submodule 𝕜 H := 𝕜 ∙ (T ^ d) v
    have : FiniteDimensional 𝕜 S := FiniteDimensional.span_of_finite 𝕜 (Set.finite_singleton _)
    have hK_le : K ≤ L ⊔ S := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      dsimp only
      by_cases hk : (k : ℕ) < d
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩)
      · have hkd : (k : ℕ) = d := by omega
        rw [hkd]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    have h1 : Module.finrank 𝕜 K ≤ Module.finrank 𝕜 ↥(L ⊔ S) :=
      Submodule.finrank_mono hK_le
    have h2 : Module.finrank 𝕜 ↥(L ⊔ S) ≤ Module.finrank 𝕜 L + Module.finrank 𝕜 S := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq L S
      omega
    have h3 : Module.finrank 𝕜 S ≤ 1 := by
      by_cases h0 : (T ^ d) v = 0
      · have hbot : S = ⊥ := by simp [S, h0]
        rw [hbot]
        simp
      · simp [S, finrank_span_singleton h0]
    omega
  exact IsHyponormal.sum_re_inner_selfCommutator_starProjection_le_of_codim_le_one
    hT hLM hmap hcodim hw

end SelfCommutatorTrace

section Witnesses

/-- The unilateral shift `lp.unilateralShift` on `ℓ²(ℕ)` is hyponormal. -/
theorem isHyponormal_unilateralShift : lp.unilateralShift.IsHyponormal := by
  rw [isHyponormal_iff_norm_adjoint_le]
  intro x
  have hisom : ∀ y : lp (fun _ : ℕ ↦ ℂ) 2, ‖lp.unilateralShift y‖ = ‖y‖ := fun y ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    apply RCLike.ofReal_injective (K := ℂ)
    push_cast
    rw [← inner_self_eq_norm_sq_to_K, ← inner_self_eq_norm_sq_to_K,
      ← adjoint_inner_left lp.unilateralShift]
    change ⟪(lp.unilateralShift.adjoint * lp.unilateralShift) y, y⟫_ℂ = ⟪y, y⟫_ℂ
    rw [lp.adjoint_unilateralShift, lp.unilateralLeftShift_mul_unilateralShift]
    rfl
  have hnorm_le : ‖lp.unilateralShift‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun y ↦ by rw [one_mul, hisom y]
  calc ‖lp.unilateralShift.adjoint x‖
      ≤ ‖lp.unilateralShift.adjoint‖ * ‖x‖ := lp.unilateralShift.adjoint.le_opNorm x
    _ = ‖lp.unilateralShift‖ * ‖x‖ := by rw [adjoint.norm_map]
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg x)
    _ = ‖lp.unilateralShift x‖ := by rw [one_mul, hisom x]

/-- Sharpness and non-vacuity witness for the Krylov self-commutator trace bound:
for the unilateral shift on `ℓ²(ℕ)` and the zeroth basis vector `e₀`, the degree-`0` Krylov bound
attains exact equality `1 = ‖lp.unilateralShift‖ ^ 2`. -/
theorem unilateralShift_krylov_selfCommutator_eq :
    let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 (0 : ℕ) (1 : ℂ)
    let M : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
      Submodule.span ℂ (Set.range fun k : Fin 1 ↦ (lp.unilateralShift ^ (k : ℕ)) e₀)
    have : FiniteDimensional ℂ M := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    ∑ k : Fin 1, RCLike.re
        ⟪(lp.unilateralShift.adjoint * lp.unilateralShift -
              lp.unilateralShift * lp.unilateralShift.adjoint)
            (M.starProjection ((fun _ : Fin 1 ↦ e₀) k)),
          M.starProjection ((fun _ : Fin 1 ↦ e₀) k)⟫_ℂ = ‖lp.unilateralShift‖ ^ 2 ∧
      ‖lp.unilateralShift‖ ^ 2 = 1 := by
  intro e₀ M _
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, lp.norm_single]
  have he₀_mem : e₀ ∈ M := Submodule.subset_span ⟨0, by simp⟩
  have hproj : M.starProjection e₀ = e₀ := Submodule.starProjection_eq_self_iff.mpr he₀_mem
  have hisom : ∀ y : lp (fun _ : ℕ ↦ ℂ) 2, ‖lp.unilateralShift y‖ = ‖y‖ := fun y ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    apply RCLike.ofReal_injective (K := ℂ)
    push_cast
    rw [← inner_self_eq_norm_sq_to_K, ← inner_self_eq_norm_sq_to_K,
      ← adjoint_inner_left lp.unilateralShift]
    change ⟪(lp.unilateralShift.adjoint * lp.unilateralShift) y, y⟫_ℂ = ⟪y, y⟫_ℂ
    rw [lp.adjoint_unilateralShift, lp.unilateralLeftShift_mul_unilateralShift]
    rfl
  have hSe₀_norm : ‖lp.unilateralShift e₀‖ = 1 := by rw [hisom e₀, he₀_norm]
  have hS_norm : ‖lp.unilateralShift‖ = 1 := by
    refine le_antisymm (opNorm_le_bound _ zero_le_one fun y ↦ by rw [one_mul, hisom y]) ?_
    simpa [hSe₀_norm, he₀_norm] using lp.unilateralShift.le_opNorm e₀
  have hadj_zero : lp.unilateralShift.adjoint e₀ = 0 := by
    rw [lp.adjoint_unilateralShift]
    ext n
    simp [e₀, lp.unilateralLeftShift_apply]
  refine ⟨?_, by rw [hS_norm, one_pow]⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hproj,
    re_inner_selfCommutator, hSe₀_norm, hadj_zero, norm_zero, hS_norm]
  norm_num

end Witnesses

end PaperLib.ContinuousLinearMap
