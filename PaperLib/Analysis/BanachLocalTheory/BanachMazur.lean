module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Basic
public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Lp

import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Module.Dual.LocalReflexivity
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Precomp

/-!
# Banach–Mazur Distance: Duality, Finite `ℓ_p` Geometry, Sharpness, and Local Reflexivity

This module develops four structural pillars of Banach–Mazur geometry in the local theory of Banach
spaces:

1. **Duality of the Banach–Mazur distance (`thm:blt-banach-mazur-dual`):** every continuous linear
   isomorphism `T : E ≃L[𝕜] F` induces the adjoint isomorphism
   `T.arrowCongr (.refl 𝕜 𝕜) : StrongDual 𝕜 E ≃L[𝕜] StrongDual 𝕜 F` preserving both forward and
   inverse operator norms over `𝕜 ∈ {ℝ, ℂ}`, giving `d_BM(E*, F*) ≤ d_BM(E, F)` for isomorphic
   spaces and exact equality `d_BM(E*, F*) = d_BM(E, F)`
   (together with `Nonempty (E* ≃L[𝕜] F*) ↔ Nonempty (E ≃L[𝕜] F)`)
   for reflexive spaces, in particular for all finite-dimensional spaces.
2. **Exact operator norms and Banach–Mazur bounds between finite-dimensional `ℓ_p` spaces
   (`thm:blt-banach-mazur-lp`):** for the formal identity
   `PiLp.idCLM 𝕜 ι p q : PiLp p (fun _ : ι ↦ 𝕜) →L[𝕜] PiLp q (fun _ : ι ↦ 𝕜)`
   across `1 ≤ p, q ≤ ∞` on a nonempty finite index set `ι` of cardinality `n = Fintype.card ι`,
   `‖id_{p,q}‖ = 1` when `p ≤ q` and `‖id_{p,q}‖ = n^(q⁻¹.toReal - p⁻¹.toReal)` when `q < p`,
   yielding `d_BM(ℓ_p(ι, 𝕜), ℓ_q(ι, 𝕜)) ≤ n^|p⁻¹.toReal - q⁻¹.toReal|` and the Euclidean
   specialization `d_BM(ℓ_p(ι, 𝕜), EuclideanSpace 𝕜 ι) ≤ n^|p⁻¹.toReal - 2⁻¹| ≤ √n`.
3. **Exact planar evaluations witnessing sharpness of John's `√n` bound
   (`thm:blt-banach-mazur-two-dim`):** over `ℝ`,
   `d_BM(ℓ_∞^2(ℝ), ℓ_2^2(ℝ)) = √2` and `d_BM(ℓ_1^2(ℝ), ℓ_2^2(ℝ)) = √2` via the Euclidean
   parallelogram identity on extremal corner/coordinate pairs.
4. **Bidual subspace approximation via local reflexivity
   (`thm:blt-banach-mazur-local-reflexivity`):** if `E` is finitely representable in `X` over
   `𝕜 ∈ {ℝ, ℂ}`, then `E**` is finitely representable in `X` and every finite-dimensional subspace
   `S ⊆ E**` lies within Banach–Mazur distance `< 1 + ε` of an isomorphic subspace `G ⊆ X`.

## Main declarations

- `TauCeti.banachMazurDist_strongDual_le`, `TauCeti.nonempty_strongDual_equiv_iff_of_surjective`,
  `TauCeti.banachMazurDist_strongDual_eq_of_surjective`,
  `TauCeti.banachMazurDist_strongDual_eq`: duality inequality and exact reflexive /
  finite-dimensional duality invariance of `TauCeti.banachMazurDist`.
- `PiLp.idCLM`, `PiLp.idCLE`: continuous linear identity map and equivalence between finite
  `PiLp p` and `PiLp q` spaces, with `@[simp]` `_apply`, `_symm`, `idCLM_self`, `idCLM_comp`,
  `PiLp.norm_idCLM_of_le` (`= 1` for `p ≤ q`), and `PiLp.norm_idCLM_of_lt`
  (`= (Fintype.card ι : ℝ) ^ ((q⁻¹).toReal - (p⁻¹).toReal)` for `q < p`).
- `TauCeti.banachMazurDist_piLp_le`, `TauCeti.banachMazurDist_piLp_euclideanSpace_le`:
  power-law Banach–Mazur upper bounds between finite `ℓ_p` spaces and Euclidean specializations.
- `TauCeti.banachMazurDist_piLp_top_fin_two_euclideanSpace`,
  `TauCeti.banachMazurDist_piLp_one_fin_two_euclideanSpace`: exact evaluations `= √2` in dimension
  `2` over `ℝ`.
- `TauCeti.FinitelyRepresentable.doubleDual_left`,
  `TauCeti.FinitelyRepresentable.exists_submodule_banachMazurDist_lt_of_doubleDual`,
  `TauCeti.exists_submodule_banachMazurDist_lt_doubleDual`: local reflexivity consequences for
  finite representability and Banach–Mazur approximation of bidual subspaces.

## References

* Alexander Kushpel, *Optimal linear approximation and isometric extensions*, arXiv:2402.05475
  (2024) (source licensed under CC0 1.0).
-/

public section

open Function NormedSpace Set
open scoped ENNReal NNReal

/-! ### Duality invariance of the Banach–Mazur distance -/

namespace TauCeti

section DualBanachMazur

variable {𝕜 E F : Type*} [RCLike 𝕜]

section Seminormed

variable [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Banach–Mazur duality inequality.** Whenever `E` and `F` are topologically isomorphic over
`𝕜 ∈ {ℝ, ℂ}`, `d_BM(E*, F*) ≤ d_BM(E, F)`. -/
theorem banachMazurDist_strongDual_le (h : Nonempty (E ≃L[𝕜] F)) :
    banachMazurDist 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F) ≤ banachMazurDist 𝕜 E F := by
  have : Nonempty (E ≃L[𝕜] F) := h
  rw [le_banachMazurDist_iff]
  intro T
  let T' : StrongDual 𝕜 E ≃L[𝕜] StrongDual 𝕜 F := T.arrowCongr (.refl 𝕜 𝕜)
  calc banachMazurDist 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F)
      ≤ ‖(T' : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 F)‖ *
          ‖(T'.symm : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E)‖ :=
        banachMazurDist_le T'
    _ = ‖(T : E →L[𝕜] F)‖ * ‖(T.symm : F →L[𝕜] E)‖ := by
        simp [T', ContinuousLinearEquiv.arrowCongr_symm, mul_comm]

end Seminormed

section Reflexive

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private noncomputable local instance : NormedAddCommGroup (StrongDual 𝕜 (StrongDual 𝕜 E)) :=
  ContinuousLinearMap.toNormedAddCommGroup

private noncomputable local instance : NormedSpace 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)) :=
  ContinuousLinearMap.toNormedSpace

private noncomputable local instance : NormedAddCommGroup (StrongDual 𝕜 (StrongDual 𝕜 F)) :=
  ContinuousLinearMap.toNormedAddCommGroup

private noncomputable local instance : NormedSpace 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 F)) :=
  ContinuousLinearMap.toNormedSpace

/-- Construct the canonical linear isometric equivalence `E ≃ₗᵢ[𝕜] E**` of a reflexive normed space
from surjectivity of `inclusionInDoubleDual 𝕜 E`. -/
private noncomputable def doubleDualLIE
    (hE : Surjective (inclusionInDoubleDual 𝕜 E)) :
    E ≃ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) :=
  LinearIsometryEquiv.ofSurjective (inclusionInDoubleDualLi 𝕜 (E := E)) hE

/-- **Isomorphism duality for reflexive spaces.** Reflexive normed spaces `E` and `F` over
`𝕜 ∈ {ℝ, ℂ}` are topologically linearly isomorphic if and only if their continuous duals
`StrongDual 𝕜 E` and `StrongDual 𝕜 F` are topologically linearly isomorphic. -/
theorem nonempty_strongDual_equiv_iff_of_surjective
    (hE : Surjective (inclusionInDoubleDual 𝕜 E))
    (hF : Surjective (inclusionInDoubleDual 𝕜 F)) :
    Nonempty (StrongDual 𝕜 E ≃L[𝕜] StrongDual 𝕜 F) ↔ Nonempty (E ≃L[𝕜] F) := by
  refine ⟨fun ⟨S⟩ ↦ ?_, fun ⟨T⟩ ↦ ⟨T.arrowCongr (.refl 𝕜 𝕜)⟩⟩
  let JE := (doubleDualLIE hE).toContinuousLinearEquiv
  let JF := (doubleDualLIE hF).toContinuousLinearEquiv
  exact ⟨JE.trans ((S.arrowCongr (.refl 𝕜 𝕜)).trans JF.symm)⟩

/-- **Duality invariance of the Banach–Mazur distance for reflexive spaces.** If `E` and `F` are
reflexive normed spaces over `𝕜 ∈ {ℝ, ℂ}` (`Surjective (inclusionInDoubleDual 𝕜 ·)`), then
`d_BM(E*, F*) = d_BM(E, F)` unconditionally (including when neither pair is isomorphic, where both
sides equal `0`). -/
theorem banachMazurDist_strongDual_eq_of_surjective
    (hE : Surjective (inclusionInDoubleDual 𝕜 E))
    (hF : Surjective (inclusionInDoubleDual 𝕜 F)) :
    banachMazurDist 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F) = banachMazurDist 𝕜 E F := by
  rcases isEmpty_or_nonempty (E ≃L[𝕜] F) with hEF | hEF
  · have hDualEmpty : IsEmpty (StrongDual 𝕜 E ≃L[𝕜] StrongDual 𝕜 F) := by
      rw [← not_nonempty_iff, nonempty_strongDual_equiv_iff_of_surjective hE hF]
      exact not_nonempty_iff.2 hEF
    rw [banachMazurDist_of_isEmpty, banachMazurDist_of_isEmpty]
  · have hDual : Nonempty (StrongDual 𝕜 E ≃L[𝕜] StrongDual 𝕜 F) :=
      (nonempty_strongDual_equiv_iff_of_surjective hE hF).2 hEF
    refine le_antisymm (banachMazurDist_strongDual_le hEF) ?_
    have hbidual : banachMazurDist 𝕜 E F =
        banachMazurDist 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)) (StrongDual 𝕜 (StrongDual 𝕜 F)) := by
      rw [(doubleDualLIE hE).banachMazurDist_congr_left,
        (doubleDualLIE hF).banachMazurDist_congr_right]
    rw [hbidual]
    exact banachMazurDist_strongDual_le hDual

/-- **Duality invariance of the Banach–Mazur distance in finite dimensions.** For any
finite-dimensional normed spaces `E` and `F` over `𝕜 ∈ {ℝ, ℂ}`, `d_BM(E*, F*) = d_BM(E, F)`. -/
@[simp, grind =]
theorem banachMazurDist_strongDual_eq [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] :
    banachMazurDist 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F) = banachMazurDist 𝕜 E F :=
  banachMazurDist_strongDual_eq_of_surjective
    surjective_inclusionInDoubleDual_of_finiteDimensional
    surjective_inclusionInDoubleDual_of_finiteDimensional

end Reflexive

end DualBanachMazur

end TauCeti

/-! ### Finite-dimensional `ℓ_p` identity operator norms and Banach–Mazur power-law bounds -/

namespace PiLp

section FiniteLp

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι]

private theorem norm_toLp_le_of_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    (u : ι → 𝕜) :
    ‖WithLp.toLp q u‖ ≤ ‖WithLp.toLp p u‖ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hq0 : WithLp.toLp q u = 0 := Subsingleton.elim _ _
    have hp0 : WithLp.toLp p u = 0 := Subsingleton.elim _ _
    simp [hq0, hp0]
  rcases eq_or_ne q ∞ with rfl | hq_top
  · refine (PiLp.norm_eq_ciSup _).trans_le (ciSup_le fun i ↦ ?_)
    exact PiLp.norm_apply_le (WithLp.toLp p u) i
  · have hp_top : p ≠ ∞ := fun hp ↦ hq_top (top_unique (hp ▸ hpq))
    have hp1 : 1 ≤ p.toReal := by
      simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
    have hq_pos : 0 < q.toReal := lt_of_lt_of_le zero_lt_one <| by
      simpa using ENNReal.toReal_mono hq_top (Fact.out : 1 ≤ q)
    have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp1
    have hpqR : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq_top hpq
    by_cases hu0 : ‖WithLp.toLp p u‖ = 0
    · have hu_eq : ∀ i, ‖u i‖ = 0 := fun i ↦
        le_antisymm ((PiLp.norm_apply_le (WithLp.toLp p u) i).trans_eq hu0) (norm_nonneg _)
      rw [hu0, PiLp.norm_eq_sum hq_pos]
      have hsum0 : ∑ i : ι, ‖u i‖ ^ q.toReal = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hu_eq i, Real.zero_rpow hq_pos.ne']
      change (∑ i : ι, ‖u i‖ ^ q.toReal) ^ (1 / q.toReal) ≤ 0
      rw [hsum0, Real.zero_rpow (one_div_ne_zero hq_pos.ne')]
    · set M := ‖WithLp.toLp p u‖
      have hM_pos : 0 < M := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
      have hcoord_le : ∀ i, ‖u i‖ / M ≤ 1 := fun i ↦
        (div_le_one hM_pos).2 (PiLp.norm_apply_le (WithLp.toLp p u) i)
      have hsum_le : ∑ i : ι, (‖u i‖ / M) ^ q.toReal ≤ ∑ i : ι, (‖u i‖ / M) ^ p.toReal := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases h0 : ‖u i‖ / M = 0
        · rw [h0, Real.zero_rpow hq_pos.ne', Real.zero_rpow hp_pos.ne']
        · have hpos : 0 < ‖u i‖ / M := lt_of_le_of_ne (by positivity) (Ne.symm h0)
          exact Real.rpow_le_rpow_of_exponent_ge hpos (hcoord_le i) hpqR
      have hsum_p : ∑ i : ι, (‖u i‖ / M) ^ p.toReal = 1 := by
        have hM_eq : M ^ p.toReal = ∑ i : ι, ‖u i‖ ^ p.toReal := by
          dsimp [M]
          rw [PiLp.norm_eq_sum hp_pos, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
            Real.rpow_nonneg (norm_nonneg _) _), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        calc ∑ i : ι, (‖u i‖ / M) ^ p.toReal
            = ∑ i : ι, ‖u i‖ ^ p.toReal / M ^ p.toReal := by
              refine Finset.sum_congr rfl fun i _ ↦ Real.div_rpow (norm_nonneg _) hM_pos.le _
          _ = (∑ i : ι, ‖u i‖ ^ p.toReal) / M ^ p.toReal := (Finset.sum_div _ _ _).symm
          _ = 1 := by rw [← hM_eq, div_self (Real.rpow_pos_of_pos hM_pos _).ne']
      rw [hsum_p] at hsum_le
      have hq_sum : ∑ i : ι, ‖u i‖ ^ q.toReal ≤ M ^ q.toReal := by
        have hdiv : (∑ i : ι, ‖u i‖ ^ q.toReal) / M ^ q.toReal ≤ 1 := by
          calc (∑ i : ι, ‖u i‖ ^ q.toReal) / M ^ q.toReal
              = ∑ i : ι, (‖u i‖ / M) ^ q.toReal := by
                rw [Finset.sum_div]
                exact Finset.sum_congr rfl fun i _ ↦
                  (Real.div_rpow (norm_nonneg _) hM_pos.le _).symm
            _ ≤ 1 := hsum_le
        exact (div_le_one (Real.rpow_pos_of_pos hM_pos _)).1 hdiv
      rw [PiLp.norm_eq_sum hq_pos]
      calc (∑ i : ι, ‖u i‖ ^ q.toReal) ^ (1 / q.toReal)
          ≤ (M ^ q.toReal) ^ (1 / q.toReal) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              hq_sum (by positivity)
        _ = M := by rw [← Real.rpow_mul hM_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one]

private theorem norm_toLp_le_of_lt {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hqp : q < p)
    (u : ι → 𝕜) :
    ‖WithLp.toLp q u‖ ≤
      (Fintype.card ι : ℝ) ^ ((q⁻¹).toReal - (p⁻¹).toReal) * ‖WithLp.toLp p u‖ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hq0 : WithLp.toLp q u = 0 := Subsingleton.elim _ _
    have hp0 : WithLp.toLp p u = 0 := Subsingleton.elim _ _
    simp [hq0, hp0]
  have hq_top : q ≠ ∞ := hqp.ne_top
  have hq1 : 1 ≤ q.toReal := by
    simpa using ENNReal.toReal_mono hq_top (Fact.out : 1 ≤ q)
  have hq_pos : 0 < q.toReal := zero_lt_one.trans_le hq1
  have hq_inv : (q⁻¹).toReal = 1 / q.toReal := by
    rw [ENNReal.toReal_inv, one_div]
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp only [ENNReal.inv_top, ENNReal.toReal_zero, sub_zero, hq_inv]
    rw [PiLp.norm_eq_sum hq_pos]
    have hsum : ∑ i : ι, ‖u i‖ ^ q.toReal ≤
        (Fintype.card ι : ℝ) * ‖WithLp.toLp ∞ u‖ ^ q.toReal := by
      calc ∑ i : ι, ‖u i‖ ^ q.toReal
          ≤ ∑ _i : ι, ‖WithLp.toLp ∞ u‖ ^ q.toReal := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact Real.rpow_le_rpow (norm_nonneg _) (PiLp.norm_apply_le (WithLp.toLp ∞ u) i)
              hq_pos.le
        _ = (Fintype.card ι : ℝ) * ‖WithLp.toLp ∞ u‖ ^ q.toReal := by simp
    calc (∑ i : ι, ‖u i‖ ^ q.toReal) ^ (1 / q.toReal)
        ≤ ((Fintype.card ι : ℝ) * ‖WithLp.toLp ∞ u‖ ^ q.toReal) ^ (1 / q.toReal) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            hsum (by positivity)
      _ = (Fintype.card ι : ℝ) ^ (1 / q.toReal) * ‖WithLp.toLp ∞ u‖ := by
          rw [Real.mul_rpow hn_pos.le (Real.rpow_nonneg (norm_nonneg _) _),
            ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
  · have hqpR : q.toReal < p.toReal :=
      (ENNReal.toReal_lt_toReal hq_top hp_top).2 hqp
    have hp_pos : 0 < p.toReal := hq_pos.trans hqpR
    have hp_inv : (p⁻¹).toReal = 1 / p.toReal := by
      rw [ENNReal.toReal_inv, one_div]
    -- Apply Hölder's inequality with `r = p.toReal / q.toReal > 1` and `r' = r / (r - 1)`.
    set r : ℝ := p.toReal / q.toReal
    have hr1 : 1 < r := (one_lt_div hq_pos).2 hqpR
    set r' : ℝ := r / (r - 1)
    have hconj : r.HolderConjugate r' := Real.holderConjugate_iff.2 ⟨hr1, by
      dsimp [r']
      have hsub : r - 1 ≠ 0 := sub_ne_zero.2 hr1.ne'
      field_simp [hsub]
      ring⟩
    have hholder := Real.inner_le_Lp_mul_Lq Finset.univ (fun i : ι ↦ ‖u i‖ ^ q.toReal)
      (fun _ : ι ↦ (1 : ℝ)) hconj
    have hlhs : ∑ i : ι, ‖u i‖ ^ q.toReal * 1 = ∑ i : ι, ‖u i‖ ^ q.toReal := by simp
    have hrhs1 : (∑ i : ι, |‖u i‖ ^ q.toReal| ^ r) ^ (1 / r) = ‖WithLp.toLp p u‖ ^ q.toReal := by
      have hterm : ∀ i : ι, |‖u i‖ ^ q.toReal| ^ r = ‖u i‖ ^ p.toReal := fun i ↦ by
        rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul (norm_nonneg _)]
        dsimp [r]
        rw [mul_div_cancel₀ _ hq_pos.ne']
      simp_rw [hterm]
      rw [PiLp.norm_eq_sum hp_pos, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _)]
      dsimp [r]
      congr 1
      field_simp [hp_pos.ne', hq_pos.ne']
    have hrhs2 : (∑ _i : ι, |(1 : ℝ)| ^ r') ^ (1 / r') = (Fintype.card ι : ℝ) ^ (1 / r') := by
      simp
    rw [hlhs, hrhs1, hrhs2] at hholder
    rw [PiLp.norm_eq_sum hq_pos]
    calc (∑ i : ι, ‖u i‖ ^ q.toReal) ^ (1 / q.toReal)
        ≤ (‖WithLp.toLp p u‖ ^ q.toReal * (Fintype.card ι : ℝ) ^ (1 / r')) ^ (1 / q.toReal) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            hholder (by positivity)
      _ = ‖WithLp.toLp p u‖ * (Fintype.card ι : ℝ) ^ ((1 / r') * (1 / q.toReal)) := by
          rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hn_pos.le _),
            ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq_pos.ne', Real.rpow_one,
            ← Real.rpow_mul hn_pos.le]
      _ = (Fintype.card ι : ℝ) ^ ((q⁻¹).toReal - (p⁻¹).toReal) * ‖WithLp.toLp p u‖ := by
          rw [mul_comm, hq_inv, hp_inv]
          congr 2
          dsimp [r', r]
          have hsub : p.toReal / q.toReal - 1 ≠ 0 := sub_ne_zero.2 hr1.ne'
          field_simp [hp_pos.ne', hq_pos.ne', hsub]

variable (𝕜 ι) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The formal **continuous linear identity operator**
`id_{p,q} : PiLp p (fun _ : ι ↦ 𝕜) →L[𝕜] PiLp q (fun _ : ι ↦ 𝕜)` between finite-dimensional
`ℓ_p` spaces (`1 ≤ p, q ≤ ∞`). -/
noncomputable def idCLM : PiLp p (fun _ : ι ↦ 𝕜) →L[𝕜] PiLp q (fun _ : ι ↦ 𝕜) :=
  LinearMap.mkContinuous
    ((WithLp.linearEquiv q 𝕜 (ι → 𝕜)).symm.toLinearMap.comp
      (WithLp.linearEquiv p 𝕜 (ι → 𝕜)).toLinearMap)
    (if p ≤ q then 1 else (Fintype.card ι : ℝ) ^ ((q⁻¹).toReal - (p⁻¹).toReal))
    (fun u ↦ by
      split_ifs with hpq
      · rw [one_mul]
        exact norm_toLp_le_of_le hpq (WithLp.ofLp u)
      · exact norm_toLp_le_of_lt (lt_of_not_ge hpq) (WithLp.ofLp u))

/-- Defining formula for `PiLp.idCLM` on coordinates. -/
theorem idCLM_def (u : PiLp p (fun _ : ι ↦ 𝕜)) :
    idCLM 𝕜 ι p q u = WithLp.toLp q (WithLp.ofLp u) :=
  (rfl)

/-- Coordinatewise evaluation of `PiLp.idCLM`. -/
@[simp, grind =]
theorem idCLM_apply (u : PiLp p (fun _ : ι ↦ 𝕜)) (i : ι) :
    idCLM 𝕜 ι p q u i = u i := by
  rw [idCLM_def]

/-- When `p = q`, `PiLp.idCLM` is the identity continuous linear map. -/
@[simp]
theorem idCLM_self :
    idCLM 𝕜 ι p p = ContinuousLinearMap.id 𝕜 (PiLp p (fun _ : ι ↦ 𝕜)) := by
  ext u i
  rfl

/-- Composition of formal identity maps between finite `ℓ_p` spaces. -/
@[simp]
theorem idCLM_comp (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    (idCLM 𝕜 ι q r).comp (idCLM 𝕜 ι p q) = idCLM 𝕜 ι p r := by
  ext u i
  rfl

/-- The formal **continuous linear identity equivalence**
`PiLp p (fun _ : ι ↦ 𝕜) ≃L[𝕜] PiLp q (fun _ : ι ↦ 𝕜)` between finite-dimensional `ℓ_p` spaces. -/
noncomputable def idCLE : PiLp p (fun _ : ι ↦ 𝕜) ≃L[𝕜] PiLp q (fun _ : ι ↦ 𝕜) :=
  ContinuousLinearEquiv.ofContinuousLinearMap (idCLM 𝕜 ι p q) (idCLM 𝕜 ι q p)
    (by ext v i; rfl)
    (by ext u i; rfl)

/-- Coercing `PiLp.idCLE` to a continuous linear map yields `PiLp.idCLM`. -/
@[simp]
theorem coe_idCLE :
    ((idCLE 𝕜 ι p q : PiLp p (fun _ : ι ↦ 𝕜) ≃L[𝕜] PiLp q (fun _ : ι ↦ 𝕜)) :
      PiLp p (fun _ : ι ↦ 𝕜) →L[𝕜] PiLp q (fun _ : ι ↦ 𝕜)) = idCLM 𝕜 ι p q :=
  (rfl)

/-- Coordinatewise evaluation of `PiLp.idCLE`. -/
@[simp, grind =]
theorem idCLE_apply (u : PiLp p (fun _ : ι ↦ 𝕜)) (i : ι) :
    idCLE 𝕜 ι p q u i = u i :=
  idCLM_apply 𝕜 ι p q u i

/-- The inverse of `PiLp.idCLE 𝕜 ι p q` is `PiLp.idCLE 𝕜 ι q p`. -/
@[simp, grind =]
theorem idCLE_symm :
    (idCLE 𝕜 ι p q).symm = idCLE 𝕜 ι q p :=
  (rfl)

variable {𝕜 ι p q}

/-- **Exact operator norm of `id_{p,q}` for `p ≤ q`.** Over a nonempty finite index set `ι`,
`‖idCLM 𝕜 ι p q‖ = 1` whenever `p ≤ q`. -/
theorem norm_idCLM_of_le [Nonempty ι] (hpq : p ≤ q) :
    ‖idCLM 𝕜 ι p q‖ = 1 := by
  classical
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
    rw [one_mul]
    exact norm_toLp_le_of_le hpq (WithLp.ofLp u)
  · let i₀ : ι := Classical.arbitrary ι
    let e₀ : PiLp p (fun _ : ι ↦ 𝕜) := PiLp.single p i₀ 1
    have he_p : ‖e₀‖ = 1 := by simp [e₀]
    have hid_e : idCLM 𝕜 ι p q e₀ = PiLp.single q i₀ 1 := by
      ext j
      simp [e₀]
    have he_q : ‖idCLM 𝕜 ι p q e₀‖ = 1 := by simp [hid_e]
    have hbound := (idCLM 𝕜 ι p q).le_opNorm e₀
    rw [he_p, he_q, mul_one] at hbound
    exact hbound

/-- **Exact operator norm of `id_{p,q}` for `q < p`.** Over a nonempty finite index set `ι` of
cardinality `n = Fintype.card ι`, `‖idCLM 𝕜 ι p q‖ = n ^ ((q⁻¹).toReal - (p⁻¹).toReal)` whenever
`q < p`. -/
theorem norm_idCLM_of_lt [Nonempty ι] (hqp : q < p) :
    ‖idCLM 𝕜 ι p q‖ = (Fintype.card ι : ℝ) ^ ((q⁻¹).toReal - (p⁻¹).toReal) := by
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg hn_pos.le _) fun u ↦ ?_
    exact norm_toLp_le_of_lt hqp (WithLp.ofLp u)
  · -- Evaluate at the constant all-ones vector `1`.
    let ones : PiLp p (fun _ : ι ↦ 𝕜) := WithLp.toLp p fun _ ↦ 1
    have hq_top : q ≠ ∞ := hqp.ne_top
    have hq_pos : 0 < q.toReal := lt_of_lt_of_le zero_lt_one <| by
      simpa using ENNReal.toReal_mono hq_top (Fact.out : 1 ≤ q)
    have hones_q : ‖idCLM 𝕜 ι p q ones‖ = (Fintype.card ι : ℝ) ^ ((q⁻¹).toReal) := by
      rw [idCLM_def, PiLp.norm_eq_sum hq_pos]
      have hsum : ∑ _i : ι, ‖(1 : 𝕜)‖ ^ q.toReal = Fintype.card ι := by simp
      change (∑ _i : ι, ‖(1 : 𝕜)‖ ^ q.toReal) ^ (1 / q.toReal) = _
      rw [hsum, one_div, ENNReal.toReal_inv]
    have hones_p : ‖ones‖ = (Fintype.card ι : ℝ) ^ ((p⁻¹).toReal) := by
      rcases eq_or_ne p ∞ with rfl | hp_top
      · simp only [ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero]
        rw [PiLp.norm_eq_ciSup]
        simp [ones]
      · have hp_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one <| by
          simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
        rw [PiLp.norm_eq_sum hp_pos]
        have hsum : ∑ _i : ι, ‖(1 : 𝕜)‖ ^ p.toReal = Fintype.card ι := by simp
        change (∑ _i : ι, ‖(1 : 𝕜)‖ ^ p.toReal) ^ (1 / p.toReal) = _
        rw [hsum, one_div, ENNReal.toReal_inv]
    have hones_p_pos : 0 < ‖ones‖ := by
      rw [hones_p]
      exact Real.rpow_pos_of_pos hn_pos _
    have hbound := (idCLM 𝕜 ι p q).le_opNorm ones
    rw [hones_q, hones_p] at hbound
    rw [Real.rpow_sub hn_pos, div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
    exact hbound

end FiniteLp

end PiLp

namespace TauCeti

section LpBanachMazur

/-- **Banach–Mazur power-law upper bound between finite-dimensional `ℓ_p` spaces.** For every
nonempty finite index type `ι` of cardinality `n = Fintype.card ι` and all `1 ≤ p, q ≤ ∞`,
`d_BM(ℓ_p(ι, 𝕜), ℓ_q(ι, 𝕜)) ≤ n ^ |(p⁻¹).toReal - (q⁻¹).toReal|`. -/
theorem banachMazurDist_piLp_le (𝕜 : Type*) {ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι]
    [Nonempty ι] (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    banachMazurDist 𝕜 (PiLp p (fun _ : ι ↦ 𝕜)) (PiLp q (fun _ : ι ↦ 𝕜)) ≤
      (Fintype.card ι : ℝ) ^ |(p⁻¹).toReal - (q⁻¹).toReal| := by
  rcases le_or_gt p q with hpq | hqp
  · refine (banachMazurDist_le (PiLp.idCLE 𝕜 ι p q)).trans_eq ?_
    rw [PiLp.coe_idCLE, PiLp.idCLE_symm, PiLp.coe_idCLE, PiLp.norm_idCLM_of_le hpq, one_mul]
    rcases hpq.eq_or_lt with rfl | hpq_lt
    · rw [PiLp.norm_idCLM_of_le le_rfl, sub_self, abs_zero, Real.rpow_zero]
    · rw [PiLp.norm_idCLM_of_lt hpq_lt]
      have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
      have hle_inv : (q⁻¹).toReal ≤ (p⁻¹).toReal :=
        ENNReal.toReal_mono (ENNReal.inv_ne_top.2 hp0) (ENNReal.inv_le_inv.2 hpq)
      rw [abs_of_nonneg (sub_nonneg.2 hle_inv)]
  · rw [banachMazurDist_comm]
    refine (banachMazurDist_le (PiLp.idCLE 𝕜 ι q p)).trans_eq ?_
    rw [PiLp.coe_idCLE, PiLp.idCLE_symm, PiLp.coe_idCLE, PiLp.norm_idCLM_of_le hqp.le,
      PiLp.norm_idCLM_of_lt hqp, one_mul, abs_sub_comm]
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
    have hle_inv : (p⁻¹).toReal ≤ (q⁻¹).toReal :=
      ENNReal.toReal_mono (ENNReal.inv_ne_top.2 hq0) (ENNReal.inv_le_inv.2 hqp.le)
    rw [abs_of_nonneg (sub_nonneg.2 hle_inv)]

/-- **Banach–Mazur bound from finite `ℓ_p` to Euclidean `ℓ_2`.** For every nonempty finite index
type `ι` and every `p ∈ [1, ∞]`,
`d_BM(ℓ_p(ι, 𝕜), EuclideanSpace 𝕜 ι) ≤ n ^ |(p⁻¹).toReal - 2⁻¹| ≤ √n`. -/
theorem banachMazurDist_piLp_euclideanSpace_le (𝕜 : Type*) {ι : Type*} [RCLike 𝕜] [Fintype ι]
    [Nonempty ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    banachMazurDist 𝕜 (PiLp p (fun _ : ι ↦ 𝕜)) (EuclideanSpace 𝕜 ι) ≤
        (Fintype.card ι : ℝ) ^ |(p⁻¹).toReal - 2⁻¹| ∧
      (Fintype.card ι : ℝ) ^ |(p⁻¹).toReal - 2⁻¹| ≤ √(Fintype.card ι) := by
  have h1 : banachMazurDist 𝕜 (PiLp p (fun _ : ι ↦ 𝕜)) (EuclideanSpace 𝕜 ι) ≤
      (Fintype.card ι : ℝ) ^ |(p⁻¹).toReal - 2⁻¹| := by
    have h := banachMazurDist_piLp_le (ι := ι) 𝕜 p 2
    have h2inv : ((2 : ℝ≥0∞)⁻¹).toReal = (2⁻¹ : ℝ) := by norm_num
    rwa [h2inv] at h
  refine ⟨h1, ?_⟩
  have hp_inv_nonneg : 0 ≤ (p⁻¹).toReal := ENNReal.toReal_nonneg
  have hp_inv_le_one : (p⁻¹).toReal ≤ 1 := by
    have hle : p⁻¹ ≤ 1 := by simpa using ENNReal.inv_le_inv.2 (Fact.out : 1 ≤ p)
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle
  have habs : |(p⁻¹).toReal - 2⁻¹| ≤ 2⁻¹ := abs_le.2 ⟨by linarith, by linarith⟩
  have hn1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
  calc (Fintype.card ι : ℝ) ^ |(p⁻¹).toReal - 2⁻¹|
      ≤ (Fintype.card ι : ℝ) ^ (2⁻¹ : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 habs
    _ = √(Fintype.card ι) := by rw [Real.sqrt_eq_rpow, one_div]

end LpBanachMazur

/-! ### Exact two-dimensional Banach–Mazur distances (`√2`) and sharpness of John's bound -/

section TwoDimSharpness

/-- Parallelogram lower-bound helper: if `u, v ∈ X` are unit vectors in a normed space whose sum
and difference both have norm `2`, then every continuous linear equivalence
`T : X ≃L[ℝ] EuclideanSpace ℝ ι` satisfies `√2 ≤ ‖T‖ * ‖T⁻¹‖`. -/
private theorem sqrt_two_le_norm_mul_norm_symm_of_parallelogram {X ι : Type*} [Fintype ι]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] {u v : X}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hadd : ‖u + v‖ = 2) (hsub : ‖u - v‖ = 2)
    (T : X ≃L[ℝ] EuclideanSpace ℝ ι) :
    √2 ≤ ‖(T : X →L[ℝ] EuclideanSpace ℝ ι)‖ * ‖(T.symm : EuclideanSpace ℝ ι →L[ℝ] X)‖ := by
  set z₁ := T u
  set z₂ := T v
  have hz₁ : ‖z₁‖ ≤ ‖(T : X →L[ℝ] EuclideanSpace ℝ ι)‖ := by
    simpa [z₁, hu] using (T : X →L[ℝ] EuclideanSpace ℝ ι).le_opNorm u
  have hz₂ : ‖z₂‖ ≤ ‖(T : X →L[ℝ] EuclideanSpace ℝ ι)‖ := by
    simpa [z₂, hv] using (T : X →L[ℝ] EuclideanSpace ℝ ι).le_opNorm v
  have hpara : ‖z₁ + z₂‖ ^ 2 + ‖z₁ - z₂‖ ^ 2 ≤ 4 * ‖(T : X →L[ℝ] EuclideanSpace ℝ ι)‖ ^ 2 := by
    rw [parallelogram_law_with_norm ℝ z₁ z₂]
    have hsq₁ : ‖z₁‖ ^ 2 ≤ ‖(T : X →L[ℝ] EuclideanSpace ℝ ι)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hz₁ 2
    have hsq₂ : ‖z₂‖ ^ 2 ≤ ‖(T : X →L[ℝ] EuclideanSpace ℝ ι)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hz₂ 2
    linarith
  have hmin : ‖z₁ + z₂‖ ^ 2 ≤ 2 * ‖(T : X →L[ℝ] EuclideanSpace ℝ ι)‖ ^ 2 ∨
      ‖z₁ - z₂‖ ^ 2 ≤ 2 * ‖(T : X →L[ℝ] EuclideanSpace ℝ ι)‖ ^ 2 := by
    by_contra! hgt
    linarith
  rcases hmin with hle | hle
  · have hw : ‖z₁ + z₂‖ ≤ √2 * ‖(T : X →L[ℝ] EuclideanSpace ℝ ι)‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (z₁ + z₂)),
        ← Real.sqrt_sq (norm_nonneg (T : X →L[ℝ] EuclideanSpace ℝ ι)),
        ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hle
    have hpre : T.symm (z₁ + z₂) = u + v := by
      simp [z₁, z₂, map_add]
    have h2 : (2 : ℝ) ≤ √2 * (‖(T : X →L[ℝ] EuclideanSpace ℝ ι)‖ *
        ‖(T.symm : EuclideanSpace ℝ ι →L[ℝ] X)‖) := by
      calc (2 : ℝ) = ‖T.symm (z₁ + z₂)‖ := by rw [hpre, hadd]
        _ ≤ ‖(T.symm : EuclideanSpace ℝ ι →L[ℝ] X)‖ * ‖z₁ + z₂‖ :=
            (T.symm : EuclideanSpace ℝ ι →L[ℝ] X).le_opNorm _
        _ ≤ ‖(T.symm : EuclideanSpace ℝ ι →L[ℝ] X)‖ *
              (√2 * ‖(T : X →L[ℝ] EuclideanSpace ℝ ι)‖) := by gcongr
        _ = √2 * (‖(T : X →L[ℝ] EuclideanSpace ℝ ι)‖ *
              ‖(T.symm : EuclideanSpace ℝ ι →L[ℝ] X)‖) := by ring
    have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    exact le_of_mul_le_mul_left (by linarith) (Real.sqrt_pos.2 zero_lt_two)
  · have hw : ‖z₁ - z₂‖ ≤ √2 * ‖(T : X →L[ℝ] EuclideanSpace ℝ ι)‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (z₁ - z₂)),
        ← Real.sqrt_sq (norm_nonneg (T : X →L[ℝ] EuclideanSpace ℝ ι)),
        ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hle
    have hpre : T.symm (z₁ - z₂) = u - v := by
      simp [z₁, z₂, map_sub]
    have h2 : (2 : ℝ) ≤ √2 * (‖(T : X →L[ℝ] EuclideanSpace ℝ ι)‖ *
        ‖(T.symm : EuclideanSpace ℝ ι →L[ℝ] X)‖) := by
      calc (2 : ℝ) = ‖T.symm (z₁ - z₂)‖ := by rw [hpre, hsub]
        _ ≤ ‖(T.symm : EuclideanSpace ℝ ι →L[ℝ] X)‖ * ‖z₁ - z₂‖ :=
            (T.symm : EuclideanSpace ℝ ι →L[ℝ] X).le_opNorm _
        _ ≤ ‖(T.symm : EuclideanSpace ℝ ι →L[ℝ] X)‖ *
              (√2 * ‖(T : X →L[ℝ] EuclideanSpace ℝ ι)‖) := by gcongr
        _ = √2 * (‖(T : X →L[ℝ] EuclideanSpace ℝ ι)‖ *
              ‖(T.symm : EuclideanSpace ℝ ι →L[ℝ] X)‖) := by ring
    have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    exact le_of_mul_le_mul_left (by linarith) (Real.sqrt_pos.2 zero_lt_two)

/-- **Exact planar Banach–Mazur distance for `ℓ_∞^2(ℝ)` (sharpness of John's bound).**
`banachMazurDist ℝ (PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) (EuclideanSpace ℝ (Fin 2)) = √2`. -/
@[simp, grind =]
theorem banachMazurDist_piLp_top_fin_two_euclideanSpace :
    banachMazurDist ℝ (PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) (EuclideanSpace ℝ (Fin 2)) = √2 := by
  have hup := (banachMazurDist_piLp_euclideanSpace_le (ι := Fin 2) ℝ ∞).1.trans
    (banachMazurDist_piLp_euclideanSpace_le (ι := Fin 2) ℝ ∞).2
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hup
  refine le_antisymm hup ?_
  have : Nonempty (PiLp ∞ (fun _ : Fin 2 ↦ ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    ⟨PiLp.idCLE ℝ (Fin 2) ∞ 2⟩
  rw [le_banachMazurDist_iff]
  intro T
  let xPos : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ∞ ![1, 1]
  let xNeg : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ∞ ![1, -1]
  have hxPos : ‖xPos‖ = 1 := by
    rw [PiLp.norm_eq_ciSup]
    refine le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> norm_num [xPos]) ?_
    exact le_ciSup_of_le (Finite.bddAbove_range _) (0 : Fin 2) (by norm_num [xPos])
  have hxNeg : ‖xNeg‖ = 1 := by
    rw [PiLp.norm_eq_ciSup]
    refine le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> norm_num [xNeg]) ?_
    exact le_ciSup_of_le (Finite.bddAbove_range _) (0 : Fin 2) (by norm_num [xNeg])
  have hxAdd : ‖xPos + xNeg‖ = 2 := by
    rw [PiLp.norm_eq_ciSup]
    refine le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> norm_num [xPos, xNeg]) ?_
    exact le_ciSup_of_le (Finite.bddAbove_range _) (0 : Fin 2) (by norm_num [xPos, xNeg])
  have hxSub : ‖xPos - xNeg‖ = 2 := by
    rw [PiLp.norm_eq_ciSup]
    refine le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> norm_num [xPos, xNeg]) ?_
    exact le_ciSup_of_le (Finite.bddAbove_range _) (1 : Fin 2) (by norm_num [xPos, xNeg])
  exact sqrt_two_le_norm_mul_norm_symm_of_parallelogram hxPos hxNeg hxAdd hxSub T

/-- **Exact planar Banach–Mazur distance for `ℓ_1^2(ℝ)` (sharpness of John's bound).**
`banachMazurDist ℝ (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) (EuclideanSpace ℝ (Fin 2)) = √2`. -/
@[simp, grind =]
theorem banachMazurDist_piLp_one_fin_two_euclideanSpace :
    banachMazurDist ℝ (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) (EuclideanSpace ℝ (Fin 2)) = √2 := by
  have hup := (banachMazurDist_piLp_euclideanSpace_le (ι := Fin 2) ℝ 1).1.trans
    (banachMazurDist_piLp_euclideanSpace_le (ι := Fin 2) ℝ 1).2
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hup
  refine le_antisymm hup ?_
  have : Nonempty (PiLp 1 (fun _ : Fin 2 ↦ ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    ⟨PiLp.idCLE ℝ (Fin 2) 1 2⟩
  rw [le_banachMazurDist_iff]
  intro T
  let e₀ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![1, 0]
  let e₁ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![0, 1]
  have he₀ : ‖e₀‖ = 1 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    norm_num [e₀]
  have he₁ : ‖e₁‖ = 1 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    norm_num [e₁]
  have heAdd : ‖e₀ + e₁‖ = 2 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    norm_num [e₀, e₁]
  have heSub : ‖e₀ - e₁‖ = 2 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    norm_num [e₀, e₁]
  exact sqrt_two_le_norm_mul_norm_symm_of_parallelogram he₀ he₁ heAdd heSub T

end TwoDimSharpness

/-! ### Bidual subspace approximation via local reflexivity -/

section LocalReflexivity

variable {𝕜 E X : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Canonical operator-normed group structure on `E**` for `Submodule` signatures. -/
noncomputable local instance instNormedAddCommGroupDoubleDualE :
    NormedAddCommGroup (StrongDual 𝕜 (StrongDual 𝕜 E)) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- Canonical normed `𝕜`-space structure on `E**` used in public signatures over `Submodule`. -/
noncomputable local instance instNormedSpaceDoubleDualE :
    NormedSpace 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)) :=
  ContinuousLinearMap.toNormedSpace

/-- Canonical operator-normed group structure on `X**` for `Submodule` signatures. -/
noncomputable local instance instNormedAddCommGroupDoubleDualX :
    NormedAddCommGroup (StrongDual 𝕜 (StrongDual 𝕜 X)) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- Canonical normed `𝕜`-space structure on `X**` used in public signatures over `Submodule`. -/
noncomputable local instance instNormedSpaceDoubleDualX :
    NormedSpace 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X)) :=
  ContinuousLinearMap.toNormedSpace

/-- **Bidual finite representability.** If a
normed space `E` is finitely representable in `X` over `𝕜 ∈ {ℝ, ℂ}`, then its bidual
`StrongDual 𝕜 (StrongDual 𝕜 E)` is also finitely representable in `X`. -/
theorem FinitelyRepresentable.doubleDual_left (h : FinitelyRepresentable 𝕜 E X) :
    FinitelyRepresentable 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)) X :=
  finitelyRepresentable_doubleDual.trans h

/-- **Bidual subspace Banach–Mazur approximation.** If `E` is finitely representable in `X` over
`𝕜 ∈ {ℝ, ℂ}`, then for every
finite-dimensional subspace `S ⊆ E**` and every `ε > 0`, there exists a subspace `G ⊆ X`
topologically linearly isomorphic to `S` with `banachMazurDist 𝕜 S G < 1 + ε`. -/
theorem FinitelyRepresentable.exists_submodule_banachMazurDist_lt_of_doubleDual
    (h : FinitelyRepresentable 𝕜 E X)
    (S : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E))) [FiniteDimensional 𝕜 S]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Submodule 𝕜 X, Nonempty (S ≃L[𝕜] G) ∧ banachMazurDist 𝕜 S G < 1 + ε :=
  finitelyRepresentable_iff_banachMazurDist_lt.1 h.doubleDual_left S ‹_› ε hε

/-- **Self-bidual subspace Banach–Mazur approximation.** Every finite-dimensional subspace `S` of
the bidual `X**` of a normed space `X` over `𝕜 ∈ {ℝ, ℂ}` lies within Banach–Mazur distance
`< 1 + ε` of an isomorphic subspace `G ⊆ X` for every `ε > 0`. -/
theorem exists_submodule_banachMazurDist_lt_doubleDual
    (S : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X))) [FiniteDimensional 𝕜 S]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Submodule 𝕜 X, Nonempty (S ≃L[𝕜] G) ∧ banachMazurDist 𝕜 S G < 1 + ε :=
  (FinitelyRepresentable.refl 𝕜 X).exists_submodule_banachMazurDist_lt_of_doubleDual S hε

end LocalReflexivity

end TauCeti
