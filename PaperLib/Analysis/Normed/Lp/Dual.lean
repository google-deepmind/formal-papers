module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpHolder
public import TauCeti.Analysis.Normed.Module.Quotient

import PaperLib.Analysis.Fredholm.DirectSumSpectrum
import Mathlib.Logic.Encodable.Basic
import TauCeti.Analysis.Normed.Lp.MapCLM
import TauCeti.Analysis.Normed.Module.Annihilator

/-!
# Continuous Duals, Coordinatewise Isometries, and Quotient Operators on `lp` Direct Sums

This module develops duality and quotient theory under standard Lean axioms for `ℓ^p`-direct sums
`lp E p` of an arbitrary family `E : ι → Type*` of normed vector spaces over an arbitrary index
type `ι` (including empty and uncountable index sets, with no completeness hypothesis on `E i` and
no enumeration chosen on `ι`):

1. **Coordinate series and finite-subset dual norm bounds (`1 ≤ q < ∞`)**: for every continuous
   linear functional `f : StrongDual 𝕜 (lp E q)` over `𝕜 ∈ {ℝ, ℂ}`, each coordinate restriction
   `f.comp (lp.singleContinuousLinearMap 𝕜 E q i)` has norm at most `‖f‖`, `f x` expands
   unconditionally as `∑' i, f (lp.single q i (x i))` when `q ≠ ∞`, and for Hölder conjugate
   exponents `1 < p, q < ∞` every finite subset `s : Finset ι` satisfies
   `∑ i ∈ s, ‖f.comp (lp.singleContinuousLinearMap 𝕜 E q i)‖ ^ p.toReal ≤ ‖f‖ ^ p.toReal`.
2. **Isometric duality of `lp` direct sums (`lp.dualSpaceEquiv`)**: for Hölder conjugate exponents
   `p, q` with `q ≠ ∞`, the series pairing `(g, x) ↦ ∑' i, g i (x i)` identifies
   `lp (fun i ↦ StrongDual 𝕜 (E i)) p` linearly and isometrically with `StrongDual 𝕜 (lp E q)`,
   recovering both `(⨁_i E_i)_{ℓ^1}^* ≅ (⨁_i E_i^*)_{ℓ^∞}` and
   `(⨁_i E_i)_{ℓ^q}^* ≅ (⨁_i E_i^*)_{ℓ^p}` for `1 < q < ∞`, together with exact `tsum` and `ciSup`
   dual-norm formulas.
3. **Coordinatewise isometric equivalences and quotient projections (`1 ≤ p ≤ ∞`)**: a family of
   linear isometric equivalences `e : ∀ i, E i ≃ₗᵢ[𝕜] F i` induces
   `lp.congrLinearIsometryEquiv : lp E p ≃ₗᵢ[𝕜] lp F p`, and a family of closed subspaces
   `D : ∀ i, Submodule 𝕜 (E i)` induces a surjective norm-contractive coordinatewise quotient map
   `lp.quotientMapCLM p D : lp E p →L[𝕜] lp (fun i ↦ E i ⧸ D i) p` whose fiber norms achieve the
   exact infimum `‖y‖` (and `p`-th power infimum `‖y‖ ^ p.toReal` for `p ≠ ∞`), descending to the
   canonical linear isometric isomorphism
   `lp.quotientLinearIsometryEquiv : lp E p ⧸ (quotientMapCLM p D).ker ≃ₗᵢ[𝕜]
   lp (fun i ↦ E i ⧸ D i) p`.
4. **Euclidean block examples and sharpness of `q ≠ ∞`**: explicit self-dual and `ℓ^1`–`ℓ^∞` dual
   instantiations on `fun n : ℕ ↦ EuclideanSpace ℝ (Fin (n + 1))`, paired with a Hahn–Banach
   separation functional on `lp (fun _ : ι ↦ 𝕜) ∞` over any infinite index type `ι` proving that
   the canonical `ℓ^1`–`ℓ^∞` series pairing fails to be surjective at `q = ∞`.

## Main declarations

- `lp.norm_comp_singleCLM_le`, `lp.hasSum_apply_single`, `lp.sum_norm_comp_singleCLM_rpow_le`
- `lp.dualSpaceEquiv`, `lp.dualSpaceEquiv_apply`, `lp.dualSpaceEquiv_apply_single`,
  `lp.dualSpaceEquiv_symm_apply`, `lp.dualSpaceEquiv_symm_apply_apply`
- `lp.norm_rpow_eq_tsum_norm_comp_singleCLM_rpow`, `lp.norm_eq_ciSup_norm_comp_singleCLM`
- `lp.congrLinearIsometryEquiv`, `lp.congrLinearIsometryEquiv_apply`,
  `lp.congrLinearIsometryEquiv_symm_apply`
- `lp.quotientMapCLM`, `lp.quotientMapCLM_apply`, `lp.norm_quotientMapCLM_le`,
  `lp.exists_quotientMapCLM_eq_and_norm_rpow_le`, `lp.exists_quotientMapCLM_eq_and_norm_lt`,
  `lp.surjective_quotientMapCLM`, `lp.sInf_norm_preimage_quotientMapCLM`,
  `lp.sInf_norm_rpow_preimage_quotientMapCLM`, `lp.quotientLinearIsometryEquiv`
- `lp.euclideanBlocksDualEquivTwo`, `lp.euclideanBlocksDualEquivOne`,
  `lp.exists_strongDual_lp_infty_vanish_single`, `lp.not_surjective_dualPairing_one_top`,
  `lp.not_surjective_dualPairing_one_top_nat_real`

## References

* Seungcheol Shin, Myungjoo Kang, *Decomposition of one-layer neural networks via the infinite
  sum of reproducing kernel Banach spaces*, arXiv:2409.18132 (2024) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped ENNReal NNReal

namespace lp

/-! ### Section 1: Coordinate Expansion and Operator-Norm Bounds on `lp E q` -/

section CoordinatesNontriviallyNormed

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [DecidableEq ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- Restricting a continuous linear functional `f` on `lp E q` to the `i`-th coordinate summand does
not increase its operator norm. -/
theorem norm_comp_singleCLM_le (f : StrongDual 𝕜 (lp E q)) (i : ι) :
    ‖f.comp (lp.singleContinuousLinearMap 𝕜 E q i)‖ ≤ ‖f‖ :=
  (f.opNorm_comp_le _).trans
    (mul_le_of_le_one_right (norm_nonneg f) (norm_singleContinuousLinearMap_le i))

/-- For `1 ≤ q < ∞`, every continuous linear functional `f` on `lp E q` expands unconditionally
along coordinate embeddings as `HasSum (fun i ↦ f (lp.single q i (x i))) (f x)`. -/
theorem hasSum_apply_single (hq : q ≠ ∞) (f : StrongDual 𝕜 (lp E q)) (x : lp E q) :
    HasSum (fun i ↦ f (lp.single q i (x i))) (f x) :=
  (lp.hasSum_single hq x).map f f.continuous

end CoordinatesNontriviallyNormed

section CoordinatesRCLike

variable {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {p q : ℝ≥0∞} [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- For Hölder conjugate exponents `1 < p, q < ∞`, the operator norms of the coordinate
restrictions of any `f : StrongDual 𝕜 (lp E q)` satisfy
`∑ i ∈ s, ‖f.comp (lp.singleContinuousLinearMap 𝕜 E q i)‖ ^ p.toReal ≤ ‖f‖ ^ p.toReal` on every
finite index set `s : Finset ι`, with no completeness assumption on `E i`. -/
theorem sum_norm_comp_singleCLM_rpow_le (hp : p ≠ ∞) (hq : q ≠ ∞)
    (f : StrongDual 𝕜 (lp E q)) (s : Finset ι) :
    ∑ i ∈ s, ‖f.comp (lp.singleContinuousLinearMap 𝕜 E q i)‖ ^ p.toReal ≤ ‖f‖ ^ p.toReal := by
  have h := ENNReal.HolderConjugate.toReal_of_ne_top hp hq
  have hp₀ : 0 < p.toReal := h.pos
  have hq₁ : 1 < q.toReal := h.symm.lt
  have hq₀ : 0 < q.toReal := zero_lt_one.trans hq₁
  set c : ι → ℝ := fun i ↦ ‖f.comp (lp.singleContinuousLinearMap 𝕜 E q i)‖
  -- First prove the bound for any strictly-sub-norm nonnegative profile `t` on `s`.
  have hsub (t : ι → ℝ) (ht₀ : ∀ i, 0 ≤ t i)
      (htc : ∀ i, t i = 0 ∨ (0 < t i ∧ t i < c i)) :
      ∑ i ∈ s, t i ^ p.toReal ≤ ‖f‖ ^ p.toReal := by
    have hex (i : ι) : ∃ (w : E i) (r : ℝ),
        ‖w‖ ^ q.toReal = t i ^ p.toReal ∧ t i ^ p.toReal ≤ r ∧
          f (lp.single q i w) = (r : 𝕜) := by
      rcases htc i with h0 | ⟨ht_pos, ht_lt⟩
      · refine ⟨0, 0, ?_, ?_, ?_⟩
        · simp [h0, Real.zero_rpow hp₀.ne', Real.zero_rpow hq₀.ne']
        · simp [h0, Real.zero_rpow hp₀.ne']
        · simp
      · have hnot : ¬ ∀ u : E i, ‖(f.comp (lp.singleContinuousLinearMap 𝕜 E q i)) u‖ ≤
            t i * ‖u‖ := by
          intro hb
          have hle := (f.comp (lp.singleContinuousLinearMap 𝕜 E q i)).opNorm_le_bound
            (ht₀ i) hb
          linarith
        push Not at hnot
        obtain ⟨u, hu⟩ := hnot
        have hu_pos : 0 < ‖u‖ := by
          by_contra! hu0
          have huz : u = 0 := norm_eq_zero.1 (le_antisymm hu0 (norm_nonneg u))
          simp [huz] at hu
        let u₁ : E i := ((‖u‖⁻¹ : ℝ) : 𝕜) • u
        have hu₁_norm : ‖u₁‖ = 1 := by
          rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hu_pos.le),
            inv_mul_cancel₀ hu_pos.ne']
        have hu₁_val : t i < ‖f (lp.single q i u₁)‖ := by
          have hfu : ‖f (lp.single q i u₁)‖ = ‖f (lp.single q i u)‖ / ‖u‖ := by
            simp only [u₁, lp.single_smul, map_smul, norm_smul, RCLike.norm_ofReal,
              abs_of_nonneg (inv_nonneg.2 hu_pos.le), div_eq_inv_mul]
          rw [hfu, lt_div_iff₀ hu_pos]
          simpa using hu
        obtain ⟨θ, hθ_norm, hθ_eq⟩ := RCLike.exists_norm_eq_mul_self (f (lp.single q i u₁))
        let scale : ℝ := t i ^ (p.toReal - 1)
        have hscale_nn : 0 ≤ scale := Real.rpow_nonneg ht_pos.le _
        let w : E i := (scale : 𝕜) • (θ • u₁)
        let r : ℝ := scale * ‖f (lp.single q i u₁)‖
        refine ⟨w, r, ?_, ?_, ?_⟩
        · have hw_norm : ‖w‖ = scale := by
            rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hscale_nn, norm_smul, hθ_norm,
              hu₁_norm, mul_one, mul_one]
          rw [hw_norm, ← Real.rpow_mul ht_pos.le, h.sub_one_mul_conj]
        · calc t i ^ p.toReal
              = scale * t i := by
                dsimp [scale]
                rw [← Real.rpow_add_one ht_pos.ne', sub_add_cancel]
            _ ≤ scale * ‖f (lp.single q i u₁)‖ :=
                mul_le_mul_of_nonneg_left hu₁_val.le hscale_nn
        · simp only [w, r, lp.single_smul, map_smul, smul_eq_mul]
          rw [← hθ_eq, RCLike.ofReal_mul]
    choose w r hw_norm htr hfw using hex
    let W : lp E q := ∑ i ∈ s, lp.single q i (w i)
    set S := ∑ i ∈ s, t i ^ p.toReal
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (ht₀ i) _
    have hW_norm : ‖W‖ ^ q.toReal = S := by
      rw [lp.norm_sum_single hq₀]
      exact Finset.sum_congr rfl fun i _ ↦ hw_norm i
    have hr_nn : 0 ≤ ∑ i ∈ s, r i :=
      hS_nn.trans (Finset.sum_le_sum fun i _ ↦ htr i)
    have hfW : ‖f W‖ = ∑ i ∈ s, r i := by
      have hfW_eq : f W = ((∑ i ∈ s, r i : ℝ) : 𝕜) := by
        simp [W, map_sum, hfw]
      rw [hfW_eq, RCLike.norm_ofReal, abs_of_nonneg hr_nn]
    have hSW : ‖W‖ ^ q.toReal ≤ ‖f‖ * ‖W‖ := by
      calc ‖W‖ ^ q.toReal
          = S := hW_norm
        _ ≤ ∑ i ∈ s, r i := Finset.sum_le_sum fun i _ ↦ htr i
        _ = ‖f W‖ := hfW.symm
        _ ≤ ‖f‖ * ‖W‖ := f.le_opNorm W
    rcases (norm_nonneg W).eq_or_lt with hW₀ | hW₀
    · rw [← hW_norm, ← hW₀, Real.zero_rpow hq₀.ne']
      positivity
    · have hle : ‖W‖ ^ (q.toReal - 1) ≤ ‖f‖ := by
        rw [Real.rpow_sub_one hW₀.ne', div_le_iff₀ hW₀]
        exact hSW
      calc S = (‖W‖ ^ (q.toReal - 1)) ^ p.toReal := by
            rw [← Real.rpow_mul hW₀.le, h.symm.sub_one_mul_conj, hW_norm]
        _ ≤ ‖f‖ ^ p.toReal := Real.rpow_le_rpow (by positivity) hle hp₀.le
  -- Deduce the exact inequality by multiplicative scaling `t i = λ * c i` for `λ ∈ (0, 1)`.
  set S := ∑ i ∈ s, c i ^ p.toReal
  set B := ‖f‖ ^ p.toReal
  have hB_nn : 0 ≤ B := Real.rpow_nonneg (norm_nonneg f) _
  by_contra! hBS
  have hS_pos : 0 < S := hB_nn.trans_lt hBS
  let θ : ℝ := (B + S) / (2 * S)
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < 1 := by
    dsimp [θ]
    rw [div_lt_one (by positivity)]
    linarith
  let r : ℝ := θ ^ (1 / p.toReal)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hθ_pos _
  have hr_lt : r < 1 := Real.rpow_lt_one hθ_pos.le hθ_lt (one_div_pos.2 hp₀)
  have hr_pow : r ^ p.toReal = θ := by
    dsimp [r]
    rw [← Real.rpow_mul hθ_pos.le, one_div_mul_cancel hp₀.ne', Real.rpow_one]
  have hstep := hsub (fun i ↦ r * c i) (fun i ↦ mul_nonneg hr_pos.le (norm_nonneg _)) fun i ↦ by
    rcases (norm_nonneg (f.comp (lp.singleContinuousLinearMap 𝕜 E q i))).eq_or_lt with hc0 | hc_pos
    · left
      dsimp [c]
      rw [← hc0, mul_zero]
    · right
      exact ⟨mul_pos hr_pos hc_pos, mul_lt_of_lt_one_left hc_pos hr_lt⟩
  have hsum_eq : (∑ i ∈ s, (r * c i) ^ p.toReal) = θ * S := by
    calc ∑ i ∈ s, (r * c i) ^ p.toReal
        = ∑ i ∈ s, r ^ p.toReal * c i ^ p.toReal :=
          Finset.sum_congr rfl fun i _ ↦ Real.mul_rpow hr_pos.le (norm_nonneg _)
      _ = r ^ p.toReal * S := (Finset.mul_sum ..).symm
      _ = θ * S := by rw [hr_pow]
  rw [hsum_eq] at hstep
  have hθS : θ * S = (B + S) / 2 := by
    dsimp [θ]
    field_simp [hS_pos.ne']
  linarith

end CoordinatesRCLike

/-! ### Section 2: Isometric Duality of `lp` Direct Sums (`lp.dualSpaceEquiv`) -/

section DualSpaceEquiv

section Helpers

variable {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

private theorem memℓp_comp_singleCLM (hq : q ≠ ∞) (f : StrongDual 𝕜 (lp E q)) :
    Memℓp (fun i ↦ f.comp (lp.singleContinuousLinearMap 𝕜 E q i)) p := by
  rcases eq_or_ne p ∞ with rfl | hp
  · refine memℓp_infty ⟨‖f‖, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact norm_comp_singleCLM_le f i
  · exact memℓp_gen' (sum_norm_comp_singleCLM_rpow_le hp hq f)

private theorem norm_le_of_forall_eq_comp_singleCLM (hq : q ≠ ∞)
    (f : StrongDual 𝕜 (lp E q)) (g : lp (fun i ↦ StrongDual 𝕜 (E i)) p)
    (hg : ∀ i, g i = f.comp (lp.singleContinuousLinearMap 𝕜 E q i)) : ‖g‖ ≤ ‖f‖ := by
  rcases eq_or_ne p ∞ with rfl | hp
  · exact norm_le_of_forall_le (norm_nonneg f) fun i ↦ hg i ▸ norm_comp_singleCLM_le f i
  · have hp₀ : 0 < p.toReal := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero p q) hp
    refine norm_le_of_forall_sum_le hp₀ (norm_nonneg f) fun s ↦ ?_
    simpa only [hg] using sum_norm_comp_singleCLM_rpow_le hp hq f s

end Helpers

/-- **Isometric duality of `ℓ^q`-direct sums of normed spaces (`1 ≤ q < ∞`).**
Over `𝕜 ∈ {ℝ, ℂ}`, for any index type `ι`, any family `E : ι → Type*` of normed `𝕜`-spaces, and
Hölder conjugate exponents `p` and `q` with `q ≠ ∞`, the series pairing
`(g, x) ↦ ∑' i, g i (x i)` identifies `lp (fun i ↦ StrongDual 𝕜 (E i)) p` linearly and
isometrically with `StrongDual 𝕜 (lp E q)`. -/
def dualSpaceEquiv (𝕜 : Type*) {ι : Type*} (E : ι → Type*) (p q : ℝ≥0∞)
    [RCLike 𝕜] [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hq : q ≠ ∞) :
    lp (fun i ↦ StrongDual 𝕜 (E i)) p ≃ₗᵢ[𝕜] StrongDual 𝕜 (lp E q) :=
  let hid (i : ι) : ‖ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 (E i))‖ ≤ ((1 : ℝ≥0) : ℝ) := by
    simpa only [NNReal.coe_one] using ContinuousLinearMap.norm_id_le
  let P : lp (fun i ↦ StrongDual 𝕜 (E i)) p →L[𝕜] StrongDual 𝕜 (lp E q) :=
    dualPairing p q (fun i ↦ ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 (E i))) hid
  LinearIsometryEquiv.ofSurjective
    { P.toLinearMap with
      norm_map' := fun g ↦ by
        classical
        have hP (i : ι) : (P g).comp (lp.singleContinuousLinearMap 𝕜 E q i) = g i := by
          ext v
          change (∑' j, g j (lp.single q i v j)) = g i v
          have hterm : (fun j ↦ g j (lp.single q i v j)) =
              fun j ↦ if j = i then g i v else 0 := by
            funext j
            rcases eq_or_ne j i with rfl | hji
            · simp
            · simp [hji]
          rw [hterm, tsum_ite_eq]
        refine le_antisymm ((P.le_opNorm g).trans ?_)
          (norm_le_of_forall_eq_comp_singleCLM hq (P g) g fun i ↦ (hP i).symm)
        simpa using mul_le_mul_of_nonneg_right
          (norm_dualPairing (p := p) (q := q)
            (fun i ↦ ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 (E i))) hid)
          (norm_nonneg g) }
    fun f ↦ by
      classical
      refine ⟨⟨fun i ↦ f.comp (lp.singleContinuousLinearMap 𝕜 E q i),
          memℓp_comp_singleCLM hq f⟩, ContinuousLinearMap.ext fun x ↦ ?_⟩
      change (∑' i, f (lp.single q i (x i))) = f x
      exact (hasSum_apply_single hq f x).tsum_eq

section API

variable {𝕜 ι : Type*} [RCLike 𝕜]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- The forward duality isomorphism `lp.dualSpaceEquiv` acts by the series `∑' i, g i (x i)`. -/
@[simp, grind =]
theorem dualSpaceEquiv_apply (hq : q ≠ ∞)
    (g : lp (fun i ↦ StrongDual 𝕜 (E i)) p) (x : lp E q) :
    dualSpaceEquiv 𝕜 E p q hq g x = ∑' i, g i (x i) := by
  rfl

variable [DecidableEq ι]

/-- On a single-coordinate vector `lp.single q i v`, `lp.dualSpaceEquiv` evaluates `g i` at `v`. -/
theorem dualSpaceEquiv_apply_single (hq : q ≠ ∞)
    (g : lp (fun i ↦ StrongDual 𝕜 (E i)) p) (i : ι) (v : E i) :
    dualSpaceEquiv 𝕜 E p q hq g (lp.single q i v) = g i v := by
  rw [dualSpaceEquiv_apply]
  have hterm : (fun j ↦ g j (lp.single q i v j)) = fun j ↦ if j = i then g i v else 0 := by
    funext j
    rcases eq_or_ne j i with rfl | hji
    · simp
    · simp [hji]
  rw [hterm, tsum_ite_eq]

/-- The inverse of `lp.dualSpaceEquiv` restricts a functional on `lp E q` to each coordinate
summand via `lp.singleContinuousLinearMap`. -/
@[simp, grind =]
theorem dualSpaceEquiv_symm_apply (hq : q ≠ ∞)
    (f : StrongDual 𝕜 (lp E q)) (i : ι) :
    (dualSpaceEquiv 𝕜 E p q hq).symm f i = f.comp (lp.singleContinuousLinearMap 𝕜 E q i) := by
  ext v
  have h := congrArg (fun φ : StrongDual 𝕜 (lp E q) ↦ φ (lp.single q i v))
    ((dualSpaceEquiv 𝕜 E p q hq).apply_symm_apply f)
  rwa [dualSpaceEquiv_apply_single] at h

/-- Pointwise evaluation of `(lp.dualSpaceEquiv 𝕜 E p q hq).symm f i` at `v : E i`. -/
theorem dualSpaceEquiv_symm_apply_apply (hq : q ≠ ∞)
    (f : StrongDual 𝕜 (lp E q)) (i : ι) (v : E i) :
    (dualSpaceEquiv 𝕜 E p q hq).symm f i v = f (lp.single q i v) := by
  simp

omit [Fact (1 ≤ p)] in
/-- For Hölder conjugate exponents `1 < p, q < ∞`, the `p`-th power of the operator norm of a
functional `f : StrongDual 𝕜 (lp E q)` equals the sum of the `p`-th powers of the norms of its
coordinate restrictions. -/
theorem norm_rpow_eq_tsum_norm_comp_singleCLM_rpow (hp : p ≠ ∞) (hq : q ≠ ∞)
    (f : StrongDual 𝕜 (lp E q)) :
    ‖f‖ ^ p.toReal = ∑' i, ‖f.comp (lp.singleContinuousLinearMap 𝕜 E q i)‖ ^ p.toReal := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  rw [← (dualSpaceEquiv 𝕜 E p q hq).symm.norm_map f,
    lp.norm_rpow_eq_tsum (ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero p q) hp)]
  simp only [dualSpaceEquiv_symm_apply]

/-- The operator norm of a continuous linear functional `f : StrongDual 𝕜 (lp E 1)` is the supremum
of the operator norms of its coordinate restrictions (`0` when `ι` is empty). -/
theorem norm_eq_ciSup_norm_comp_singleCLM (f : StrongDual 𝕜 (lp E 1)) :
    ‖f‖ = ⨆ i, ‖f.comp (lp.singleContinuousLinearMap 𝕜 E 1 i)‖ := by
  rw [← (dualSpaceEquiv 𝕜 E ∞ 1 ENNReal.one_ne_top).symm.norm_map f, lp.norm_eq_ciSup]
  simp only [dualSpaceEquiv_symm_apply]

end API

end DualSpaceEquiv

/-! ### Section 3: Coordinatewise Isometric Isomorphisms (`lp.congrLinearIsometryEquiv`) -/

section CongrLinearIsometryEquiv

/-- A family of coordinatewise linear isometric equivalences `e : ∀ i, E i ≃ₗᵢ[𝕜] F i` induces a
linear isometric equivalence `lp E p ≃ₗᵢ[𝕜] lp F p` for every `1 ≤ p ≤ ∞` over any normed field
`𝕜`. -/
def congrLinearIsometryEquiv (𝕜 : Type*) {ι : Type*} {E F : ι → Type*} (p : ℝ≥0∞)
    [NormedField 𝕜]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]
    [Fact (1 ≤ p)] (e : ∀ i, E i ≃ₗᵢ[𝕜] F i) :
    lp E p ≃ₗᵢ[𝕜] lp F p where
  toFun x := ⟨fun i ↦ e i (x i), by
    have hnorm : (fun i ↦ ‖e i (x i)‖) = fun i ↦ ‖x i‖ := funext fun i ↦ (e i).norm_map (x i)
    exact Memℓp.of_norm (hnorm ▸ (lp.memℓp x).norm)⟩
  invFun y := ⟨fun i ↦ (e i).symm (y i), by
    have hnorm : (fun i ↦ ‖(e i).symm (y i)‖) = fun i ↦ ‖y i‖ :=
      funext fun i ↦ (e i).symm.norm_map (y i)
    exact Memℓp.of_norm (hnorm ▸ (lp.memℓp y).norm)⟩
  left_inv x := lp.ext <| funext fun i ↦ (e i).symm_apply_apply (x i)
  right_inv y := lp.ext <| funext fun i ↦ (e i).apply_symm_apply (y i)
  map_add' x y := lp.ext <| funext fun i ↦ (e i).map_add (x i) (y i)
  map_smul' c x := lp.ext <| funext fun i ↦ (e i).map_smul c (x i)
  norm_map' x := by
    rcases p.trichotomy with rfl | rfl | hp
    · exact absurd rfl (zero_lt_one.trans_le (Fact.out : 1 ≤ (0 : ℝ≥0∞))).ne'
    · simp only [lp.norm_eq_ciSup]
      exact congrArg sSup (Set.ext fun r ↦ ⟨fun ⟨i, hi⟩ ↦ ⟨i, ((e i).norm_map (x i)).symm.trans hi⟩,
        fun ⟨i, hi⟩ ↦ ⟨i, ((e i).norm_map (x i)).trans hi⟩⟩)
    · simp only [lp.norm_eq_tsum_rpow hp]
      congr 1
      refine tsum_congr fun i ↦ ?_
      exact congrArg (· ^ p.toReal) ((e i).norm_map (x i))

section CongrAPI

variable {𝕜 ι : Type*} {E F G : ι → Type*} {p : ℝ≥0∞}
  [NormedField 𝕜]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]
  [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace 𝕜 (G i)]
  [Fact (1 ≤ p)]

/-- Coordinate evaluation of `lp.congrLinearIsometryEquiv`. -/
@[simp, grind =]
theorem congrLinearIsometryEquiv_apply (e : ∀ i, E i ≃ₗᵢ[𝕜] F i) (x : lp E p) (i : ι) :
    congrLinearIsometryEquiv 𝕜 p e x i = e i (x i) := by
  rfl

/-- Coordinate evaluation of `(lp.congrLinearIsometryEquiv 𝕜 p e).symm`. -/
@[simp, grind =]
theorem congrLinearIsometryEquiv_symm_apply (e : ∀ i, E i ≃ₗᵢ[𝕜] F i) (y : lp F p) (i : ι) :
    (congrLinearIsometryEquiv 𝕜 p e).symm y i = (e i).symm (y i) := by
  rfl

/-- Symmetry of `lp.congrLinearIsometryEquiv` commutes with coordinatewise `.symm`. -/
theorem congrLinearIsometryEquiv_symm (e : ∀ i, E i ≃ₗᵢ[𝕜] F i) :
    (congrLinearIsometryEquiv 𝕜 p e).symm =
      congrLinearIsometryEquiv 𝕜 p (fun i ↦ (e i).symm) := by
  rfl

/-- Coordinatewise identity equivalences induce the identity equivalence on `lp E p`. -/
@[simp]
theorem congrLinearIsometryEquiv_refl :
    congrLinearIsometryEquiv 𝕜 p (fun i ↦ LinearIsometryEquiv.refl 𝕜 (E i)) =
      LinearIsometryEquiv.refl 𝕜 (lp E p) := by
  ext x i
  rfl

/-- Transitivity of `lp.congrLinearIsometryEquiv` commutes with coordinatewise `.trans`. -/
theorem congrLinearIsometryEquiv_trans (e : ∀ i, E i ≃ₗᵢ[𝕜] F i) (e' : ∀ i, F i ≃ₗᵢ[𝕜] G i) :
    (congrLinearIsometryEquiv 𝕜 p e).trans (congrLinearIsometryEquiv 𝕜 p e') =
      congrLinearIsometryEquiv 𝕜 p (fun i ↦ (e i).trans (e' i)) := by
  ext x i
  rfl

/-- Action of `lp.congrLinearIsometryEquiv` on single-coordinate vectors. -/
theorem congrLinearIsometryEquiv_single [DecidableEq ι] (e : ∀ i, E i ≃ₗᵢ[𝕜] F i)
    (i : ι) (v : E i) :
    congrLinearIsometryEquiv 𝕜 p e (lp.single p i v) = lp.single p i (e i v) := by
  ext j
  rcases eq_or_ne j i with rfl | hji
  · simp
  · simp [Pi.single_eq_of_ne hji]

end CongrAPI

end CongrLinearIsometryEquiv

/-! ### Section 4: Coordinatewise Quotient Operators and Isometric Quotient Identification -/

section QuotientMapCLM

variable {𝕜 ι : Type*} {E : ι → Type*} [NontriviallyNormedField 𝕜]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]

/-- **Coordinatewise quotient projection on `lp E p` (`1 ≤ p ≤ ∞`).**
Given closed `𝕜`-submodules `D : ∀ i, Submodule 𝕜 (E i)`, `lp.quotientMapCLM p D` applies the
canonical quotient map `(D i).mkQL : E i →L[𝕜] E i ⧸ D i` in every coordinate. -/
def quotientMapCLM (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (D : ∀ i, Submodule 𝕜 (E i)) [∀ i, IsClosed (D i : Set (E i))] :
    lp E p →L[𝕜] lp (fun i ↦ E i ⧸ D i) p :=
  lp.mapCLM p (fun i ↦ (D i).mkQL) zero_le_one (fun i ↦ Submodule.norm_mkQL_le (D i))

section QuotientAPI

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]
  (D : ∀ i, Submodule 𝕜 (E i)) [∀ i, IsClosed (D i : Set (E i))]

/-- Coordinate formula for `lp.quotientMapCLM`. -/
@[simp, grind =]
theorem quotientMapCLM_apply (x : lp E p) (i : ι) :
    quotientMapCLM p D x i = Submodule.Quotient.mk (x i) := by
  rfl

/-- Action of `lp.quotientMapCLM` on single-coordinate vectors. -/
theorem quotientMapCLM_single [DecidableEq ι] (i : ι) (v : E i) :
    quotientMapCLM p D (lp.single p i v) = lp.single p i (Submodule.Quotient.mk v) :=
  lp.mapCLM_single (fun j ↦ (D j).mkQL) zero_le_one (fun j ↦ Submodule.norm_mkQL_le (D j)) i v

/-- The coordinatewise quotient map `lp.quotientMapCLM` has operator norm at most `1`. -/
theorem norm_quotientMapCLM_le : ‖quotientMapCLM p D‖ ≤ 1 :=
  lp.norm_mapCLM_le p (fun i ↦ (D i).mkQL) zero_le_one (fun i ↦ Submodule.norm_mkQL_le (D i))

/-- Pointwise norm contraction `‖quotientMapCLM p D x‖ ≤ ‖x‖`. -/
theorem norm_quotientMapCLM_apply_le (x : lp E p) :
    ‖quotientMapCLM p D x‖ ≤ ‖x‖ := by
  simpa only [one_mul] using (quotientMapCLM p D).le_of_opNorm_le (norm_quotientMapCLM_le p D) x

/-- Membership in the kernel of `lp.quotientMapCLM p D` is coordinatewise membership in `D i`. -/
theorem mem_ker_quotientMapCLM_iff (x : lp E p) :
    x ∈ (quotientMapCLM p D).ker ↔ ∀ i, x i ∈ D i := by
  rw [LinearMap.mem_ker, lp.ext_iff]
  simp only [ContinuousLinearMap.coe_coe, quotientMapCLM_apply, FunLike.coe_zero, Pi.zero_apply,
    funext_iff, Submodule.Quotient.mk_eq_zero]

/-- **Approximate `p`-th power norm lifting for `lp.quotientMapCLM` (`1 ≤ p < ∞`).**
For any `p ≠ ∞`, `y : lp (fun i ↦ E i ⧸ D i) p`, and `δ > 0`, there exists `x : lp E p` lifting `y`
with `‖x‖ ^ p.toReal ≤ ‖y‖ ^ p.toReal + δ`, over an arbitrary (possibly uncountable) index type
`ι`. -/
theorem exists_quotientMapCLM_eq_and_norm_rpow_le (hp : p ≠ ∞)
    (y : lp (fun i ↦ E i ⧸ D i) p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x : lp E p, quotientMapCLM p D x = y ∧ ‖x‖ ^ p.toReal ≤ ‖y‖ ^ p.toReal + δ := by
  classical
  have hp₀ : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  have hy_sum : Summable (fun i ↦ ‖y i‖ ^ p.toReal) := (lp.memℓp y).summable hp₀
  set S : Set ι := Function.support (fun i ↦ ‖y i‖ ^ p.toReal)
  have hS_cnt : S.Countable := hy_sum.countable_support
  have : Countable S := hS_cnt.to_subtype
  obtain ⟨e, he⟩ := exists_injective_nat S
  let e' : ι → ℕ := fun i ↦ if hi : i ∈ S then e ⟨i, hi⟩ else 0
  let w : ι → ℝ := fun i ↦ if i ∈ S then δ * ((1 / 2 : ℝ) ^ (e' i + 1)) else 0
  have hw_sum_le (s : Finset ι) : ∑ i ∈ s, w i ≤ δ := by
    let s_S : Finset ι := s.filter (· ∈ S)
    have hsub : ∑ i ∈ s, w i = ∑ i ∈ s_S, δ * ((1 / 2 : ℝ) ^ (e' i + 1)) := by
      have h1 : ∑ i ∈ s, w i = ∑ i ∈ s_S, w i :=
        (Finset.sum_subset (Finset.filter_subset _ s) fun i hi hni ↦ by
          have hnot : i ∉ S := fun hs ↦ hni (Finset.mem_filter.2 ⟨hi, hs⟩)
          simp [w, hnot]).symm
      rw [h1]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hs : i ∈ S := (Finset.mem_filter.1 hi).2
      simp [w, hs]
    rw [hsub, ← Finset.mul_sum]
    have hinj : ∀ i ∈ s_S, ∀ j ∈ s_S, e' i = e' j → i = j := by
      intro i hi j hj hij
      have hsi : i ∈ S := (Finset.mem_filter.1 hi).2
      have hsj : j ∈ S := (Finset.mem_filter.1 hj).2
      dsimp [e'] at hij
      rw [dite_eq_left hsi, dite_eq_left hsj] at hij
      exact congrArg Subtype.val (he hij)
    have himg : (∑ i ∈ s_S, (1 / 2 : ℝ) ^ (e' i + 1)) =
        ∑ k ∈ s_S.image e', (1 / 2 : ℝ) ^ (k + 1) :=
      (Finset.sum_image (f := fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) hinj).symm
    rw [himg]
    have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        (add_left_injective 1)
    have htsum : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
      have h1 : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) = fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k :=
        funext fun k ↦ by ring
      rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hle1 : ∑ k ∈ s_S.image e', (1 / 2 : ℝ) ^ (k + 1) ≤ 1 :=
      (hgeom.sum_le_tsum (s_S.image e') fun _ _ ↦ by positivity).trans_eq htsum
    calc δ * ∑ k ∈ s_S.image e', (1 / 2 : ℝ) ^ (k + 1)
        ≤ δ * 1 := mul_le_mul_of_nonneg_left hle1 hδ.le
      _ = δ := mul_one δ
  have hlift (i : ι) :
      ∃ v : E i, Submodule.Quotient.mk v = y i ∧ ‖v‖ ^ p.toReal ≤ ‖y i‖ ^ p.toReal + w i := by
    by_cases hi : i ∈ S
    · have hwi_pos : 0 < w i := by
        dsimp [w]
        rw [ite_eq_left hi]
        positivity
      let r : ℝ := (‖y i‖ ^ p.toReal + w i) ^ (1 / p.toReal)
      have hr_pos : 0 < r := Real.rpow_pos_of_pos (by positivity) _
      have hr_pow : r ^ p.toReal = ‖y i‖ ^ p.toReal + w i := by
        dsimp [r]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp₀.ne', Real.rpow_one]
      have hy_lt_r : ‖y i‖ < r := by
        refine (Real.rpow_lt_rpow_iff (norm_nonneg _) hr_pos.le hp₀).1 ?_
        linarith [hr_pow]
      obtain ⟨v, hv_mk, hv_lt⟩ := Submodule.Quotient.norm_mk_lt (y i) (sub_pos.2 hy_lt_r)
      have hv_le : ‖v‖ ≤ r := by linarith
      refine ⟨v, hv_mk, ?_⟩
      exact (Real.rpow_le_rpow (norm_nonneg v) hv_le hp₀.le).trans_eq hr_pow
    · have hy0_pow : ‖y i‖ ^ p.toReal = 0 := Function.notMem_support.1 hi
      have hy0_norm : ‖y i‖ = 0 :=
        (Real.rpow_eq_zero (norm_nonneg _) hp₀.ne').1 hy0_pow
      have hy0 : y i = 0 := norm_eq_zero.1 hy0_norm
      refine ⟨0, by simp [hy0], ?_⟩
      simp [hy0_pow, w, hi, Real.zero_rpow hp₀.ne']
  choose x hx_mk hx_pow using hlift
  have hsum_bound (s : Finset ι) : ∑ i ∈ s, ‖x i‖ ^ p.toReal ≤ ‖y‖ ^ p.toReal + δ := by
    calc ∑ i ∈ s, ‖x i‖ ^ p.toReal
        ≤ ∑ i ∈ s, (‖y i‖ ^ p.toReal + w i) := Finset.sum_le_sum fun i _ ↦ hx_pow i
      _ = (∑ i ∈ s, ‖y i‖ ^ p.toReal) + ∑ i ∈ s, w i := Finset.sum_add_distrib
      _ ≤ ‖y‖ ^ p.toReal + δ :=
          add_le_add (lp.sum_rpow_le_norm_rpow hp₀ y s) (hw_sum_le s)
  let X : lp E p := ⟨x, memℓp_gen' hsum_bound⟩
  refine ⟨X, lp.ext (funext hx_mk), ?_⟩
  rw [lp.norm_rpow_eq_tsum hp₀]
  exact ((lp.memℓp X).summable hp₀).tsum_le_of_sum_le hsum_bound

/-- **Approximate norm lifting for `lp.quotientMapCLM` (`1 ≤ p ≤ ∞`).**
For every `1 ≤ p ≤ ∞`, every `y : lp (fun i ↦ E i ⧸ D i) p`, and every `ε > 0`, there exists
`x : lp E p` with `quotientMapCLM p D x = y` and `‖x‖ < ‖y‖ + ε`. -/
theorem exists_quotientMapCLM_eq_and_norm_lt
    (y : lp (fun i ↦ E i ⧸ D i) p) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : lp E p, quotientMapCLM p D x = y ∧ ‖x‖ < ‖y‖ + ε := by
  rcases eq_or_ne p ∞ with rfl | hp
  · have hlift (i : ι) :
        ∃ v : E i, Submodule.Quotient.mk v = y i ∧ ‖v‖ < ‖y i‖ + ε / 2 :=
      Submodule.Quotient.norm_mk_lt (y i) (half_pos hε)
    choose x hx_mk hx_lt using hlift
    have hx_le (i : ι) : ‖x i‖ ≤ ‖y‖ + ε / 2 := by
      linarith [hx_lt i, lp.norm_apply_le_norm ENNReal.top_ne_zero y i]
    let X : lp E ∞ := ⟨x, memℓp_infty ⟨‖y‖ + ε / 2, by rintro _ ⟨i, rfl⟩; exact hx_le i⟩⟩
    refine ⟨X, lp.ext (funext hx_mk), ?_⟩
    have hX_le : ‖X‖ ≤ ‖y‖ + ε / 2 :=
      lp.norm_le_of_forall_le (by linarith [norm_nonneg y]) hx_le
    linarith
  · have hp₀ : 0 < p.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
    let target : ℝ := ‖y‖ + ε / 2
    have htarget_gt : ‖y‖ < target := by dsimp [target]; linarith
    have htarget_pos : 0 < target := (norm_nonneg y).trans_lt htarget_gt
    have hδ : 0 < target ^ p.toReal - ‖y‖ ^ p.toReal :=
      sub_pos.2 (Real.rpow_lt_rpow (norm_nonneg y) htarget_gt hp₀)
    obtain ⟨x, hx_eq, hx_pow⟩ := exists_quotientMapCLM_eq_and_norm_rpow_le p D hp y hδ
    have hx_le : ‖x‖ ≤ target := by
      refine (Real.rpow_le_rpow_iff (norm_nonneg x) htarget_pos.le hp₀).1 ?_
      linarith
    exact ⟨x, hx_eq, by dsimp [target] at hx_le; linarith⟩

/-- **Surjectivity of `lp.quotientMapCLM` (`1 ≤ p ≤ ∞`).**
For any closed submodules `D i ≤ E i` and any `1 ≤ p ≤ ∞`, the coordinatewise quotient operator
`quotientMapCLM p D` is surjective without countability or completeness hypotheses. -/
theorem surjective_quotientMapCLM : Function.Surjective (quotientMapCLM p D) := fun y ↦
  let ⟨x, hx, _⟩ := exists_quotientMapCLM_eq_and_norm_lt p D y one_pos
  ⟨x, hx⟩

/-- **Exact fiber-norm infimum for `lp.quotientMapCLM` (`1 ≤ p ≤ ∞`).**
For every `y : lp (fun i ↦ E i ⧸ D i) p`, the infimum of `‖x‖` over the fiber
`quotientMapCLM p D ⁻¹' {y}` equals `‖y‖`. -/
theorem sInf_norm_preimage_quotientMapCLM (y : lp (fun i ↦ E i ⧸ D i) p) :
    sInf (norm '' (quotientMapCLM p D ⁻¹' {y})) = ‖y‖ := by
  obtain ⟨x₀, hx₀⟩ := surjective_quotientMapCLM p D y
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨‖x₀‖, x₀, hx₀, rfl⟩ ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
    exact hx ▸ norm_quotientMapCLM_apply_le p D x
  · intro r hr
    obtain ⟨x, hx, hlt⟩ := exists_quotientMapCLM_eq_and_norm_lt p D y (sub_pos.2 hr)
    exact ⟨‖x‖, ⟨x, hx, rfl⟩, by linarith⟩

/-- Indexed fiber-norm infimum `⨅ x : {x // quotientMapCLM p D x = y}, ‖x.val‖ = ‖y‖` (`1 ≤ p ≤ ∞`).
-/
theorem ciInf_norm_subtype_quotientMapCLM (y : lp (fun i ↦ E i ⧸ D i) p) :
    (⨅ x : {x : lp E p // quotientMapCLM p D x = y}, ‖x.val‖) = ‖y‖ := by
  have himg : (norm '' (quotientMapCLM p D ⁻¹' {y})) =
      Set.range (fun x : {x : lp E p // quotientMapCLM p D x = y} ↦ ‖x.val‖) := by
    ext r
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range,
      Subtype.exists]
    tauto
  rw [iInf, ← himg, sInf_norm_preimage_quotientMapCLM]

/-- **Exact `p`-th power fiber-norm infimum for `lp.quotientMapCLM` (`1 ≤ p < ∞`).**
For `p ≠ ∞` and `y : lp (fun i ↦ E i ⧸ D i) p`, the infimum of `‖x‖ ^ p.toReal` over the fiber
`quotientMapCLM p D ⁻¹' {y}` equals `‖y‖ ^ p.toReal`. -/
theorem sInf_norm_rpow_preimage_quotientMapCLM (hp : p ≠ ∞)
    (y : lp (fun i ↦ E i ⧸ D i) p) :
    sInf ((fun x : lp E p ↦ ‖x‖ ^ p.toReal) '' (quotientMapCLM p D ⁻¹' {y})) =
      ‖y‖ ^ p.toReal := by
  have hp₀ : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  obtain ⟨x₀, hx₀⟩ := surjective_quotientMapCLM p D y
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨‖x₀‖ ^ p.toReal, x₀, hx₀, rfl⟩ ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
    rw [← hx]
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_quotientMapCLM_apply_le p D x) hp₀.le
  · intro r hr
    let δ : ℝ := (r - ‖y‖ ^ p.toReal) / 2
    have hδ : 0 < δ := half_pos (sub_pos.2 hr)
    obtain ⟨x, hx, hle⟩ := exists_quotientMapCLM_eq_and_norm_rpow_le p D hp y hδ
    exact ⟨‖x‖ ^ p.toReal, ⟨x, hx, rfl⟩, by dsimp [δ] at hle; linarith⟩

/-- Indexed `p`-th power fiber-norm infimum for `lp.quotientMapCLM` (`1 ≤ p < ∞`). -/
theorem ciInf_norm_rpow_subtype_quotientMapCLM (hp : p ≠ ∞)
    (y : lp (fun i ↦ E i ⧸ D i) p) :
    (⨅ x : {x : lp E p // quotientMapCLM p D x = y}, ‖x.val‖ ^ p.toReal) = ‖y‖ ^ p.toReal := by
  have himg : ((fun x : lp E p ↦ ‖x‖ ^ p.toReal) '' (quotientMapCLM p D ⁻¹' {y})) =
      Set.range (fun x : {x : lp E p // quotientMapCLM p D x = y} ↦ ‖x.val‖ ^ p.toReal) := by
    ext r
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range,
      Subtype.exists]
    tauto
  rw [iInf, ← himg, sInf_norm_rpow_preimage_quotientMapCLM p D hp]

/-- **Quotient linear isometric equivalence on `lp E p` (`1 ≤ p ≤ ∞`).**
The coordinatewise quotient projection `lp.quotientMapCLM p D` descends to a linear isometric
isomorphism `(lp E p) ⧸ (quotientMapCLM p D).ker ≃ₗᵢ[𝕜] lp (fun i ↦ E i ⧸ D i) p`. -/
def quotientLinearIsometryEquiv :
    (lp E p ⧸ (quotientMapCLM p D).ker) ≃ₗᵢ[𝕜] lp (fun i ↦ E i ⧸ D i) p :=
  have : IsClosed (((quotientMapCLM p D).ker : Submodule 𝕜 (lp E p)) : Set (lp E p)) :=
    (quotientMapCLM p D).isClosed_ker
  { (quotientMapCLM p D).toLinearMap.quotKerEquivOfSurjective (surjective_quotientMapCLM p D) with
    norm_map' := by
      rintro ⟨x₀⟩
      change ‖quotientMapCLM p D x₀‖ =
        ‖(Submodule.Quotient.mk x₀ : lp E p ⧸ (quotientMapCLM p D).ker)‖
      set y := quotientMapCLM p D x₀
      set q : lp E p ⧸ (quotientMapCLM p D).ker := Submodule.Quotient.mk x₀
      refine le_antisymm ?_ ?_
      · refine QuotientAddGroup.le_norm_iff.2 fun z hz ↦ ?_
        have hzy : quotientMapCLM p D z = y := by
          have hsub : z - x₀ ∈ (quotientMapCLM p D).ker :=
            (Submodule.Quotient.eq _).1 hz
          rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero] at hsub
          exact hsub
        exact hzy ▸ norm_quotientMapCLM_apply_le p D z
      · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        obtain ⟨x, hx_eq, hx_lt⟩ := exists_quotientMapCLM_eq_and_norm_lt p D y hε
        have hmk : (Submodule.Quotient.mk x : lp E p ⧸ (quotientMapCLM p D).ker) = q := by
          refine (Submodule.Quotient.eq _).2 ?_
          rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hx_eq, sub_self]
        calc ‖q‖ = ‖(Submodule.Quotient.mk x : lp E p ⧸ (quotientMapCLM p D).ker)‖ := by
              rw [hmk]
          _ ≤ ‖x‖ := Submodule.Quotient.norm_mk_le _ x
          _ < ‖y‖ + ε := hx_lt }

/-- `lp.quotientLinearIsometryEquiv` evaluates on a coset `Submodule.Quotient.mk x` as
`lp.quotientMapCLM p D x`. -/
@[simp, grind =]
theorem quotientLinearIsometryEquiv_mk (x : lp E p) :
    quotientLinearIsometryEquiv p D (Submodule.Quotient.mk x) = quotientMapCLM p D x := by
  rfl

end QuotientAPI

end QuotientMapCLM

/-! ### Section 5: Euclidean Block Examples and Sharpness of `q ≠ ∞` -/

section ExamplesAndSharpness

/-- **Self-duality of the `ℓ^2`-direct sum of unbounded Euclidean blocks.**
Combining Riesz self-duality on each block `EuclideanSpace ℝ (Fin (n + 1))` via
`lp.congrLinearIsometryEquiv` with `lp.dualSpaceEquiv` at `p = 2, q = 2` yields a concrete linear
isometric isomorphism on an infinite-dimensional non-constant family. -/
def euclideanBlocksDualEquivTwo :
    lp (fun n : ℕ ↦ EuclideanSpace ℝ (Fin (n + 1))) 2 ≃ₗᵢ[ℝ]
      StrongDual ℝ (lp (fun n : ℕ ↦ EuclideanSpace ℝ (Fin (n + 1))) 2) :=
  (congrLinearIsometryEquiv ℝ 2
      (fun n : ℕ ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1))))).trans
    (dualSpaceEquiv ℝ (fun n : ℕ ↦ EuclideanSpace ℝ (Fin (n + 1))) 2 2 ENNReal.ofNat_ne_top)

/-- **`ℓ^1`–`ℓ^∞` duality of unbounded Euclidean blocks.**
Combining Riesz self-duality on each block `EuclideanSpace ℝ (Fin (n + 1))` via
`lp.congrLinearIsometryEquiv` with `lp.dualSpaceEquiv` at `p = ∞, q = 1` identifies the `ℓ^∞`
direct sum isometrically with the strong dual of the `ℓ^1` direct sum. -/
def euclideanBlocksDualEquivOne :
    lp (fun n : ℕ ↦ EuclideanSpace ℝ (Fin (n + 1))) ∞ ≃ₗᵢ[ℝ]
      StrongDual ℝ (lp (fun n : ℕ ↦ EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  (congrLinearIsometryEquiv ℝ ∞
      (fun n : ℕ ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1))))).trans
    (dualSpaceEquiv ℝ (fun n : ℕ ↦ EuclideanSpace ℝ (Fin (n + 1))) ∞ 1 ENNReal.one_ne_top)

/-- Explicit inner-product action of `lp.euclideanBlocksDualEquivTwo` on a block coordinate vector.
-/
theorem euclideanBlocksDualEquivTwo_apply_single
    (g : lp (fun n : ℕ ↦ EuclideanSpace ℝ (Fin (n + 1))) 2)
    (n : ℕ) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    euclideanBlocksDualEquivTwo g (lp.single 2 n v) = inner ℝ (g n) v := by
  rw [euclideanBlocksDualEquivTwo, LinearIsometryEquiv.trans_apply, dualSpaceEquiv_apply_single,
    congrLinearIsometryEquiv_apply]
  exact InnerProductSpace.toDual_apply_apply

/-- **Hahn–Banach coordinate-vanishing functional on `ℓ^∞(ι, 𝕜)` for infinite `ι`.**
Over `𝕜 ∈ {ℝ, ℂ}`, for any infinite index type `ι`, there exists a norm-one continuous linear
functional `Λ : StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) ∞)` satisfying `Λ 1 = 1` and vanishing on every
coordinate vector `lp.single ∞ i z`. -/
theorem exists_strongDual_lp_infty_vanish_single {𝕜 ι : Type*} [RCLike 𝕜] [Infinite ι]
    [DecidableEq ι] :
    ∃ Λ : StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) ∞),
      ‖Λ‖ = 1 ∧ Λ 1 = 1 ∧ ∀ (i : ι) (z : 𝕜), Λ (lp.single ∞ i z) = 0 := by
  let S : Submodule 𝕜 (lp (fun _ : ι ↦ 𝕜) ∞) :=
    { carrier := {y | Set.Finite {i : ι | y i ≠ 0}}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ (ha.union hb).subset fun j hj ↦ by
        by_contra hnot
        have hnot' : a j = 0 ∧ b j = 0 := by
          simpa [Set.mem_union, not_or] using hnot
        exact hj (by simp [hnot'.1, hnot'.2])
      smul_mem' := fun c {a} ha ↦ ha.subset fun j hj ha0 ↦ hj (by simp [ha0]) }
  let u : lp (fun _ : ι ↦ 𝕜) ∞ := 1
  have hdist : Metric.infDist u (S : Set (lp (fun _ : ι ↦ 𝕜) ∞)) = 1 := by
    refine le_antisymm ?_ ?_
    · calc Metric.infDist u (S : Set (lp (fun _ : ι ↦ 𝕜) ∞))
          ≤ dist u 0 := Metric.infDist_le_dist_of_mem S.zero_mem
        _ = ‖u‖ := dist_zero_right u
        _ = 1 := norm_one
    · refine (Metric.le_infDist ⟨0, S.zero_mem⟩).2 fun y hy ↦ ?_
      have hy_fin : Set.Finite {i : ι | y i ≠ 0} := hy
      obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset hy_fin.toFinset
      have hyi : y i = 0 := by
        by_contra hne
        exact hi (hy_fin.mem_toFinset.2 hne)
      have huyi : (u - y) i = 1 := by
        change u i - y i = 1
        have hu1 : u i = 1 := rfl
        rw [hu1, hyi, sub_zero]
      calc (1 : ℝ) = ‖(u - y) i‖ := by rw [huyi, norm_one]
        _ ≤ ‖u - y‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero (u - y) i
        _ = dist u y := (dist_eq_norm u y).symm
  obtain ⟨Λ, hΛ_vanish, hΛ_le, hΛ_one⟩ := Submodule.exists_dual_eq_infDist S u
  rw [hdist, RCLike.ofReal_one] at hΛ_one
  have hΛ_ge : 1 ≤ ‖Λ‖ := by
    have h := Λ.le_opNorm u
    rwa [hΛ_one, norm_one, norm_one, mul_one] at h
  refine ⟨Λ, le_antisymm hΛ_le hΛ_ge, hΛ_one, fun i z ↦ hΛ_vanish _ ?_⟩
  change Set.Finite {j : ι | (lp.single (E := fun _ : ι ↦ 𝕜) ∞ i z : ι → 𝕜) j ≠ 0}
  refine (Set.finite_singleton i).subset fun j hj ↦ ?_
  by_contra hji
  exact hj (lp.single_apply_ne (E := fun _ : ι ↦ 𝕜) ∞ i z hji)

/-- **Sharpness of `q ≠ ∞` in `lp.dualSpaceEquiv`.**
Over `𝕜 ∈ {ℝ, ℂ}` and any infinite index type `ι`, the canonical `ℓ^1`–`ℓ^∞` series pairing
`lp.dualPairing 1 ∞ (fun _ ↦ ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 𝕜)) ...` is not surjective onto
`StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) ∞)`. -/
theorem not_surjective_dualPairing_one_top (𝕜 ι : Type*) [RCLike 𝕜] [Infinite ι] :
    ¬ Function.Surjective
      (lp.dualPairing 1 ∞ (K := 1) (fun _ : ι ↦ ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 𝕜))
        (fun _ ↦ by simpa only [NNReal.coe_one] using ContinuousLinearMap.norm_id_le)) := by
  classical
  obtain ⟨Λ, _, hΛ_one, hΛ_single⟩ := exists_strongDual_lp_infty_vanish_single (𝕜 := 𝕜) (ι := ι)
  intro hsurj
  obtain ⟨g, hg⟩ := hsurj Λ
  have hg_zero : g = 0 := by
    refine lp.ext (funext fun i ↦ ContinuousLinearMap.ext fun z ↦ ?_)
    let e_iz : lp (fun _ : ι ↦ 𝕜) ∞ := lp.single ∞ i z
    have hval := congrArg (fun φ : StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) ∞) ↦ φ e_iz) hg
    rw [hΛ_single i z] at hval
    rw [lp.dualPairing_apply] at hval
    have hterm : (fun j ↦ (ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 𝕜)) (g j) (e_iz j)) =
        fun j ↦ if j = i then g i z else 0 := by
      funext j
      rcases eq_or_ne j i with rfl | hji
      · simp [e_iz]
      · simp [e_iz, hji]
    rw [hterm, tsum_ite_eq] at hval
    simpa using hval
  rw [hg_zero, map_zero] at hg
  simp [← hg] at hΛ_one

/-- Concrete endpoint sharpness on `ι = ℕ` and `𝕜 = ℝ`: the canonical `ℓ^1(ℕ, ℝ*) → (ℓ^∞(ℕ, ℝ))*`
series pairing is not surjective. -/
theorem not_surjective_dualPairing_one_top_nat_real :
    ¬ Function.Surjective
      (lp.dualPairing 1 ∞ (K := 1) (fun _ : ℕ ↦ ContinuousLinearMap.id ℝ (StrongDual ℝ ℝ))
        (fun _ ↦ by simpa only [NNReal.coe_one] using ContinuousLinearMap.norm_id_le)) :=
  not_surjective_dualPairing_one_top ℝ ℕ

end ExamplesAndSharpness

end lp

end
