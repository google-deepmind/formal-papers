module

public import PaperLib.Dynamics.ToralMixing.AnalyticSpace
public import PaperLib.Dynamics.Torus.Automorphism

import PaperLib.NumberTheory.Transcendental.MahlerMeasure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Spectral Splitting, Unstable Jordan Bounds, and Katznelson's Diophantine Estimate

Algebraic and spectral infrastructure for ergodic nonsingular integer toral endomorphisms
$T \in \mathrm{M}(d, \mathbb{Z})$ with $\det T \ne 0$:
1. **Ergodicity characterization** (`UnitAddTorus.ergodic_matrixEndomorphism_tfae`): six-way
   equivalence between ergodicity, weak/strong mixing, no periodic nonzero dual vectors under `Tᵀ`,
   `det (1 - T ^ m) ≠ 0` (`m > 0`), and no root-of-unity eigenvalues of `Tᵀ`.
2. **Center-stable / unstable spectral splitting**: `minpoly ℂ (toComplexMatrix B) = csMinpoly B *
   uMinpoly B`, invariant direct sum `ℂ^d = csSubspace B ⊕ uSubspace B`, projections `csProj B` /
   `uProj B`, and invariants `csDegree B`, `minUnstableModulus B`, `unstableJordanSlack B`.
3. **Structural lemma** (`UnitAddTorus.exists_unstable_pow_mulVec_lower_bound`):
   `‖Bℂ^n v‖ ≥ C_u * n^(-q) * Λ^n * ‖v‖` for `v ∈ uSubspace B` and `n ≥ 1`.
4. **Katznelson's Diophantine estimate** (`UnitAddTorus.exists_katznelson_lower_bound`):
   `‖uProj B k‖ ≥ c_K * ‖k‖^(-r)` for all nonzero `k : d → ℤ`.

## References

* Bastien Dubail, Laurent Massoulié, *Accelerating Abelian Random Walks with Hyperbolic
  Dynamics*, arXiv:2106.10079 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function Matrix MeasureTheory Polynomial Set
open scoped ComplexConjugate ENNReal InnerProductSpace Real Topology

namespace UnitAddTorus

/-! ### 1. Ergodicity Characterization for Nonsingular Integer Toral Endomorphisms -/

section ErgodicEndomorphismTFAE

private lemma span_toLp_mFourier_closure_eq_top_vol {d : Type*} [Fintype d] :
    (Submodule.span ℂ
      (Set.range (fun k : d → ℤ ↦
        have : IsProbabilityMeasure (volume : Measure (UnitAddTorus d)) :=
          isProbabilityMeasure_volume
        ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus d)) ℂ
          (mFourier k)))).topologicalClosure = ⊤ := by
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus d)) := isProbabilityMeasure_volume
  simpa only [Submodule.map_span, ContinuousLinearMap.coe_coe, ← Set.range_comp,
    Function.comp_def] using
    (ContinuousMap.toLp_denseRange (p := (2 : ℝ≥0∞)) ℂ (volume : Measure (UnitAddTorus d)) ℂ
      ENNReal.ofNat_ne_top).topologicalClosure_map_submodule
      (span_mFourier_closure_eq_top (d := d))

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma mulVec_injective_of_det_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {M : Matrix d d R} (hM : M.det ≠ 0) : Function.Injective M.mulVec := fun v w hvw ↦ by
  by_contra hne
  exact hM (Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨v - w, sub_ne_zero.mpr hne, by rw [Matrix.mulVec_sub, hvw, sub_self]⟩)

private lemma transpose_pow_det_ne_zero {T : Matrix d d ℤ} (hT : T.det ≠ 0) (r : ℕ) :
    (Tᵀ ^ r).det ≠ 0 := by
  rw [Matrix.det_pow, Matrix.det_transpose]; exact pow_ne_zero r hT

private lemma compMeasurePreserving_iterate_toLp_mFourier_endo {T : Matrix d d ℤ} (hT : T.det ≠ 0)
    (k : d → ℤ) (m : ℕ) :
    have : IsProbabilityMeasure (volume : Measure (UnitAddTorus d)) := isProbabilityMeasure_volume
    (Lp.compMeasurePreserving (matrixEndomorphism T) (measurePreserving_matrixEndomorphism hT))^[m]
      (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus d)) ℂ (mFourier k)) =
      ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus d)) ℂ
        (mFourier ((Tᵀ ^ m) *ᵥ k)) := by
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus d)) := isProbabilityMeasure_volume
  let hmp := measurePreserving_matrixEndomorphism hT
  let φ : C(UnitAddTorus d, UnitAddTorus d) :=
    ⟨matrixEndomorphism T, continuous_matrixEndomorphism T⟩
  have hstep (l : d → ℤ) :
      Lp.compMeasurePreserving (matrixEndomorphism T) hmp
        (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus d)) ℂ (mFourier l)) =
        ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus d)) ℂ
          (mFourier (Tᵀ *ᵥ l)) := by
    have hcomp : (mFourier l).comp φ = mFourier (Tᵀ *ᵥ l) :=
      ContinuousMap.ext fun x ↦ mFourier_matrixEndomorphism T l x
    exact (Lp.compMeasurePreserving_toLp ℂ (mFourier l) φ hmp).trans (hcomp ▸ rfl)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih, hstep, Matrix.mulVec_mulVec, ← pow_succ']

private lemma no_periodic_dual_of_ergodic_endo {T : Matrix d d ℤ} (hT : T.det ≠ 0)
    (herg : Ergodic (matrixEndomorphism T) (volume : Measure (UnitAddTorus d))) :
    ∀ k : d → ℤ, k ≠ 0 → ∀ m : ℕ, 0 < m → (Tᵀ ^ m) *ᵥ k ≠ k := by
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus d)) := isProbabilityMeasure_volume
  intro k hk m hm hper
  let g : ℕ → C(UnitAddTorus d, ℂ) := fun r ↦ mFourier ((Tᵀ ^ r) *ᵥ k)
  let f : C(UnitAddTorus d, ℂ) := ∑ r ∈ Finset.range m, g r
  have hinv : (f : UnitAddTorus d → ℂ) ∘ matrixEndomorphism T = (f : UnitAddTorus d → ℂ) := by
    ext x; simp only [Function.comp_apply, f, FunLike.coe_sum, Finset.sum_apply, g]
    have hshift (r : ℕ) : mFourier ((Tᵀ ^ r) *ᵥ k) (matrixEndomorphism T x) =
        mFourier ((Tᵀ ^ (r + 1)) *ᵥ k) x := by
      rw [mFourier_matrixEndomorphism, Matrix.mulVec_mulVec, ← pow_succ']
    simp_rw [hshift]
    have h1 := Finset.sum_range_succ (fun r ↦ mFourier ((Tᵀ ^ r) *ᵥ k) x) m
    have h2 := Finset.sum_range_succ' (fun r ↦ mFourier ((Tᵀ ^ r) *ᵥ k) x) m
    have hm0 : mFourier ((Tᵀ ^ m) *ᵥ k) x = mFourier ((Tᵀ ^ 0) *ᵥ k) x := by simp [hper]
    linear_combination h1 - h2 + hm0
  obtain ⟨c, hc⟩ :=
    herg.ae_eq_const_of_ae_eq_comp_ae f.continuous.aestronglyMeasurable (EventuallyEq.of_eq hinv)
  have hint_f : ∫ x, f x = 0 := by
    rw [show ∫ x, f x = ∑ r ∈ Finset.range m, ∫ x, g r x by
      simpa only [f, FunLike.coe_sum, Finset.sum_apply] using
        integral_finsetSum (Finset.range m) fun r _ ↦
          (g r).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hne : (Tᵀ ^ r) *ᵥ k ≠ 0 := fun h0 ↦ hk (mulVec_injective_of_det_ne_zero
      (transpose_pow_det_ne_zero hT r) (h0.trans (Matrix.mulVec_zero _).symm))
    simp [g, hne]
  have hf0 : (f : UnitAddTorus d → ℂ) =ᵐ[volume] 0 := by
    have hc0 : c = 0 := ((integral_congr_ae hc).trans (by simp [Function.const])).symm.trans hint_f
    exact hc.trans (Eventually.of_forall fun _ ↦ hc0)
  have hprod_zero : ∫ x, mFourier (-k) x * f x = 0 := by
    have hae : (fun x ↦ mFourier (-k) x * f x) =ᵐ[volume] fun _ ↦ (0 : ℂ) :=
      hf0.mono fun x hx ↦ by rw [Pi.zero_apply] at hx; simp [hx]
    rw [integral_congr_ae hae, integral_zero]
  have hprod_sum : ∫ x, mFourier (-k) x * f x =
      ∑ r ∈ Finset.range m, if -k + (Tᵀ ^ r) *ᵥ k = 0 then (1 : ℂ) else 0 := by
    simp_rw [show ∀ x, mFourier (-k) x * f x =
        ∑ r ∈ Finset.range m, mFourier (-k + (Tᵀ ^ r) *ᵥ k) x from fun x ↦ by
      simp only [f, FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum, g, mFourier_add]]
    rw [integral_finsetSum (Finset.range m) fun r _ ↦
      (mFourier _).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)]
    exact Finset.sum_congr rfl fun r _ ↦ TauCeti.UnitAddTorus.integral_mFourier _
  have hre_ge : (1 : ℝ) ≤ (∫ x, mFourier (-k) x * f x).re := by
    rw [hprod_sum, Complex.re_sum]
    have hle := Finset.single_le_sum
      (f := fun r ↦ (if -k + (Tᵀ ^ r) *ᵥ k = 0 then (1 : ℂ) else 0).re)
      (fun r _ ↦ by split_ifs <;> norm_num) (Finset.mem_range.mpr hm)
    have h0_eq : (if -k + (Tᵀ ^ 0) *ᵥ k = 0 then (1 : ℂ) else 0).re = 1 := by simp
    linarith
  rw [hprod_zero, Complex.zero_re] at hre_ge; linarith

private lemma isStronglyMixing_of_no_periodic_dual_endo {T : Matrix d d ℤ} (hT : T.det ≠ 0)
    (hno : ∀ k : d → ℤ, k ≠ 0 → ∀ m : ℕ, 0 < m → (Tᵀ ^ m) *ᵥ k ≠ k) :
    IsStronglyMixing (matrixEndomorphism T) (volume : Measure (UnitAddTorus d)) := by
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus d)) := isProbabilityMeasure_volume
  let hmp := measurePreserving_matrixEndomorphism hT
  rw [hmp.isStronglyMixing_prob_iff_span_tendsto_inner (𝕜 := ℂ)
    span_toLp_mFourier_closure_eq_top_vol]
  rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩
  have hinner (m : ℕ) :
      ⟪(Lp.compMeasurePreserving (matrixEndomorphism T) hmp)^[m]
          (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus d)) ℂ (mFourier k)),
        ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus d)) ℂ (mFourier l)⟫_ℂ =
        if (Tᵀ ^ m) *ᵥ k = l then (1 : ℂ) else 0 := by
    rw [compMeasurePreserving_iterate_toLp_mFourier_endo hT k m, ContinuousMap.inner_toLp,
      show (fun x : UnitAddTorus d ↦ mFourier l x * starRingEnd ℂ (mFourier ((Tᵀ ^ m) *ᵥ k) x)) =
          fun x ↦ mFourier (l - (Tᵀ ^ m) *ᵥ k) x from
        funext fun x ↦ by rw [sub_eq_add_neg, mFourier_add, mFourier_neg],
      TauCeti.UnitAddTorus.integral_mFourier]
    by_cases heq : (Tᵀ ^ m) *ᵥ k = l
    · rw [heq, sub_self]; simp
    · rw [ite_eq_right (fun h ↦ absurd h (sub_ne_zero.mpr (Ne.symm heq))),
        ite_eq_right (fun h ↦ absurd h heq)]
  have hint (v : d → ℤ) :
      ∫ x, (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus d)) ℂ (mFourier v)) x =
        if v = 0 then (1 : ℂ) else 0 := by
    rw [integral_congr_ae (ContinuousMap.coeFn_toLp volume (mFourier v)),
      TauCeti.UnitAddTorus.integral_mFourier]
  simp_rw [hinner, hint]
  by_cases hk : k = 0
  · subst hk; simp only [Matrix.mulVec_zero, ite_true, map_one, one_mul]
    by_cases hl : l = 0
    · subst hl; simp
    · simp [hl, Ne.symm hl]
  · simp only [hk, ite_false, map_zero, zero_mul]
    have hev : ∀ᶠ m : ℕ in atTop, (if (Tᵀ ^ m) *ᵥ k = l then (1 : ℂ) else 0) = 0 := by
      by_cases hex : ∃ m₀ : ℕ, (Tᵀ ^ m₀) *ᵥ k = l
      · rcases hex with ⟨m₀, hm₀⟩
        refine eventually_atTop.mpr ⟨m₀ + 1, fun m hm ↦ ite_eq_right fun hml ↦ ?_⟩
        have hmul : (Tᵀ ^ m₀) *ᵥ ((Tᵀ ^ (m - m₀)) *ᵥ k) = (Tᵀ ^ m₀) *ᵥ k := by
          rw [Matrix.mulVec_mulVec, ← pow_add, show m₀ + (m - m₀) = m by omega, hml, hm₀]
        exact hno k hk (m - m₀) (by omega)
          (mulVec_injective_of_det_ne_zero (transpose_pow_det_ne_zero hT m₀) hmul)
      · exact Eventually.of_forall fun m ↦ ite_eq_right fun hml ↦ hex ⟨m, hml⟩
    exact tendsto_const_nhds.congr' (hev.mono fun _ hm ↦ hm.symm)

private lemma no_periodic_dual_iff_det_one_sub_pow (T : Matrix d d ℤ) :
    (∀ k : d → ℤ, k ≠ 0 → ∀ m : ℕ, 0 < m → (Tᵀ ^ m) *ᵥ k ≠ k) ↔
      ∀ m : ℕ, 0 < m → (1 - T ^ m).det ≠ 0 := by
  have hstep (m : ℕ) : (∃ k : d → ℤ, k ≠ 0 ∧ (Tᵀ ^ m) *ᵥ k = k) ↔ (1 - T ^ m).det = 0 := by
    have hdet : (1 - Tᵀ ^ m).det = (1 - T ^ m).det := by
      rw [← Matrix.det_transpose (1 - T ^ m), Matrix.transpose_sub, Matrix.transpose_one,
        Matrix.transpose_pow]
    rw [← hdet, ← Matrix.exists_mulVec_eq_zero_iff]
    exact exists_congr fun k ↦ and_congr_right fun _ ↦ by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]
  exact ⟨fun hno m hm hdet ↦ by rcases (hstep m).mpr hdet with ⟨k, hk, hf⟩; exact hno k hk m hm hf,
    fun hdet k hk m hm hf ↦ hdet m hm ((hstep m).mp ⟨k, hk, hf⟩)⟩

private lemma isRoot_charpoly_iff_exists_eigenvector (M : Matrix d d ℂ) (μ : ℂ) :
    Polynomial.IsRoot M.charpoly μ ↔ ∃ v : d → ℂ, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  have hsc : (Matrix.scalar d μ) *ᵥ v = μ • v := by
    ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  rw [Matrix.sub_mulVec, hsc, sub_eq_zero, eq_comm]

private lemma exists_eigenvector_of_multiset_prod_mulVec_eq_zero (M : Matrix d d ℂ)
    (s : Multiset ℂ) {v : d → ℂ} (hv : v ≠ 0)
    (h0 : (aeval M (s.map fun a ↦ X - C a).prod) *ᵥ v = 0) :
    ∃ a ∈ s, ∃ w : d → ℂ, w ≠ 0 ∧ M *ᵥ w = a • w := by
  induction s using Multiset.induction_on generalizing v with
  | empty => simp only [Multiset.map_zero, Multiset.prod_zero, map_one, Matrix.one_mulVec] at h0
             exact absurd h0 hv
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, ← Matrix.mulVec_mulVec] at h0
    set w := (aeval M (s.map fun b ↦ X - C b).prod) *ᵥ v
    by_cases hw : w = 0
    · obtain ⟨b, hb, u, hu, hbu⟩ := ih hv hw; exact ⟨b, Multiset.mem_cons_of_mem hb, u, hu, hbu⟩
    · refine ⟨a, Multiset.mem_cons_self a s, w, hw, ?_⟩
      simpa [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
        sub_eq_zero] using h0

private lemma aeval_mulVec_of_eigenvector (M : Matrix d d ℂ) {μ : ℂ} {v : d → ℂ}
    (hv : M *ᵥ v = μ • v) (p : ℂ[X]) : (aeval M p) *ᵥ v = (p.eval μ) • v := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => rw [map_add, Matrix.add_mulVec, ihp, ihq, Polynomial.eval_add, add_smul]
  | monomial n a =>
    have hpow : ∀ k : ℕ, (M ^ k) *ᵥ v = (μ ^ k) • v := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ihk, Matrix.mulVec_smul, hv, smul_smul,
          mul_comm, pow_succ']
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mulVec, hpow n, smul_smul, Polynomial.eval_monomial]

private lemma det_one_sub_pow_iff_no_rootOfUnity (T : Matrix d d ℤ) :
    (∀ m : ℕ, 0 < m → (1 - T ^ m).det ≠ 0) ↔
      ∀ μ : ℂ, Polynomial.IsRoot (Tᵀ.map (Int.castRingHom ℂ)).charpoly μ →
        ∀ m : ℕ, 0 < m → μ ^ m ≠ 1 := by
  set f := (Int.castRingHom ℂ).mapMatrix (m := d)
  set Bℂ : Matrix d d ℂ := Tᵀ.map (Int.castRingHom ℂ)
  have hdet_eq (m : ℕ) : (1 - Bℂ ^ m).det = ((1 - T ^ m).det : ℂ) := by
    have h1 : 1 - Bℂ ^ m = f (1 - Tᵀ ^ m) := by
      change 1 - (f Tᵀ) ^ m = f (1 - Tᵀ ^ m); rw [map_sub, map_one, map_pow]
    rw [h1, ← (Int.castRingHom ℂ).map_det (1 - Tᵀ ^ m), ← Matrix.det_transpose (1 - T ^ m),
      Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_pow]; rfl
  constructor
  · intro hdet μ hμ m hm hμm
    obtain ⟨v, hv, hMv⟩ := (isRoot_charpoly_iff_exists_eigenvector Bℂ μ).mp hμ
    have hpow : (Bℂ ^ m) *ᵥ v = v := by simpa [hμm] using aeval_mulVec_of_eigenvector Bℂ hMv (X ^ m)
    have h0 : (1 - Bℂ ^ m).det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp
      ⟨v, hv, by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hpow, sub_self]⟩
    rw [hdet_eq m, Int.cast_eq_zero] at h0; exact hdet m hm h0
  · intro hno m hm h0
    obtain ⟨v, hv, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
      (show (1 - Bℂ ^ m).det = 0 by rw [hdet_eq m, h0, Int.cast_zero])
    have hfix : (Bℂ ^ m) *ᵥ v = v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hker; exact hker.symm
    let p : ℂ[X] := X ^ m - 1
    have hp_mon : p.Monic := Polynomial.monic_X_pow_sub_C 1 hm.ne'
    have hsplit : p = (p.roots.map fun a ↦ X - C a).prod := by
      simpa [hp_mon.leadingCoeff] using (IsAlgClosed.splits p).eq_prod_roots
    have hp_ann : (aeval Bℂ (p.roots.map fun a ↦ X - C a).prod) *ᵥ v = 0 := by
      rw [← hsplit]; simp [p, Matrix.sub_mulVec, Matrix.one_mulVec, hfix]
    obtain ⟨μ, hμ_mem, w, hw, hBw⟩ :=
      exists_eigenvector_of_multiset_prod_mulVec_eq_zero Bℂ p.roots hv hp_ann
    have hμ_pow : μ ^ m = 1 := by
      simpa [p, Polynomial.IsRoot.def, sub_eq_zero] using
        (Polynomial.mem_roots hp_mon.ne_zero).mp hμ_mem
    exact hno μ ((isRoot_charpoly_iff_exists_eigenvector Bℂ μ).mpr ⟨w, hw, hBw⟩) m hm hμ_pow

/-- **Halmos's ergodicity theorem for nonsingular integer toral endomorphisms.**
For every integer matrix `T : Matrix d d ℤ` with `T.det ≠ 0`, ergodicity, weak mixing, strong
mixing, absence of periodic nonzero dual vectors under `Tᵀ`, non-vanishing of `det (1 - T ^ m)`
for all `m > 0`, and absence of root-of-unity eigenvalues of `Tᵀ` are equivalent on
`(UnitAddTorus d, volume)`. -/
theorem ergodic_matrixEndomorphism_tfae {T : Matrix d d ℤ} (hT : T.det ≠ 0) :
    List.TFAE
      [ Ergodic (matrixEndomorphism T) (volume : Measure (UnitAddTorus d)),
        IsWeaklyMixing (matrixEndomorphism T) (volume : Measure (UnitAddTorus d)),
        IsStronglyMixing (matrixEndomorphism T) (volume : Measure (UnitAddTorus d)),
        ∀ k : d → ℤ, k ≠ 0 → ∀ m : ℕ, 0 < m → (Tᵀ ^ m) *ᵥ k ≠ k,
        ∀ m : ℕ, 0 < m → (1 - T ^ m).det ≠ 0,
        ∀ μ : ℂ, Polynomial.IsRoot (Tᵀ.map (Int.castRingHom ℂ)).charpoly μ →
          ∀ m : ℕ, 0 < m → μ ^ m ≠ 1 ] := by
  tfae_have 3 → 2 := fun h ↦ h.isWeaklyMixing
  tfae_have 2 → 1 := fun h ↦ h.ergodic
  tfae_have 1 → 4 := no_periodic_dual_of_ergodic_endo hT
  tfae_have 4 → 3 := isStronglyMixing_of_no_periodic_dual_endo hT
  tfae_have 4 ↔ 5 := no_periodic_dual_iff_det_one_sub_pow T
  tfae_have 5 ↔ 6 := det_one_sub_pow_iff_no_rootOfUnity T
  tfae_finish

/-- Every ergodic nonsingular integer toral endomorphism is strongly mixing. -/
theorem isStronglyMixing_of_ergodic_matrixEndomorphism {T : Matrix d d ℤ} (hT : T.det ≠ 0)
    (herg : Ergodic (matrixEndomorphism T) (volume : Measure (UnitAddTorus d))) :
    IsStronglyMixing (matrixEndomorphism T) (volume : Measure (UnitAddTorus d)) :=
  ((ergodic_matrixEndomorphism_tfae hT).out 1 3).mp herg
/-- Dual-orbit characterization of ergodicity for nonsingular toral endomorphisms. -/
theorem ergodic_matrixEndomorphism_iff_no_periodic_dual {T : Matrix d d ℤ} (hT : T.det ≠ 0) :
    Ergodic (matrixEndomorphism T) (volume : Measure (UnitAddTorus d)) ↔
      ∀ k : d → ℤ, k ≠ 0 → ∀ m : ℕ, 0 < m → (Tᵀ ^ m) *ᵥ k ≠ k :=
  (ergodic_matrixEndomorphism_tfae hT).out 1 4
/-- Determinant characterization of ergodicity for nonsingular toral endomorphisms. -/
theorem ergodic_matrixEndomorphism_iff_det_one_sub_pow_ne_zero {T : Matrix d d ℤ}
    (hT : T.det ≠ 0) :
    Ergodic (matrixEndomorphism T) (volume : Measure (UnitAddTorus d)) ↔
      ∀ m : ℕ, 0 < m → (1 - T ^ m).det ≠ 0 :=
  (ergodic_matrixEndomorphism_tfae hT).out 1 5
/-- Spectral characterization of ergodicity for nonsingular toral endomorphisms. -/
theorem ergodic_matrixEndomorphism_iff_no_rootOfUnity_eigenvalue {T : Matrix d d ℤ}
    (hT : T.det ≠ 0) :
    Ergodic (matrixEndomorphism T) (volume : Measure (UnitAddTorus d)) ↔
      ∀ μ : ℂ, Polynomial.IsRoot (Tᵀ.map (Int.castRingHom ℂ)).charpoly μ →
        ∀ m : ℕ, 0 < m → μ ^ m ≠ 1 :=
  (ergodic_matrixEndomorphism_tfae hT).out 1 6

end ErgodicEndomorphismTFAE

/-! ### 2. Center-Stable / Unstable Polynomial Splitting and Spectral Invariants -/

section PolynomialFactors

/-- The center-stable factor of `p : ℂ[X]`: monic product over roots with modulus `≤ 1`. -/
def csFactor (p : ℂ[X]) : ℂ[X] := ((p.roots.filter fun z ↦ ‖z‖ ≤ 1).map fun a ↦ X - C a).prod
/-- Definitional formula for `UnitAddTorus.csFactor`. -/
lemma csFactor_def (p : ℂ[X]) :
    csFactor p = ((p.roots.filter fun z ↦ ‖z‖ ≤ 1).map fun a ↦ X - C a).prod := rfl
/-- The unstable factor of `p : ℂ[X]`: monic product over roots with modulus `> 1`. -/
def uFactor (p : ℂ[X]) : ℂ[X] := ((p.roots.filter fun z ↦ 1 < ‖z‖).map fun a ↦ X - C a).prod
/-- Definitional formula for `UnitAddTorus.uFactor`. -/
lemma uFactor_def (p : ℂ[X]) :
    uFactor p = ((p.roots.filter fun z ↦ 1 < ‖z‖).map fun a ↦ X - C a).prod := rfl

private lemma monic_prod_X_sub_C (s : Multiset ℂ) : (s.map fun a ↦ X - C a).prod.Monic :=
  Polynomial.monic_multiset_prod_of_monic s (fun a ↦ X - C a) fun a _ ↦ Polynomial.monic_X_sub_C a

private lemma roots_prod_X_sub_C (s : Multiset ℂ) : (s.map fun a ↦ X - C a).prod.roots = s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hne := mul_ne_zero (Polynomial.X_sub_C_ne_zero a) (monic_prod_X_sub_C s).ne_zero
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.roots_mul hne,
      Polynomial.roots_X_sub_C, ih, Multiset.singleton_add]

private lemma isCoprime_X_sub_C {a b : ℂ} (hab : a ≠ b) : IsCoprime (X - C a) (X - C b) :=
  ⟨C (b - a)⁻¹, -C (b - a)⁻¹, by
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    calc C (b - a)⁻¹ * (X - C a) + -C (b - a)⁻¹ * (X - C b) = C (b - a)⁻¹ * C (b - a) := by
          simp [map_sub]; ring
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hne, map_one]⟩

private lemma isCoprime_prod_X_sub_C {s t : Multiset ℂ}
    (hdisj : ∀ a ∈ s, ∀ b ∈ t, a ≠ b) :
    IsCoprime (s.map fun a ↦ X - C a).prod (t.map fun b ↦ X - C b).prod := by
  have hprod (a : ℂ) (t : Multiset ℂ) (ha : ∀ b ∈ t, a ≠ b) :
      IsCoprime (X - C a) (t.map fun b ↦ X - C b).prod := by
    induction t using Multiset.induction_on with
    | empty => simpa using isCoprime_one_right
    | cons b t iht =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact (isCoprime_X_sub_C (ha b (Multiset.mem_cons_self b t))).mul_right
        (iht fun c hc ↦ ha c (Multiset.mem_cons_of_mem hc))
  induction s using Multiset.induction_on with
  | empty => simpa using isCoprime_one_left
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact (hprod a t (hdisj a (Multiset.mem_cons_self a s))).mul_left
      (ih fun x hx b hb ↦ hdisj x (Multiset.mem_cons_of_mem hx) b hb)

/-- `csFactor p` is monic. -/
lemma monic_csFactor (p : ℂ[X]) : (csFactor p).Monic := monic_prod_X_sub_C _
/-- `uFactor p` is monic. -/
lemma monic_uFactor (p : ℂ[X]) : (uFactor p).Monic := monic_prod_X_sub_C _
/-- Roots of `csFactor p` are the roots of `p` with modulus `≤ 1`. -/
lemma roots_csFactor (p : ℂ[X]) : (csFactor p).roots = p.roots.filter fun z ↦ ‖z‖ ≤ 1 :=
  roots_prod_X_sub_C _
/-- Roots of `uFactor p` are the roots of `p` with modulus `> 1`. -/
lemma roots_uFactor (p : ℂ[X]) : (uFactor p).roots = p.roots.filter fun z ↦ 1 < ‖z‖ :=
  roots_prod_X_sub_C _
/-- Any monic complex polynomial factors as `csFactor p * uFactor p = p`. -/
theorem csFactor_mul_uFactor {p : ℂ[X]} (hp : p.Monic) : csFactor p * uFactor p = p := by
  classical
  have hpart : p.roots.filter (fun z ↦ ‖z‖ ≤ 1) + p.roots.filter (fun z ↦ 1 < ‖z‖) = p.roots := by
    ext z; rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter]
    by_cases h : ‖z‖ ≤ 1 <;> simp [h, not_lt.mpr, lt_of_not_ge]
  rw [csFactor_def, uFactor_def, ← Multiset.prod_add, ← Multiset.map_add, hpart]
  simpa [hp.leadingCoeff] using (IsAlgClosed.splits p).eq_prod_roots.symm
/-- `csFactor p` and `uFactor q` are coprime for any `p, q : ℂ[X]`. -/
theorem isCoprime_csFactor_uFactor (p q : ℂ[X]) : IsCoprime (csFactor p) (uFactor q) :=
  isCoprime_prod_X_sub_C fun a ha b hb hab ↦ by
    subst hab; linarith [(Multiset.mem_filter.mp ha).2, (Multiset.mem_filter.mp hb).2]
/-- Divisibility of polynomials preserves divisibility of their center-stable factors. -/
lemma csFactor_dvd_csFactor_of_dvd {p q : ℂ[X]} (hq : q ≠ 0) (hdvd : p ∣ q) :
    csFactor p ∣ csFactor q :=
  Multiset.prod_dvd_prod_of_le (Multiset.map_le_map
    (Multiset.filter_le_filter _ (Polynomial.roots.le_of_dvd hq hdvd)))

/-- The complexification `B.map (Int.castRingHom ℂ)` of an integer matrix `B`. -/
def toComplexMatrix {d : Type*} (B : Matrix d d ℤ) : Matrix d d ℂ := B.map (Int.castRingHom ℂ)
/-- Definitional formula for `UnitAddTorus.toComplexMatrix`. -/
lemma toComplexMatrix_def {d : Type*} (B : Matrix d d ℤ) :
    toComplexMatrix B = B.map (Int.castRingHom ℂ) := rfl
/-- Entry formula for `UnitAddTorus.toComplexMatrix`. -/
@[simp, grind =] lemma toComplexMatrix_apply {d : Type*} (B : Matrix d d ℤ) (i j : d) :
    toComplexMatrix B i j = (B i j : ℂ) := rfl

private def matOpC {d : Type*} [Fintype d] (M : Matrix d d ℂ) : ℝ :=
  1 + ∑ i : d, ∑ j : d, ‖M i j‖
private lemma one_le_matOpC {d : Type*} [Fintype d] (M : Matrix d d ℂ) : 1 ≤ matOpC M := by
  have : 0 ≤ ∑ i : d, ∑ j : d, ‖M i j‖ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  dsimp [matOpC]; linarith
private lemma matOpC_mulVec_le {d : Type*} [Fintype d] (M : Matrix d d ℂ) (v : d → ℂ) :
    ‖M *ᵥ v‖ ≤ matOpC M * ‖v‖ := by
  have hnn : 0 ≤ matOpC M * ‖v‖ := mul_nonneg (by linarith [one_le_matOpC M]) (norm_nonneg v)
  refine (pi_norm_le_iff_of_nonneg (x := M *ᵥ v) hnn).mpr fun i ↦ ?_
  calc ‖(M *ᵥ v) i‖ ≤ ∑ j : d, ‖M i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ j : d, ‖M i j‖ * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)
    _ = (∑ j : d, ‖M i j‖) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ matOpC M * ‖v‖ := mul_le_mul_of_nonneg_right ((Finset.single_le_sum
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)).trans
        (by dsimp [matOpC]; linarith)) (norm_nonneg v)
private lemma matOpC_pow_mulVec_le {d : Type*} [Fintype d] [DecidableEq d] (M : Matrix d d ℂ)
    (j : ℕ) (v : d → ℂ) : ‖(M ^ j) *ᵥ v‖ ≤ matOpC M ^ j * ‖v‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact (matOpC_mulVec_le M _).trans (by
      calc matOpC M * ‖(M ^ j) *ᵥ v‖ ≤ matOpC M * (matOpC M ^ j * ‖v‖) :=
            mul_le_mul_of_nonneg_left ih (by linarith [one_le_matOpC M])
        _ = matOpC M ^ (j + 1) * ‖v‖ := by rw [pow_succ']; ring)
private lemma eq_one_of_monic_natDegree_zero {R : Type*} [CommRing R] {p : R[X]}
    (hmon : p.Monic) (hdeg : p.natDegree = 0) : p = 1 := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg,
    show p.coeff 0 = p.leadingCoeff by rw [Polynomial.leadingCoeff, hdeg], hmon.leadingCoeff,
    map_one]

end PolynomialFactors

section SpectralSplitting

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Complexification commutes with matrix powers. -/
lemma toComplexMatrix_pow (B : Matrix d d ℤ) (n : ℕ) :
    toComplexMatrix (B ^ n) = toComplexMatrix B ^ n := map_pow (Int.castRingHom ℂ).mapMatrix B n

/-- The center-stable minimal polynomial $p_{cs} \in \mathbb{C}[X]$ of `B`. -/
def csMinpoly (B : Matrix d d ℤ) : ℂ[X] := csFactor (minpoly ℂ (toComplexMatrix B))
/-- Definitional formula for `UnitAddTorus.csMinpoly`. -/
lemma csMinpoly_def (B : Matrix d d ℤ) :
    csMinpoly B = csFactor (minpoly ℂ (toComplexMatrix B)) := rfl
/-- The unstable minimal polynomial $p_u \in \mathbb{C}[X]$ of `B`. -/
def uMinpoly (B : Matrix d d ℤ) : ℂ[X] := uFactor (minpoly ℂ (toComplexMatrix B))
/-- Definitional formula for `UnitAddTorus.uMinpoly`. -/
lemma uMinpoly_def (B : Matrix d d ℤ) :
    uMinpoly B = uFactor (minpoly ℂ (toComplexMatrix B)) := rfl
/-- Degree $r = \deg p_{cs}$ of the center-stable minimal polynomial of `B`. -/
def csDegree (B : Matrix d d ℤ) : ℕ := (csMinpoly B).natDegree
/-- Definitional formula for `UnitAddTorus.csDegree`. -/
lemma csDegree_def (B : Matrix d d ℤ) : csDegree B = (csMinpoly B).natDegree := rfl
/-- `csMinpoly B` is monic. -/
lemma monic_csMinpoly (B : Matrix d d ℤ) : (csMinpoly B).Monic := monic_csFactor _
/-- `uMinpoly B` is monic. -/
lemma monic_uMinpoly (B : Matrix d d ℤ) : (uMinpoly B).Monic := monic_uFactor _
/-- `csMinpoly B * uMinpoly B = minpoly ℂ (toComplexMatrix B)`. -/
theorem csMinpoly_mul_uMinpoly (B : Matrix d d ℤ) :
    csMinpoly B * uMinpoly B = minpoly ℂ (toComplexMatrix B) :=
  csFactor_mul_uFactor (minpoly.monic (Matrix.isIntegral (toComplexMatrix B)))

/-- The center-stable generalized eigenspace $E^{cs} = \ker(p_{cs}(B_{\mathbb{C}}))$. -/
def csSubspace (B : Matrix d d ℤ) : Submodule ℂ (d → ℂ) :=
  LinearMap.ker (Matrix.mulVecLin (aeval (toComplexMatrix B) (csMinpoly B)))
/-- Membership characterization of `UnitAddTorus.csSubspace`. -/
@[simp, grind =] lemma mem_csSubspace_iff (B : Matrix d d ℤ) (v : d → ℂ) :
    v ∈ csSubspace B ↔ (aeval (toComplexMatrix B) (csMinpoly B)) *ᵥ v = 0 := Iff.rfl
/-- The unstable generalized eigenspace $E^u = \ker(p_u(B_{\mathbb{C}}))$. -/
def uSubspace (B : Matrix d d ℤ) : Submodule ℂ (d → ℂ) :=
  LinearMap.ker (Matrix.mulVecLin (aeval (toComplexMatrix B) (uMinpoly B)))
/-- Membership characterization of `UnitAddTorus.uSubspace`. -/
@[simp, grind =] lemma mem_uSubspace_iff (B : Matrix d d ℤ) (v : d → ℂ) :
    v ∈ uSubspace B ↔ (aeval (toComplexMatrix B) (uMinpoly B)) *ᵥ v = 0 := Iff.rfl

/-- **Spectral splitting $\mathbb{C}^d = E^{cs} \oplus E^u$**. -/
theorem isCompl_csSubspace_uSubspace (B : Matrix d d ℤ) :
    IsCompl (csSubspace B) (uSubspace B) := by
  set Bℂ := toComplexMatrix B
  obtain ⟨u, v, huv⟩ := isCoprime_csFactor_uFactor (minpoly ℂ Bℂ) (minpoly ℂ Bℂ)
  rw [← csMinpoly_def B, ← uMinpoly_def B] at huv
  have hprod0 : aeval Bℂ (csMinpoly B * uMinpoly B) = 0 := by
    rw [csMinpoly_mul_uMinpoly B]; exact minpoly.aeval ℂ Bℂ
  constructor
  · rw [disjoint_iff, Submodule.eq_bot_iff]; intro x ⟨hxcs, hxu⟩
    have h1 : (aeval Bℂ (u * csMinpoly B + v * uMinpoly B)) *ᵥ x = x := by
      rw [huv, map_one, Matrix.one_mulVec]
    rw [map_add, map_mul, map_mul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, (mem_csSubspace_iff B x).mp hxcs, (mem_uSubspace_iff B x).mp hxu,
      Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero] at h1
    exact h1.symm
  · rw [codisjoint_iff, Submodule.eq_top_iff']; intro x
    have hxcs : (aeval Bℂ (v * uMinpoly B)) *ᵥ x ∈ csSubspace B := by
      rw [mem_csSubspace_iff, Matrix.mulVec_mulVec, ← map_mul,
        show csMinpoly B * (v * uMinpoly B) = v * (csMinpoly B * uMinpoly B) by ring,
        map_mul, hprod0, mul_zero, Matrix.zero_mulVec]
    have hxu : (aeval Bℂ (u * csMinpoly B)) *ᵥ x ∈ uSubspace B := by
      rw [mem_uSubspace_iff, Matrix.mulVec_mulVec, ← map_mul,
        show uMinpoly B * (u * csMinpoly B) = u * (csMinpoly B * uMinpoly B) by ring,
        map_mul, hprod0, mul_zero, Matrix.zero_mulVec]
    rw [← show (aeval Bℂ (v * uMinpoly B)) *ᵥ x + (aeval Bℂ (u * csMinpoly B)) *ᵥ x = x by
      rw [← Matrix.add_mulVec, ← map_add, add_comm, huv, map_one, Matrix.one_mulVec]]
    exact Submodule.add_mem_sup hxcs hxu

/-- Canonical projection $v \mapsto v_{cs}$ onto `csSubspace B` along `uSubspace B`. -/
def csProj (B : Matrix d d ℤ) : (d → ℂ) →ₗ[ℂ] (d → ℂ) :=
  (csSubspace B).subtype.comp
    ((csSubspace B).projectionOnto (uSubspace B) (isCompl_csSubspace_uSubspace B))
/-- Canonical projection $v \mapsto v_u$ onto `uSubspace B` along `csSubspace B`. -/
def uProj (B : Matrix d d ℤ) : (d → ℂ) →ₗ[ℂ] (d → ℂ) :=
  (uSubspace B).subtype.comp
    ((uSubspace B).projectionOnto (csSubspace B) (isCompl_csSubspace_uSubspace B).symm)
/-- Range membership of `UnitAddTorus.csProj`. -/
lemma csProj_mem (B : Matrix d d ℤ) (v : d → ℂ) : csProj B v ∈ csSubspace B :=
  ((csSubspace B).projectionOnto (uSubspace B) (isCompl_csSubspace_uSubspace B) v).property
/-- Range membership of `UnitAddTorus.uProj`. -/
lemma uProj_mem (B : Matrix d d ℤ) (v : d → ℂ) : uProj B v ∈ uSubspace B :=
  ((uSubspace B).projectionOnto (csSubspace B) (isCompl_csSubspace_uSubspace B).symm v).property
/-- Spectral decomposition identity `csProj B v + uProj B v = v`. -/
@[simp, grind =] lemma csProj_add_uProj (B : Matrix d d ℤ) (v : d → ℂ) :
    csProj B v + uProj B v = v :=
  LinearMap.congr_fun
    (Submodule.subtype_comp_projectionOnto_add_eq_id (isCompl_csSubspace_uSubspace B)) v
/-- `csProj B` fixes elements of `csSubspace B`. -/
lemma csProj_eq_self {B : Matrix d d ℤ} {v : d → ℂ} (hv : v ∈ csSubspace B) : csProj B v = v := by
  simp [csProj, Submodule.projectionOnto_apply_of_mem_left (isCompl_csSubspace_uSubspace B) hv]
/-- `uProj B` vanishes on `csSubspace B`. -/
lemma uProj_eq_zero_of_mem_cs {B : Matrix d d ℤ} {v : d → ℂ} (hv : v ∈ csSubspace B) :
    uProj B v = 0 := by
  simp [uProj, Submodule.projectionOnto_apply_of_mem_right (isCompl_csSubspace_uSubspace B).symm hv]
/-- `uProj B` fixes elements of `uSubspace B`. -/
lemma uProj_eq_self {B : Matrix d d ℤ} {v : d → ℂ} (hv : v ∈ uSubspace B) : uProj B v = v := by
  simp [uProj, Submodule.projectionOnto_apply_of_mem_left (isCompl_csSubspace_uSubspace B).symm hv]
/-- `csProj B` vanishes on `uSubspace B`. -/
lemma csProj_eq_zero_of_mem_u {B : Matrix d d ℤ} {v : d → ℂ} (hv : v ∈ uSubspace B) :
    csProj B v = 0 := by
  simp [csProj, Submodule.projectionOnto_apply_of_mem_right (isCompl_csSubspace_uSubspace B) hv]

/-- `csSubspace B` is invariant under every polynomial in `toComplexMatrix B`. -/
lemma aeval_mulVec_mem_csSubspace (B : Matrix d d ℤ) (f : ℂ[X]) {v : d → ℂ}
    (hv : v ∈ csSubspace B) : (aeval (toComplexMatrix B) f) *ᵥ v ∈ csSubspace B := by
  rw [mem_csSubspace_iff] at hv ⊢
  rw [Matrix.mulVec_mulVec, ← map_mul, mul_comm, map_mul, ← Matrix.mulVec_mulVec, hv,
    Matrix.mulVec_zero]
/-- `uSubspace B` is invariant under every polynomial in `toComplexMatrix B`. -/
lemma aeval_mulVec_mem_uSubspace (B : Matrix d d ℤ) (f : ℂ[X]) {v : d → ℂ}
    (hv : v ∈ uSubspace B) : (aeval (toComplexMatrix B) f) *ᵥ v ∈ uSubspace B := by
  rw [mem_uSubspace_iff] at hv ⊢
  rw [Matrix.mulVec_mulVec, ← map_mul, mul_comm, map_mul, ← Matrix.mulVec_mulVec, hv,
    Matrix.mulVec_zero]
/-- `csProj B` commutes with every polynomial in `toComplexMatrix B`. -/
lemma csProj_aeval_mulVec (B : Matrix d d ℤ) (f : ℂ[X]) (v : d → ℂ) :
    csProj B ((aeval (toComplexMatrix B) f) *ᵥ v) =
      (aeval (toComplexMatrix B) f) *ᵥ (csProj B v) := by
  conv_lhs => rw [← csProj_add_uProj B v]
  rw [Matrix.mulVec_add, map_add,
    csProj_eq_self (aeval_mulVec_mem_csSubspace B f (csProj_mem B v)),
    csProj_eq_zero_of_mem_u (aeval_mulVec_mem_uSubspace B f (uProj_mem B v)), add_zero]
/-- `uProj B` commutes with every polynomial in `toComplexMatrix B`. -/
lemma uProj_aeval_mulVec (B : Matrix d d ℤ) (f : ℂ[X]) (v : d → ℂ) :
    uProj B ((aeval (toComplexMatrix B) f) *ᵥ v) =
      (aeval (toComplexMatrix B) f) *ᵥ (uProj B v) := by
  conv_lhs => rw [← csProj_add_uProj B v]
  rw [Matrix.mulVec_add, map_add,
    uProj_eq_zero_of_mem_cs (aeval_mulVec_mem_csSubspace B f (csProj_mem B v)),
    uProj_eq_self (aeval_mulVec_mem_uSubspace B f (uProj_mem B v)), zero_add]
/-- `uProj B` commutes with powers of `toComplexMatrix B`. -/
lemma uProj_pow_mulVec (B : Matrix d d ℤ) (n : ℕ) (v : d → ℂ) :
    uProj B ((toComplexMatrix B ^ n) *ᵥ v) = (toComplexMatrix B ^ n) *ᵥ (uProj B v) := by
  simpa only [map_pow, aeval_X] using uProj_aeval_mulVec B (X ^ n) v

/-- `csMinpoly B` is the exact minimal polynomial of `toComplexMatrix B` on `csSubspace B`. -/
theorem aeval_eq_zero_on_csSubspace_iff (B : Matrix d d ℤ) (g : ℂ[X]) :
    (∀ v ∈ csSubspace B, (aeval (toComplexMatrix B) g) *ᵥ v = 0) ↔ csMinpoly B ∣ g := by
  set Bℂ := toComplexMatrix B
  constructor
  · intro hg
    have hall : aeval Bℂ (g * uMinpoly B) = 0 := by
      ext i j
      have hvec : (aeval Bℂ (g * uMinpoly B)) *ᵥ (Pi.single j 1) = 0 := by
        rw [map_mul, ← Matrix.mulVec_mulVec]
        refine hg _ (by rw [mem_csSubspace_iff, Matrix.mulVec_mulVec, ← map_mul,
          csMinpoly_mul_uMinpoly B, minpoly.aeval ℂ Bℂ, Matrix.zero_mulVec])
      simpa [Matrix.mulVec_single] using congrFun hvec i
    exact (mul_dvd_mul_iff_right (monic_uMinpoly B).ne_zero).mp
      (csMinpoly_mul_uMinpoly B ▸ minpoly.dvd ℂ Bℂ hall)
  · rintro ⟨q, rfl⟩ v hv
    rw [mul_comm (csMinpoly B) q, map_mul, ← Matrix.mulVec_mulVec, (mem_csSubspace_iff B v).mp hv,
      Matrix.mulVec_zero]

/-- **Adapted norm equivalence**: there exists `C₁ > 0` such that `C₁ * ‖uProj B v‖ ≤ ‖v‖`. -/
theorem exists_pos_mul_norm_uProj_le (B : Matrix d d ℤ) :
    ∃ C₁ > 0, ∀ v : d → ℂ, C₁ * ‖uProj B v‖ ≤ ‖v‖ := by
  let M : Matrix d d ℂ := LinearMap.toMatrix' (uProj B)
  have hK : 0 < matOpC M := zero_lt_one.trans_le (one_le_matOpC M)
  refine ⟨(matOpC M)⁻¹, inv_pos.mpr hK, fun v ↦ (inv_mul_le_iff₀ hK).mpr ?_⟩
  rw [show uProj B v = M *ᵥ v from
    (LinearMap.congr_fun (LinearMap.mulVecLin_toMatrix' (uProj B)) v).symm]
  exact matOpC_mulVec_le M v

/-- Roots of `minpoly ℂ (toComplexMatrix B)` coincide with roots of `(toComplexMatrix B).charpoly`.
-/
theorem mem_roots_minpoly_iff_isRoot_charpoly (B : Matrix d d ℤ) (μ : ℂ) :
    μ ∈ (minpoly ℂ (toComplexMatrix B)).roots ↔
      Polynomial.IsRoot (toComplexMatrix B).charpoly μ := by
  set Bℂ := toComplexMatrix B
  rw [Polynomial.mem_roots (minpoly.monic (Matrix.isIntegral Bℂ)).ne_zero]
  constructor
  · intro hμ; rcases minpoly.dvd ℂ Bℂ (Matrix.aeval_self_charpoly Bℂ) with ⟨q, hq⟩
    rw [Polynomial.IsRoot.def, hq, Polynomial.eval_mul, hμ.eq_zero, zero_mul]
  · intro hμ; obtain ⟨v, hv, hMv⟩ := (isRoot_charpoly_iff_exists_eigenvector Bℂ μ).mp hμ
    have h0 := aeval_mulVec_of_eigenvector Bℂ hMv (minpoly ℂ Bℂ)
    rw [minpoly.aeval ℂ Bℂ, Matrix.zero_mulVec] at h0
    rw [Polynomial.IsRoot.def]; by_contra hne; exact hv ((smul_eq_zero.mp h0.symm).resolve_left hne)

/-- Membership in `(uMinpoly B).roots` characterizes unstable eigenvalues of `B`. -/
theorem mem_roots_uMinpoly_iff (B : Matrix d d ℤ) (μ : ℂ) :
    μ ∈ (uMinpoly B).roots ↔ Polynomial.IsRoot (toComplexMatrix B).charpoly μ ∧ 1 < ‖μ‖ := by
  rw [uMinpoly_def, roots_uFactor, Multiset.mem_filter, mem_roots_minpoly_iff_isRoot_charpoly]

/-- `uSubspace B ≠ ⊥` if and only if `(uMinpoly B).roots` is nonempty. -/
theorem uSubspace_ne_bot_iff_roots_uMinpoly_nonempty (B : Matrix d d ℤ) :
    uSubspace B ≠ ⊥ ↔ (uMinpoly B).roots.toFinset.Nonempty := by
  set Bℂ := toComplexMatrix B
  constructor
  · intro hne; by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hu1 : uMinpoly B = 1 := by
      have hsplit := (IsAlgClosed.splits (uMinpoly B)).eq_prod_roots
      rw [(monic_uMinpoly B).leadingCoeff, Multiset.toFinset_eq_empty.mp hemp] at hsplit
      simpa using hsplit
    exact hne ((Submodule.eq_bot_iff _).mpr fun v hv ↦ by simpa [mem_uSubspace_iff, hu1] using hv)
  · rintro ⟨μ, hμ⟩ hbot
    obtain ⟨v, hv, hMv⟩ := (isRoot_charpoly_iff_exists_eigenvector Bℂ μ).mp
      ((mem_roots_uMinpoly_iff B μ).mp (Multiset.mem_toFinset.mp hμ)).1
    have hmem : v ∈ uSubspace B := by
      have hroot :=
        (Polynomial.mem_roots (monic_uMinpoly B).ne_zero).mp (Multiset.mem_toFinset.mp hμ)
      rw [mem_uSubspace_iff, aeval_mulVec_of_eigenvector Bℂ hMv, hroot.eq_zero, zero_smul]
    rw [hbot, Submodule.mem_bot] at hmem; exact hv hmem

/-- Minimal unstable eigenvalue modulus $\Lambda = \min \{ |\lambda| : |\lambda| > 1 \}$
(defaulting to `1` when `uSubspace B = ⊥`). -/
def minUnstableModulus (B : Matrix d d ℤ) : ℝ :=
  if h : ((uMinpoly B).roots.toFinset.image norm).Nonempty then
    ((uMinpoly B).roots.toFinset.image norm).min' h
  else 1
/-- Definitional formula for `UnitAddTorus.minUnstableModulus`. -/
lemma minUnstableModulus_def (B : Matrix d d ℤ) :
    minUnstableModulus B =
      if h : ((uMinpoly B).roots.toFinset.image norm).Nonempty then
        ((uMinpoly B).roots.toFinset.image norm).min' h else 1 := rfl
/-- Maximal unstable Jordan block slack
$q = \max \{ s_\lambda - 1 : \lambda \in \mathrm{spec}(B),\, |\lambda| = \Lambda \}$. -/
def unstableJordanSlack (B : Matrix d d ℤ) : ℕ :=
  ((uMinpoly B).roots.toFinset.filter fun μ ↦ ‖μ‖ = minUnstableModulus B).sup
    fun μ ↦ (minpoly ℂ (toComplexMatrix B)).rootMultiplicity μ - 1
/-- Definitional formula for `UnitAddTorus.unstableJordanSlack`. -/
lemma unstableJordanSlack_def (B : Matrix d d ℤ) :
    unstableJordanSlack B =
      ((uMinpoly B).roots.toFinset.filter fun μ ↦ ‖μ‖ = minUnstableModulus B).sup
        fun μ ↦ (minpoly ℂ (toComplexMatrix B)).rootMultiplicity μ - 1 := rfl

/-- When `uSubspace B ≠ ⊥`, `1 < minUnstableModulus B`. -/
theorem one_lt_minUnstableModulus_of_uSubspace_ne_bot {B : Matrix d d ℤ}
    (hu : uSubspace B ≠ ⊥) : 1 < minUnstableModulus B := by
  have hne := ((uSubspace_ne_bot_iff_roots_uMinpoly_nonempty B).mp hu).image norm
  simp only [minUnstableModulus_def, hne, ↓reduceDIte]
  obtain ⟨μ, hμ, hnorm⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
  rw [← hnorm]; exact ((mem_roots_uMinpoly_iff B μ).mp (Multiset.mem_toFinset.mp hμ)).2

/-- Every unstable eigenvalue `μ` of `B` satisfies `minUnstableModulus B ≤ ‖μ‖`. -/
theorem minUnstableModulus_le_norm_of_mem_roots_uMinpoly {B : Matrix d d ℤ} {μ : ℂ}
    (hμ : μ ∈ (uMinpoly B).roots) : minUnstableModulus B ≤ ‖μ‖ := by
  have hmem : ‖μ‖ ∈ (uMinpoly B).roots.toFinset.image norm :=
    Finset.mem_image_of_mem norm (Multiset.mem_toFinset.mpr hμ)
  have hne : ((uMinpoly B).roots.toFinset.image norm).Nonempty := ⟨‖μ‖, hmem⟩
  simp only [minUnstableModulus_def, hne, ↓reduceDIte]; exact Finset.min'_le _ _ hmem

/-- When `uSubspace B ≠ ⊥`, `csDegree B < Fintype.card d` (i.e., $r \le d - 1$). -/
theorem csDegree_lt_card_of_uSubspace_ne_bot {B : Matrix d d ℤ} (hu : uSubspace B ≠ ⊥) :
    csDegree B < Fintype.card d := by
  set Bℂ := toComplexMatrix B
  have hu_pos : 0 < (uMinpoly B).natDegree := by
    obtain ⟨μ, hμ⟩ := (uSubspace_ne_bot_iff_roots_uMinpoly_nonempty B).mp hu
    exact lt_of_lt_of_le (Multiset.card_pos_iff_exists_mem.mpr ⟨μ, Multiset.mem_toFinset.mp hμ⟩)
      (Polynomial.card_roots' (uMinpoly B))
  have hadd : csDegree B + (uMinpoly B).natDegree = (minpoly ℂ Bℂ).natDegree := by
    rw [csDegree_def, ← (monic_csMinpoly B).natDegree_mul (monic_uMinpoly B),
      csMinpoly_mul_uMinpoly]
  have hle_char : (minpoly ℂ Bℂ).natDegree ≤ Fintype.card d := by
    rw [← Matrix.charpoly_natDegree_eq_dim Bℂ]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd ℂ Bℂ (Matrix.aeval_self_charpoly Bℂ))
      Bℂ.charpoly_monic.ne_zero
  omega

private lemma uFactor_natDegree_pos_of_dvd_charpoly {B : Matrix d d ℤ} (hdet : B.det ≠ 0)
    (hno : ∀ μ : ℂ, Polynomial.IsRoot (toComplexMatrix B).charpoly μ →
      ∀ m : ℕ, 0 < m → μ ^ m ≠ 1)
    {q : ℚ[X]} (hq_mon : q.Monic) (hq_pos : 0 < q.natDegree)
    (hq_dvd : q.map (algebraMap ℚ ℂ) ∣ (toComplexMatrix B).charpoly) :
    0 < (uFactor (q.map (algebraMap ℚ ℂ))).natDegree := by
  set Bℂ := toComplexMatrix B; set qℂ : ℂ[X] := q.map (algebraMap ℚ ℂ)
  have hqℂ_mon : qℂ.Monic := hq_mon.map _
  by_contra h0; push Not at h0
  have hu1 : uFactor qℂ = 1 :=
    eq_one_of_monic_natDegree_zero (monic_uFactor qℂ) (Nat.eq_zero_of_le_zero h0)
  have hq_eq_cs : qℂ = csFactor qℂ := by
    have h := csFactor_mul_uFactor hqℂ_mon; rw [hu1, mul_one] at h; exact h.symm
  obtain ⟨μ, hμ⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < qℂ.roots.card by
    rw [(IsAlgClosed.splits qℂ).natDegree_eq_card_roots.symm,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective]; exact hq_pos)
  have hμ_q : Polynomial.IsRoot qℂ μ := (Polynomial.mem_roots hqℂ_mon.ne_zero).mp hμ
  have hμ_char : Polynomial.IsRoot Bℂ.charpoly μ := by
    rcases hq_dvd with ⟨r, hr⟩
    rw [Polynomial.IsRoot.def, hr, Polynomial.eval_mul, hμ_q.eq_zero, zero_mul]
  have hμ_int : IsIntegral ℤ μ := ⟨B.charpoly, B.charpoly_monic, by
    have hchar_map : B.charpoly.map (Int.castRingHom ℂ) = Bℂ.charpoly :=
      (Matrix.charpoly_map B (Int.castRingHom ℂ)).symm
    rw [Polynomial.eval₂_eq_eval_map]
    simpa [hchar_map, Polynomial.IsRoot.def] using hμ_char⟩
  have hμ_alg : IsAlgebraic ℚ μ :=
    IsIntegral.isAlgebraic ⟨q, hq_mon, by rw [Polynomial.eval₂_eq_eval_map]; exact hμ_q.eq_zero⟩
  have hprim_lc : (TauCeti.primitiveMinpoly μ).leadingCoeff = 1 := by
    rw [TauCeti.primitiveMinpoly_eq_minpoly_int hμ_int]; exact (minpoly.monic hμ_int).leadingCoeff
  have hdvd_min : minpoly ℚ μ ∣ q :=
    minpoly.dvd ℚ μ (by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hμ_q.eq_zero)
  have hmahler : TauCeti.mahlerMeasure μ = 1 := by
    rw [TauCeti.mahlerMeasure_eq_leadingCoeff_mul_prod, hprim_lc, Int.cast_one, one_mul]
    refine Multiset.prod_eq_one fun x hx ↦ ?_
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    have hz_q : z ∈ qℂ.roots := Multiset.mem_of_le
      (Polynomial.roots.le_of_dvd hqℂ_mon.ne_zero (Polynomial.map_dvd (algebraMap ℚ ℂ) hdvd_min)) hz
    rw [hq_eq_cs, roots_csFactor] at hz_q; exact max_eq_left (Multiset.mem_filter.mp hz_q).2
  rcases (TauCeti.mahlerMeasure_eq_one_iff hμ_alg).mp hmahler with rfl | ⟨m, hm, hμm⟩
  · obtain ⟨v, hv, hMv⟩ := (isRoot_charpoly_iff_exists_eigenvector Bℂ 0).mp hμ_char
    have hdet0 : Bℂ.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, by simpa using hMv⟩
    have hmap_det : Bℂ.det = (B.det : ℂ) := ((Int.castRingHom ℂ).map_det B).symm
    rw [hmap_det, Int.cast_eq_zero] at hdet0; exact hdet hdet0
  · exact hno μ hμ_char m hm hμm

/-- **Kronecker consequence**: if `B : Matrix d d ℤ` has `B.det ≠ 0`, `Nonempty d`, and no
root-of-unity eigenvalue, then `uSubspace B ≠ ⊥`. -/
theorem uSubspace_ne_bot_of_no_rootOfUnity_eigenvalue [Nonempty d] {B : Matrix d d ℤ}
    (hdet : B.det ≠ 0)
    (hno : ∀ μ : ℂ, Polynomial.IsRoot (toComplexMatrix B).charpoly μ →
      ∀ m : ℕ, 0 < m → μ ^ m ≠ 1) : uSubspace B ≠ ⊥ := by
  set Bℂ := toComplexMatrix B
  let q : ℚ[X] := B.charpoly.map (Int.castRingHom ℚ)
  have hq_map : q.map (algebraMap ℚ ℂ) = Bℂ.charpoly := by
    have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
      RingHom.ext_int _ _
    dsimp [q]; rw [Polynomial.map_map, hcomp, ← Matrix.charpoly_map B (Int.castRingHom ℂ)]; rfl
  have hq_pos : 0 < q.natDegree := by
    dsimp [q]; rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _),
      Matrix.charpoly_natDegree_eq_dim]; exact Fintype.card_pos
  have hu_pos := uFactor_natDegree_pos_of_dvd_charpoly hdet hno (B.charpoly_monic.map _) hq_pos
    (hq_map ▸ dvd_refl _)
  rw [hq_map] at hu_pos
  obtain ⟨μ, hμ⟩ := Multiset.card_pos_iff_exists_mem.mp
    (show 0 < (uFactor Bℂ.charpoly).roots.card by
      rw [(IsAlgClosed.splits _).natDegree_eq_card_roots.symm]; exact hu_pos)
  rw [roots_uFactor, Multiset.mem_filter, Polynomial.mem_roots Bℂ.charpoly_monic.ne_zero] at hμ
  exact (uSubspace_ne_bot_iff_roots_uMinpoly_nonempty B).mpr
    ⟨μ, Multiset.mem_toFinset.mpr ((mem_roots_uMinpoly_iff B μ).mpr hμ)⟩

/-- Every ergodic nonsingular integer toral endomorphism on a nonempty torus has
`uSubspace Tᵀ ≠ ⊥`. -/
theorem uSubspace_ne_bot_of_ergodic [Nonempty d] {T : Matrix d d ℤ} (hT : T.det ≠ 0)
    (herg : Ergodic (matrixEndomorphism T) (volume : Measure (UnitAddTorus d))) :
    uSubspace Tᵀ ≠ ⊥ :=
  uSubspace_ne_bot_of_no_rootOfUnity_eigenvalue (by rwa [Matrix.det_transpose])
    ((ergodic_matrixEndomorphism_iff_no_rootOfUnity_eigenvalue hT).mp herg)

end SpectralSplitting

/-! ### 3. Structural Lemma: Unstable Jordan Lower Bound -/

section StructuralLemma

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma exists_bezout_partition_nonempty {ι : Type*} [DecidableEq ι] {S : Finset ι}
    (hS : S.Nonempty) (g : ι → ℂ[X])
    (hcop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsCoprime (g i) (g j)) :
    ∃ e : ι → ℂ[X], (∑ i ∈ S, e i = 1) ∧
      ∀ j ∈ S, (∏ i ∈ S.erase j, g i) ∣ e j := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact ⟨fun _ ↦ 1, by simp, fun j hj ↦ by rw [Finset.mem_singleton.mp hj]; simp⟩
  | cons a s ha hs ih =>
    obtain ⟨e, he_sum, he_dvd⟩ := ih fun i hi j hj hij ↦
      hcop i (Finset.mem_cons_of_mem hi) j (Finset.mem_cons_of_mem hj) hij
    obtain ⟨u, v, huv⟩ := IsCoprime.prod_right fun i hi ↦
      hcop a (Finset.mem_cons_self a s) i (Finset.mem_cons_of_mem hi) (fun h ↦ ha (h ▸ hi))
    let e' : ι → ℂ[X] := fun j ↦ if j = a then v * ∏ i ∈ s, g i else u * g a * e j
    refine ⟨e', ?_, ?_⟩
    · rw [Finset.sum_cons]
      have hs_val : ∑ i ∈ s, e' i = u * g a * ∑ i ∈ s, e i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi ↦ by simp [e', show i ≠ a from fun h ↦ ha (h ▸ hi)]
      rw [show e' a = v * ∏ i ∈ s, g i by simp [e'], hs_val, he_sum, mul_one, add_comm]; exact huv
    · intro j hj
      rcases Finset.mem_cons.mp hj with rfl | hjs
      · simp only [e', ↓reduceIte, Finset.erase_cons]; exact dvd_mul_left _ _
      · have hja : j ≠ a := fun h ↦ ha (h ▸ hjs)
        simp only [e', hja, ↓reduceIte]
        have herase : (Finset.cons a s ha).erase j = Finset.cons a (s.erase j)
            (fun h ↦ ha (Finset.mem_of_mem_erase h)) := by
          ext x; simp only [Finset.mem_erase, Finset.mem_cons]
          exact ⟨fun ⟨hxj, hx⟩ ↦ hx.elim Or.inl (fun hxs ↦ Or.inr ⟨hxj, hxs⟩),
            fun hx ↦ hx.elim (fun hxa ↦ ⟨hxa ▸ hja.symm, Or.inl hxa⟩)
              (fun ⟨hxj, hxs⟩ ↦ ⟨hxj, Or.inr hxs⟩)⟩
        rw [herase, Finset.prod_cons]
        rcases he_dvd j hjs with ⟨q, hq⟩
        exact ⟨u * q, by rw [hq]; ring⟩

private lemma jordan_block_inverse_bound (Bℂ : Matrix d d ℂ) {μ : ℂ} (hμ : μ ≠ 0) {s : ℕ}
    (hs : 1 ≤ s) :
    ∃ C > 0, ∀ (v : d → ℂ), ((Bℂ - μ • (1 : Matrix d d ℂ)) ^ s) *ᵥ v = 0 →
      ∀ n : ℕ, 1 ≤ n →
        ‖v‖ ≤ C * (n : ℝ) ^ (s - 1) * ‖μ‖⁻¹ ^ n * ‖(Bℂ ^ n) *ᵥ v‖ := by
  let N : Matrix d d ℂ := μ⁻¹ • (Bℂ - μ • (1 : Matrix d d ℂ))
  have hB_eq : Bℂ = μ • ((1 : Matrix d d ℂ) + N) := by
    dsimp [N]; rw [smul_add, smul_smul, mul_inv_cancel₀ hμ, one_smul, add_sub_cancel]
  let S : Matrix d d ℂ := ∑ j ∈ Finset.range s, (-N) ^ j
  let R : Matrix d d ℂ := μ⁻¹ • S
  have hRB : R * Bℂ = 1 - (-N) ^ s := by
    have hneg := congrArg Neg.neg (geom_sum_mul (-N) s)
    rw [← mul_neg, neg_sub, sub_neg_eq_add, neg_sub] at hneg
    dsimp [R]
    rw [hB_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hμ, one_smul]
    exact hneg
  have hcomm_NB : Commute N Bℂ :=
    (Commute.sub_left (Commute.refl Bℂ) (Commute.smul_left (Commute.one_left Bℂ) μ)).smul_left _
  have hinv_pow (u : d → ℂ) (hu : (N ^ s) *ᵥ u = 0) (n : ℕ) :
      (R ^ n) *ᵥ ((Bℂ ^ n) *ᵥ u) = u := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hNu : (N ^ s) *ᵥ ((Bℂ ^ n) *ᵥ u) = 0 := by
        rw [Matrix.mulVec_mulVec, (hcomm_NB.pow_left s).pow_right n, ← Matrix.mulVec_mulVec, hu,
          Matrix.mulVec_zero]
      have hstep : R *ᵥ (Bℂ *ᵥ ((Bℂ ^ n) *ᵥ u)) = (Bℂ ^ n) *ᵥ u := by
        rw [Matrix.mulVec_mulVec, hRB, Matrix.sub_mulVec, Matrix.one_mulVec, neg_pow,
          ← Matrix.mulVec_mulVec, hNu, Matrix.mulVec_zero, sub_zero]
      rw [pow_succ, pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hstep, ih]
  let M : Matrix d d ℂ := S - 1
  let Q : Matrix d d ℂ := -(∑ j ∈ Finset.range (s - 1), (-N) ^ j)
  have hMQ : M = N * Q := by
    have hS_split : S = 1 + ∑ j ∈ Finset.range (s - 1), (-N) ^ (j + 1) := by
      dsimp [S]; conv_lhs => rw [← Nat.sub_add_cancel hs, Finset.sum_range_succ']
      simp [add_comm]
    have hsum_eq : ∑ j ∈ Finset.range (s - 1), (-N) ^ (j + 1) = N * Q := by
      dsimp [Q]; rw [Matrix.mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ', Matrix.neg_mul]
    dsimp [M]; rw [hS_split, hsum_eq, add_sub_cancel_left]
  have hNQ : Commute N Q :=
    (Commute.sum_right _ _ _ fun j _ ↦ (Commute.neg_right (Commute.refl N)).pow_right j).neg_right
  have hM_pow_zero (y : d → ℂ) (hy : (N ^ s) *ᵥ y = 0) {j : ℕ} (hj : s ≤ j) :
      (M ^ j) *ᵥ y = 0 := by
    have hMs : (M ^ s) *ᵥ y = 0 := by
      rw [hMQ, hNQ.mul_pow, (hNQ.pow_left s).pow_right s, ← Matrix.mulVec_mulVec, hy,
        Matrix.mulVec_zero]
    rw [← Nat.sub_add_cancel hj, pow_add, ← Matrix.mulVec_mulVec, hMs, Matrix.mulVec_zero]
  have hK1 : 1 ≤ matOpC M := one_le_matOpC M
  let C : ℝ := ∑ j ∈ Finset.range s, matOpC M ^ j
  have hC_pos : 0 < C := by
    have hle := Finset.single_le_sum (f := fun j ↦ matOpC M ^ j) (fun _ _ ↦ by positivity)
      (Finset.mem_range.mpr hs)
    simp only [pow_zero] at hle; linarith
  refine ⟨C, hC_pos, fun v hv n hn ↦ ?_⟩
  have hNv : (N ^ s) *ᵥ v = 0 := by
    dsimp [N]; rw [_root_.smul_pow, Matrix.smul_mulVec, hv, smul_zero]
  set y : d → ℂ := (Bℂ ^ n) *ᵥ v
  have hNy : (N ^ s) *ᵥ y = 0 := by
    dsimp [y]; rw [Matrix.mulVec_mulVec, (hcomm_NB.pow_left s).pow_right n,
      ← Matrix.mulVec_mulVec, hNv, Matrix.mulVec_zero]
  have hRn_y : v = (μ⁻¹ ^ n) • ∑ j ∈ Finset.range s, (n.choose j : ℂ) • ((M ^ j) *ᵥ y) := by
    rw [← hinv_pow v hNv n,
      show R = μ⁻¹ • (M + (1 : Matrix d d ℂ)) by dsimp [R, M]; rw [sub_add_cancel],
      _root_.smul_pow, Matrix.smul_mulVec]
    have hsum_mv (f : ℕ → Matrix d d ℂ) (t : Finset ℕ) :
        (∑ j ∈ t, f j) *ᵥ y = ∑ j ∈ t, f j *ᵥ y := by
      induction t using Finset.cons_induction with
      | empty => simp
      | cons a u ha ih => rw [Finset.sum_cons, Finset.sum_cons, Matrix.add_mulVec, ih]
    congr 1; rw [(Commute.one_right M).add_pow n]; simp only [one_pow, mul_one]; rw [hsum_mv]
    have hcast (j : ℕ) : (M ^ j * (n.choose j : Matrix d d ℂ)) *ᵥ y =
        (n.choose j : ℂ) • ((M ^ j) *ᵥ y) := by
      have hnat : (n.choose j : Matrix d d ℂ) = (n.choose j : ℂ) • (1 : Matrix d d ℂ) := by
        ext a b; simp [Matrix.natCast_apply, Matrix.one_apply]
      rw [hnat, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec]
    simp_rw [hcast]
    rw [Finset.sum_subset (Finset.subset_union_left (s₁ := Finset.range (n + 1))
        (s₂ := Finset.range s)), ← Finset.sum_subset
      (Finset.subset_union_right (s₁ := Finset.range (n + 1)) (s₂ := Finset.range s))]
    · intro j _ hj; rw [Finset.mem_range, not_lt] at hj; rw [hM_pow_zero y hNy hj, smul_zero]
    · intro j _ hj; rw [Finset.mem_range, not_lt] at hj
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le hj), Nat.cast_zero, zero_smul]
  rw [hRn_y, norm_smul, norm_pow, norm_inv]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsum_bd : ‖∑ j ∈ Finset.range s, (n.choose j : ℂ) • ((M ^ j) *ᵥ y)‖ ≤
      C * (n : ℝ) ^ (s - 1) * ‖y‖ :=
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum
      (g := fun j ↦ (n : ℝ) ^ (s - 1) * (matOpC M ^ j * ‖y‖)) fun j hj ↦ by
      rw [norm_smul, Complex.norm_natCast]
      have hch : (n.choose j : ℝ) ≤ (n : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow n j
      exact mul_le_mul (hch.trans (pow_le_pow_right₀ hn1
        (by have := Finset.mem_range.mp hj; omega))) (matOpC_pow_mulVec_le M j y)
        (norm_nonneg _) (by positivity)).trans_eq <| by
      dsimp [C]; rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact (mul_le_mul_of_nonneg_left hsum_bd (by positivity)).trans_eq (by ring)

private lemma exists_poly_mul_ratio_pow_le (k : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ D > 0, ∀ n : ℕ, (n : ℝ) ^ k * r ^ n ≤ D := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
    (tendsto_pow_const_mul_const_pow_of_lt_one k hr0.le hr1)) 1 zero_lt_one
  let M : ℝ := (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun n ↦ (n : ℝ) ^ k * r ^ n
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun n ↦ ?_⟩
  by_cases hn : n ≤ N
  · exact (Finset.le_sup' (f := fun m : ℕ ↦ (m : ℝ) ^ k * r ^ m)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_left _ _)
  · have hlt := hN n (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact hlt.le.trans (le_max_right _ _)

/-- **Structural lemma (unstable Jordan lower bound).**
Assume `uSubspace B ≠ ⊥`. With `Λ = minUnstableModulus B` and `q = unstableJordanSlack B`,
there exists `C_u > 0` such that
$$\|B_{\mathbb{C}}^n v\| \ge C_u \, n^{-q} \Lambda^n \|v\|$$
for all $v \in E^u$ and all $n \ge 1$. -/
theorem exists_unstable_pow_mulVec_lower_bound {B : Matrix d d ℤ} (hu : uSubspace B ≠ ⊥) :
    ∃ Cu > 0, ∀ v ∈ uSubspace B, ∀ n : ℕ, 1 ≤ n →
      Cu * (n : ℝ) ^ (-(unstableJordanSlack B : ℝ)) * (minUnstableModulus B) ^ n * ‖v‖ ≤
        ‖(toComplexMatrix B ^ n) *ᵥ v‖ := by
  set Bℂ := toComplexMatrix B; set Λ := minUnstableModulus B; set q := unstableJordanSlack B
  have hΛ0 : 0 < Λ := zero_lt_one.trans (one_lt_minUnstableModulus_of_uSubspace_ne_bot hu)
  set S : Finset ℂ := (uMinpoly B).roots.toFinset
  have hS_ne : S.Nonempty := (uSubspace_ne_bot_iff_roots_uMinpoly_nonempty B).mp hu
  let mult : ℂ → ℕ := fun μ ↦ (uMinpoly B).roots.count μ
  let g : ℂ → ℂ[X] := fun μ ↦ (X - C μ) ^ mult μ
  have hu_prod : uMinpoly B = ∏ μ ∈ S, g μ := by
    have hsplit := (IsAlgClosed.splits (uMinpoly B)).eq_prod_roots
    rw [(monic_uMinpoly B).leadingCoeff, map_one, one_mul] at hsplit
    rw [hsplit, Finset.prod_multiset_map_count]
  obtain ⟨e, he_sum, he_dvd⟩ := exists_bezout_partition_nonempty hS_ne g
    fun μ _ ν _ hne ↦ (isCoprime_X_sub_C hne).pow
  have hcomp_bound (μ : ℂ) (hμ : μ ∈ S) :
      ∃ Cμ > 0, ∀ v ∈ uSubspace B, ∀ n : ℕ, 1 ≤ n →
        ‖(aeval Bℂ (e μ)) *ᵥ v‖ ≤ Cμ * (n : ℝ) ^ q * Λ⁻¹ ^ n * ‖(Bℂ ^ n) *ᵥ v‖ := by
    have hμ_mem : μ ∈ (uMinpoly B).roots := Multiset.mem_toFinset.mp hμ
    have hμ_gt : 1 < ‖μ‖ := ((mem_roots_uMinpoly_iff B μ).mp hμ_mem).2
    obtain ⟨C₁, hC₁, hjb⟩ := jordan_block_inverse_bound Bℂ
      (norm_pos_iff.mp (zero_lt_one.trans hμ_gt)) (Multiset.count_pos.mpr hμ_mem)
    let Qμ : Matrix d d ℂ := aeval Bℂ (e μ)
    have hKQ : 0 < matOpC Qμ := zero_lt_one.trans_le (one_le_matOpC Qμ)
    have hex_ratio : ∃ D > 0, ∀ n : ℕ, 1 ≤ n →
        (n : ℝ) ^ (mult μ - 1) * ‖μ‖⁻¹ ^ n ≤ D * (n : ℝ) ^ q * Λ⁻¹ ^ n := by
      rcases eq_or_lt_of_le (minUnstableModulus_le_norm_of_mem_roots_uMinpoly hμ_mem) with hEq | hLt
      · refine ⟨1, zero_lt_one, fun n hn ↦ ?_⟩
        have hmult_eq : mult μ = (minpoly ℂ Bℂ).rootMultiplicity μ := by
          dsimp [mult]; rw [uMinpoly_def, roots_uFactor,
            Multiset.count_filter_of_pos (p := fun z : ℂ ↦ 1 < ‖z‖) hμ_gt, Polynomial.count_roots]
        have hle_q : mult μ - 1 ≤ q := hmult_eq ▸ Finset.le_sup
          (f := fun z ↦ (minpoly ℂ Bℂ).rootMultiplicity z - 1)
          (Finset.mem_filter.mpr ⟨hμ, hEq.symm⟩)
        rw [one_mul, ← hEq]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast hn) hle_q)
          (pow_nonneg (inv_nonneg.mpr hΛ0.le) n)
      · obtain ⟨D, hD, hDbd⟩ := exists_poly_mul_ratio_pow_le (mult μ - 1)
          (div_pos hΛ0 (zero_lt_one.trans hμ_gt)) ((div_lt_one (zero_lt_one.trans hμ_gt)).mpr hLt)
        refine ⟨D, hD, fun n hn ↦ ?_⟩
        rw [show (n : ℝ) ^ (mult μ - 1) * ‖μ‖⁻¹ ^ n =
            ((n : ℝ) ^ (mult μ - 1) * (Λ / ‖μ‖) ^ n) * Λ⁻¹ ^ n by
          rw [div_pow, inv_pow, inv_pow]; field_simp [hΛ0.ne', (zero_lt_one.trans hμ_gt).ne']]
        exact mul_le_mul_of_nonneg_right
          ((hDbd n).trans (le_mul_of_one_le_right hD.le (one_le_pow₀ (by exact_mod_cast hn))))
          (pow_nonneg (inv_nonneg.mpr hΛ0.le) n)
    obtain ⟨D, hD, hDbd⟩ := hex_ratio
    refine ⟨C₁ * D * matOpC Qμ, by positivity, fun v hv n hn ↦ ?_⟩
    have hann : ((Bℂ - μ • (1 : Matrix d d ℂ)) ^ mult μ) *ᵥ (Qμ *ᵥ v) = 0 := by
      have hg_eq : (Bℂ - μ • (1 : Matrix d d ℂ)) ^ mult μ = aeval Bℂ (g μ) := by
        simp [g, Algebra.algebraMap_eq_smul_one]
      rw [hg_eq, Matrix.mulVec_mulVec, ← map_mul]
      rcases he_dvd μ hμ with ⟨q₀, hq₀⟩
      rw [show g μ * e μ = q₀ * uMinpoly B by
          rw [hq₀, hu_prod, ← Finset.mul_prod_erase S g hμ]; ring,
        map_mul, ← Matrix.mulVec_mulVec, (mem_uSubspace_iff B v).mp hv, Matrix.mulVec_zero]
    have hcomm_n : (Bℂ ^ n) *ᵥ (Qμ *ᵥ v) = Qμ *ᵥ ((Bℂ ^ n) *ᵥ v) := by
      dsimp [Qμ]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        show Bℂ ^ n = aeval Bℂ (X ^ n : ℂ[X]) by simp, ← map_mul, ← map_mul, mul_comm]
    calc ‖Qμ *ᵥ v‖ ≤ C₁ * (n : ℝ) ^ (mult μ - 1) * ‖μ‖⁻¹ ^ n * ‖(Bℂ ^ n) *ᵥ (Qμ *ᵥ v)‖ :=
            hjb (Qμ *ᵥ v) hann n hn
      _ = C₁ * ((n : ℝ) ^ (mult μ - 1) * ‖μ‖⁻¹ ^ n) * ‖Qμ *ᵥ ((Bℂ ^ n) *ᵥ v)‖ := by
            rw [hcomm_n]; ring
      _ ≤ C₁ * (D * (n : ℝ) ^ q * Λ⁻¹ ^ n) * (matOpC Qμ * ‖(Bℂ ^ n) *ᵥ v‖) := by
            have := hDbd n hn; have := matOpC_mulVec_le Qμ ((Bℂ ^ n) *ᵥ v); gcongr
      _ = (C₁ * D * matOpC Qμ) * (n : ℝ) ^ q * Λ⁻¹ ^ n * ‖(Bℂ ^ n) *ᵥ v‖ := by ring
  choose Cμ hCμ_pos hCμ_bd using hcomp_bound
  let Ctot : ℝ := 1 + ∑ μ ∈ S.attach, Cμ μ.val μ.property
  have hCtot : 0 < Ctot := by
    have : 0 ≤ ∑ μ ∈ S.attach, Cμ μ.val μ.property :=
        Finset.sum_nonneg fun μ _ ↦ (hCμ_pos μ.val μ.property).le
    dsimp [Ctot]; linarith
  refine ⟨Ctot⁻¹, inv_pos.mpr hCtot, fun v hv n hn ↦ ?_⟩
  have hv_sum : v = ∑ μ ∈ S.attach, (aeval Bℂ (e μ.val)) *ᵥ v := by
    rw [← Matrix.sum_mulVec, ← map_sum,
      show ∑ μ ∈ S.attach, e μ.val = 1 by simpa [Finset.sum_attach] using he_sum,
      map_one, Matrix.one_mulVec]
  have hle : ‖v‖ ≤ Ctot * (n : ℝ) ^ q * Λ⁻¹ ^ n * ‖(Bℂ ^ n) *ᵥ v‖ := by
    calc ‖v‖ = ‖∑ μ ∈ S.attach, (aeval Bℂ (e μ.val)) *ᵥ v‖ := by conv_lhs => rw [hv_sum]
      _ ≤ ∑ μ ∈ S.attach, ‖(aeval Bℂ (e μ.val)) *ᵥ v‖ := norm_sum_le _ _
      _ ≤ ∑ μ ∈ S.attach, Cμ μ.val μ.property * (n : ℝ) ^ q * Λ⁻¹ ^ n * ‖(Bℂ ^ n) *ᵥ v‖ :=
          Finset.sum_le_sum fun μ _ ↦ hCμ_bd μ.val μ.property v hv n hn
      _ = (∑ μ ∈ S.attach, Cμ μ.val μ.property) * (n : ℝ) ^ q * Λ⁻¹ ^ n * ‖(Bℂ ^ n) *ᵥ v‖ := by
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      _ ≤ Ctot * (n : ℝ) ^ q * Λ⁻¹ ^ n * ‖(Bℂ ^ n) *ᵥ v‖ := by
          have : ∑ μ ∈ S.attach, Cμ μ.val μ.property ≤ Ctot := by dsimp [Ctot]; linarith
          gcongr
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfac_eq : Ctot⁻¹ * (n : ℝ) ^ (-(q : ℝ)) * Λ ^ n * (Ctot * (n : ℝ) ^ q * Λ⁻¹ ^ n) = 1 := by
    rw [Real.rpow_neg hn_pos.le, Real.rpow_natCast, inv_pow]
    field_simp [hCtot.ne', (pow_pos hn_pos q).ne', (pow_pos hΛ0 n).ne']
  calc Ctot⁻¹ * (n : ℝ) ^ (-(q : ℝ)) * Λ ^ n * ‖v‖
      ≤ Ctot⁻¹ * (n : ℝ) ^ (-(q : ℝ)) * Λ ^ n *
          (Ctot * (n : ℝ) ^ q * Λ⁻¹ ^ n * ‖(Bℂ ^ n) *ᵥ v‖) := by gcongr
    _ = (Ctot⁻¹ * (n : ℝ) ^ (-(q : ℝ)) * Λ ^ n * (Ctot * (n : ℝ) ^ q * Λ⁻¹ ^ n)) *
          ‖(Bℂ ^ n) *ᵥ v‖ := by ring
    _ = ‖(Bℂ ^ n) *ᵥ v‖ := by rw [hfac_eq, one_mul]

end StructuralLemma

/-! ### 4. Katznelson's Diophantine Estimate -/

section KatznelsonLemma

private lemma exists_submatrix_det_ne_zero_of_linearIndependent {d : Type*} [Finite d] {n : ℕ}
    (A : Matrix d (Fin n) ℚ) (hli : LinearIndependent ℚ (fun j : Fin n ↦ Aᵀ j)) :
    ∃ ι : Fin n → d, (A.submatrix ι id).det ≠ 0 := by
  classical
  have : Fintype d := Fintype.ofFinite d
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc
    exact funext (Fintype.linearIndependent_iff.mp hli c (by
      ext i
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm] using congrFun hc i))
  have hspan : Submodule.span ℚ (Set.range (fun i : d ↦ A i)) = ⊤ := by
    by_contra hne
    have hrank_lt := Submodule.finrank_lt hne
    have hsurj : LinearMap.range Aᵀ.mulVecLin =
        Submodule.span ℚ (Set.range (fun i : d ↦ A i)) := by
      ext x
      simp only [LinearMap.mem_range, Matrix.mulVecLin_apply,
        Submodule.mem_span_range_iff_exists_fun]
      exact exists_congr fun y ↦ ⟨fun h ↦ funext fun j ↦ by
        simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun h j,
        fun h ↦ funext fun j ↦ by simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun h j⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero] at hrn
    have hrank_trans : Module.finrank ℚ (LinearMap.range Aᵀ.mulVecLin) =
        Module.finrank ℚ (LinearMap.range A.mulVecLin) := by
      rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin, Matrix.rank_transpose]
    rw [← hsurj, hrank_trans, hrn] at hrank_lt; exact lt_irrefl _ hrank_lt
  obtain ⟨I, hI_sub, hI_span, hI_li⟩ := exists_linearIndependent ℚ (Set.range (fun i : d ↦ A i))
  rw [hspan] at hI_span
  have : Fintype I := ((Set.finite_range _).subset hI_sub).fintype
  let b : Module.Basis I ℚ (Fin n → ℚ) :=
    Module.Basis.mk hI_li (by simpa [Subtype.range_coe_subtype] using hI_span.ge)
  have hcard : Fintype.card I = n := by
    have h1 := Module.finrank_eq_card_basis b; rw [Module.finrank_fin_fun] at h1; exact h1.symm
  let e : Fin n ≃ I := (Fintype.equivFinOfCardEq hcard).symm
  choose ι hι using fun a : Fin n ↦ show ∃ i : d, A i = (e a).val from hI_sub (e a).property
  refine ⟨ι, fun hdet0 ↦ ?_⟩
  have hli_rows : LinearIndependent ℚ (fun a : Fin n ↦ (A.submatrix ι id) a) := by
    rw [show (fun a : Fin n ↦ (A.submatrix ι id) a) = fun a : Fin n ↦ b (e a) by
      ext a j; simp [b, hι a]]
    exact b.linearIndependent.comp e e.injective
  obtain ⟨c, hc0, hcmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    (show (A.submatrix ι id)ᵀ.det = 0 by rwa [Matrix.det_transpose])
  exact hc0 (funext (Fintype.linearIndependent_iff.mp hli_rows c (by
    ext j; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hcmul j)))

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma aeval_map_rat_complex (Bℚ : Matrix d d ℚ) (q : ℚ[X]) :
    aeval ((algebraMap ℚ ℂ).mapMatrix Bℚ) (q.map (algebraMap ℚ ℂ)) =
      (algebraMap ℚ ℂ).mapMatrix (aeval Bℚ q) := by
  induction q using Polynomial.induction_on' with
  | add f g ihf ihg => rw [Polynomial.map_add, map_add, map_add, map_add, ihf, ihg]
  | monomial n a =>
    rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial, ← map_pow,
      Matrix.algebraMap_eq_diagonal, Matrix.algebraMap_eq_diagonal]
    ext i j; simp [Matrix.diagonal_mul]

private lemma map_minpoly_rat_eq_minpoly_complex (B : Matrix d d ℤ) :
    (minpoly ℚ (B.map (Int.castRingHom ℚ))).map (algebraMap ℚ ℂ) =
      minpoly ℂ (toComplexMatrix B) := by
  set Bℚ : Matrix d d ℚ := B.map (Int.castRingHom ℚ); set Bℂ : Matrix d d ℂ := toComplexMatrix B
  have hmap_B : (algebraMap ℚ ℂ).mapMatrix Bℚ = Bℂ := by ext i j; simp [Bℚ, Bℂ, toComplexMatrix_def]
  have hdvd1 : minpoly ℂ Bℂ ∣ (minpoly ℚ Bℚ).map (algebraMap ℚ ℂ) := minpoly.dvd ℂ Bℂ (by
    rw [← hmap_B, aeval_map_rat_complex, minpoly.aeval ℚ Bℚ, map_zero])
  have hinj1 : Function.Injective (LinearMap.toSpanSingleton ℚ ℂ (1 : ℂ)) := fun q₁ q₂ h ↦ by
    simpa [LinearMap.toSpanSingleton_apply, Algebra.smul_def] using h
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hinj1)
  have hφ1 : φ 1 = 1 := by simpa [LinearMap.toSpanSingleton_apply] using LinearMap.congr_fun hφ 1
  set p := minpoly ℂ Bℂ; set n := p.natDegree
  let g : ℚ[X] := ∑ j ∈ Finset.range (n + 1), C (φ (p.coeff j)) * X ^ j
  have hg_coeff (j : ℕ) : g.coeff j = if j ≤ n then φ (p.coeff j) else 0 := by
    rw [show g.coeff j = ∑ k ∈ Finset.range (n + 1), (C (φ (p.coeff k)) * X ^ k).coeff j by
      simpa only [g, Polynomial.lcoeff_apply] using
        map_sum (Polynomial.lcoeff ℚ j) (fun k ↦ C (φ (p.coeff k)) * X ^ k) (Finset.range (n + 1))]
    simp_rw [show ∀ k, (C (φ (p.coeff k)) * X ^ k).coeff j =
        if j = k then φ (p.coeff k) else 0 from fun k ↦ by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; split_ifs <;> simp, Finset.sum_ite_eq]
    simp
  have hg_deg : g.natDegree ≤ n := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
    rw [hg_coeff, ite_eq_right (fun h ↦ absurd h (not_le.mpr hj))]
  have hg_lead : g.coeff n = 1 := by
    rw [hg_coeff]; simp only [le_rfl, ↓reduceIte]
    rw [show p.coeff n = p.leadingCoeff from rfl,
      (minpoly.monic (Matrix.isIntegral Bℂ)).leadingCoeff, hφ1]
  have hg_mon : g.Monic := by
    have hdeg_eq : g.natDegree = n :=
      le_antisymm hg_deg (Polynomial.le_natDegree_of_ne_zero (by rw [hg_lead]; exact one_ne_zero))
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hdeg_eq, hg_lead]
  have hg_ann : aeval Bℚ g = 0 := by
    ext i l
    have hC_eval : (aeval Bℂ p) i l = ∑ j ∈ Finset.range (n + 1), (Bℚ ^ j) i l • p.coeff j := by
      conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
      rw [map_sum, Matrix.sum_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpow_ij : (Bℂ ^ j) i l = ((Bℚ ^ j) i l : ℂ) := by rw [← hmap_B, ← map_pow]; simp
      rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
        Matrix.one_mul, Matrix.smul_apply, smul_eq_mul, hpow_ij, Algebra.smul_def, mul_comm]; rfl
    have hQ_eval : (aeval Bℚ g) i l =
        ∑ j ∈ Finset.range (n + 1), φ (p.coeff j) * (Bℚ ^ j) i l := by
      dsimp [g]; rw [map_sum, Matrix.sum_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
        Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
    have hφ0 : φ ((aeval Bℂ p) i l) = 0 := by rw [minpoly.aeval ℂ Bℂ, Matrix.zero_apply, map_zero]
    rw [hC_eval, map_sum] at hφ0; rw [hQ_eval, Matrix.zero_apply]
    simpa only [map_smul, smul_eq_mul, mul_comm] using hφ0
  have hdeg_le : ((minpoly ℚ Bℚ).map (algebraMap ℚ ℂ)).natDegree ≤ p.natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ Bℚ hg_ann) hg_mon.ne_zero).trans hg_deg
  have hmon1 : ((minpoly ℚ Bℚ).map (algebraMap ℚ ℂ)).Monic :=
    (minpoly.monic (Matrix.isIntegral Bℚ)).map _
  have hmon2 : p.Monic := minpoly.monic (Matrix.isIntegral Bℂ)
  rcases hdvd1 with ⟨q, hq⟩
  have hq_ne : q ≠ 0 := fun h0 ↦ hmon1.ne_zero (by rw [hq, h0, mul_zero])
  have hq_deg : q.natDegree = 0 := by
    have h := hmon2.natDegree_mul' hq_ne; rw [← hq] at h; omega
  have hq_mon : q.Monic := by
    have h := congrArg Polynomial.leadingCoeff hq
    rw [Polynomial.leadingCoeff_mul, hmon1.leadingCoeff, hmon2.leadingCoeff, one_mul] at h
    exact h.symm
  rw [hq, eq_one_of_monic_natDegree_zero hq_mon hq_deg, mul_one]

private lemma exists_monic_annihilator_rat (Bℚ : Matrix d d ℚ) (k : d → ℚ) :
    ∃ m : ℚ[X], m.Monic ∧ (aeval Bℚ m) *ᵥ k = 0 ∧
      ∀ f : ℚ[X], (aeval Bℚ f) *ᵥ k = 0 → m ∣ f := by
  let I : Ideal ℚ[X] :=
    { carrier := {f : ℚ[X] | (aeval Bℚ f) *ᵥ k = 0}
      add_mem' := fun {f g} hf hg ↦ by
        change (aeval Bℚ (f + g)) *ᵥ k = 0; rw [map_add, Matrix.add_mulVec, hf, hg, add_zero]
      zero_mem' := by change (aeval Bℚ 0) *ᵥ k = 0; simp
      smul_mem' := fun c {f} hf ↦ by
        change (aeval Bℚ (c * f)) *ᵥ k = 0
        rw [map_mul, ← Matrix.mulVec_mulVec, hf, Matrix.mulVec_zero] }
  have hI_ne : I ≠ ⊥ := fun hbot ↦ Bℚ.charpoly_monic.ne_zero (Ideal.mem_bot.mp (hbot ▸
    show Bℚ.charpoly ∈ I by change (aeval Bℚ Bℚ.charpoly) *ᵥ k = 0
                            rw [Matrix.aeval_self_charpoly Bℚ, Matrix.zero_mulVec]))
  let g : ℚ[X] := Submodule.IsPrincipal.generator I
  have hg_ne : g ≠ 0 := fun h0 ↦ hI_ne (by
    rw [← Ideal.span_singleton_generator I, show Submodule.IsPrincipal.generator I = 0 from h0,
      Ideal.span_singleton_zero])
  have hlc_ne : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
  let m : ℚ[X] := C g.leadingCoeff⁻¹ * g
  have hm_mon : m.Monic := by
    dsimp [m]; rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc_ne]
  refine ⟨m, hm_mon, I.smul_mem (C g.leadingCoeff⁻¹) (Submodule.IsPrincipal.generator_mem I),
    fun f hf ↦ ?_⟩
  have hmem : f ∈ Ideal.span {g} := by rwa [Ideal.span_singleton_generator I]
  rcases Ideal.mem_span_singleton.mp hmem with ⟨q, rfl⟩
  refine ⟨C g.leadingCoeff * q, ?_⟩
  dsimp [m]
  calc g * q = (C g.leadingCoeff⁻¹ * C g.leadingCoeff) * (g * q) := by
        rw [← map_mul, inv_mul_cancel₀ hlc_ne, map_one, one_mul]
    _ = C g.leadingCoeff⁻¹ * g * (C g.leadingCoeff * q) := by ring

private lemma aeval_prod_X_sub_C_mulVec_norm_le (Bℂ : Matrix d d ℂ)
    (s : Multiset ℂ) (hs : ∀ z ∈ s, ‖z‖ ≤ 1) (v : d → ℂ) :
    ‖(aeval Bℂ (s.map fun a ↦ X - C a).prod) *ᵥ v‖ ≤ (matOpC Bℂ + 1) ^ s.card * ‖v‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, ← Matrix.mulVec_mulVec,
      Multiset.card_cons, pow_succ']
    set w := (aeval Bℂ (s.map fun b ↦ X - C b).prod) *ᵥ v
    have hstep : ‖(aeval Bℂ (X - C a)) *ᵥ w‖ ≤ (matOpC Bℂ + 1) * ‖w‖ := by
      simp only [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec]
      calc ‖Bℂ *ᵥ w - a • w‖ ≤ ‖Bℂ *ᵥ w‖ + ‖a‖ * ‖w‖ := by rw [← norm_smul]; exact norm_sub_le _ _
        _ ≤ matOpC Bℂ * ‖w‖ + 1 * ‖w‖ := add_le_add (matOpC_mulVec_le Bℂ w)
            (mul_le_mul_of_nonneg_right (hs a (Multiset.mem_cons_self a s)) (norm_nonneg w))
        _ = (matOpC Bℂ + 1) * ‖w‖ := by ring
    exact hstep.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih fun z hz ↦ hs z (Multiset.mem_cons_of_mem hz))
        (by linarith [one_le_matOpC Bℂ]))

private lemma det_replace_last_col {t : ℕ} (S : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ)
    (c : Fin (t + 1) → ℂ) (hc : c (Fin.last t) = 1) :
    (Matrix.of fun a b : Fin (t + 1) ↦
      if b = Fin.last t then ∑ j : Fin (t + 1), c j * S a j else S a b).det = S.det := by
  let U : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ :=
    Matrix.of fun j b ↦ if b = Fin.last t then c j else if j = b then 1 else 0
  have hmul : (Matrix.of fun a b : Fin (t + 1) ↦
      if b = Fin.last t then ∑ j : Fin (t + 1), c j * S a j else S a b) = S * U := by
    ext a b; rw [Matrix.of_apply, Matrix.mul_apply]
    by_cases hb : b = Fin.last t
    · subst hb; simp only [↓reduceIte, U, Matrix.of_apply]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    · simp only [hb, ↓reduceIte, U, Matrix.of_apply]
      rw [Finset.sum_eq_single b (fun j _ hjb ↦ by simp [hjb]) (by simp)]; simp
  have htri : U.BlockTriangular id := fun i j hij ↦ by
    have hne : j ≠ Fin.last t := fun h ↦ not_lt.mpr (Fin.le_last i) (h ▸ hij)
    simp [U, hne, ne_of_gt (show j < i from hij)]
  have hUdet : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_eq_one fun i _ ↦ ?_; dsimp [U]; split_ifs with h <;> simp_all
  rw [hmul, Matrix.det_mul, hUdet, mul_one]

private lemma norm_det_le_of_col_bounds {t N : ℕ} (ht : t < N) {M K U : ℝ} (hM1 : 1 ≤ M)
    (hK : 0 ≤ K) (hU : 0 ≤ U) (S : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ)
    (hbd : ∀ b a : Fin (t + 1),
      ‖S a b‖ ≤ if b = Fin.last t then (M + 1) ^ t * U else M ^ (b : ℕ) * K) :
    ‖S.det‖ ≤ ((N + 1).factorial : ℝ) * M ^ (N * N) * (M + 1) ^ N * K ^ t * U := by
  rw [Matrix.det_apply]
  have hperm (σ : Equiv.Perm (Fin (t + 1))) :
      ‖Equiv.Perm.sign σ • ∏ a : Fin (t + 1), S (σ a) a‖ ≤
        M ^ (N * N) * (M + 1) ^ N * K ^ t * U := by
    rw [show ‖Equiv.Perm.sign σ • ∏ a : Fin (t + 1), S (σ a) a‖ = ∏ a : Fin (t + 1), ‖S (σ a) a‖ by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, norm_prod]]
    have hprod_le : ∏ a : Fin (t + 1), ‖S (σ a) a‖ ≤
        ∏ b : Fin (t + 1), if b = Fin.last t then (M + 1) ^ t * U else M ^ (b : ℕ) * K := by
      gcongr with b _; exact hbd b (σ b)
    have hsplit : (∏ b : Fin (t + 1),
          if b = Fin.last t then (M + 1) ^ t * U else M ^ (b : ℕ) * K) =
        ((M + 1) ^ t * U) * (M ^ (∑ b : Fin t, (b : ℕ)) * K ^ t) := by
      rw [Fin.prod_univ_castSucc, mul_comm]; simp only [↓reduceIte]; congr 1
      rw [show (∏ b : Fin t, if b.castSucc = Fin.last t then (M + 1) ^ t * U
            else M ^ (b.castSucc : ℕ) * K) = ∏ b : Fin t, (M ^ (b : ℕ) * K) from
          Finset.prod_congr rfl fun b _ ↦ by
            simp only [Fin.castSucc_ne_last, ↓reduceIte, Fin.val_castSucc],
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have hsum_le : ∑ b : Fin t, (b : ℕ) ≤ N * N :=
      calc ∑ b : Fin t, (b : ℕ) ≤ ∑ _b : Fin t, N :=
            Finset.sum_le_sum fun b _ ↦ (b.isLt.trans ht).le
        _ = t * N := by simp
        _ ≤ N * N := Nat.mul_le_mul_right N ht.le
    refine hprod_le.trans ?_; rw [hsplit]
    have hM_le : M ^ (∑ b : Fin t, (b : ℕ)) ≤ M ^ (N * N) := pow_le_pow_right₀ hM1 hsum_le
    have hM1_le : (M + 1) ^ t ≤ (M + 1) ^ N := pow_le_pow_right₀ (by linarith) ht.le
    calc ((M + 1) ^ t * U) * (M ^ (∑ b : Fin t, (b : ℕ)) * K ^ t)
          = M ^ (∑ b : Fin t, (b : ℕ)) * (M + 1) ^ t * K ^ t * U := by ring
      _ ≤ M ^ (N * N) * (M + 1) ^ N * K ^ t * U := by gcongr
  have hfac_le : ((t + 1).factorial : ℝ) ≤ ((N + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  calc ‖∑ σ : Equiv.Perm (Fin (t + 1)), Equiv.Perm.sign σ • ∏ a : Fin (t + 1), S (σ a) a‖
      ≤ ∑ σ : Equiv.Perm (Fin (t + 1)),
          ‖Equiv.Perm.sign σ • ∏ a : Fin (t + 1), S (σ a) a‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin (t + 1)), M ^ (N * N) * (M + 1) ^ N * K ^ t * U :=
          Finset.sum_le_sum fun σ _ ↦ hperm σ
    _ = ((t + 1).factorial : ℝ) * (M ^ (N * N) * (M + 1) ^ N * K ^ t * U) := by
          simp [Fintype.card_perm, Fintype.card_fin]
    _ ≤ ((N + 1).factorial : ℝ) * (M ^ (N * N) * (M + 1) ^ N * K ^ t * U) :=
          mul_le_mul_of_nonneg_right hfac_le (by positivity)
    _ = ((N + 1).factorial : ℝ) * M ^ (N * N) * (M + 1) ^ N * K ^ t * U := by ring

private lemma linearIndependent_pow_mulVec_of_lt_annihilator (Bℚ : Matrix d d ℚ) (kℚ : d → ℚ)
    {mk : ℚ[X]} (hmk_min : ∀ f : ℚ[X], (aeval Bℚ f) *ᵥ kℚ = 0 → mk ∣ f)
    {t : ℕ} (ht : t < mk.natDegree) :
    LinearIndependent ℚ (fun j : Fin (t + 1) ↦
      (Matrix.of fun i (l : Fin (t + 1)) ↦ ((Bℚ ^ (l : ℕ)) *ᵥ kℚ) i)ᵀ j) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  let f : ℚ[X] := ∑ j : Fin (t + 1), C (c j) * X ^ (j : ℕ)
  have hf_coeff (m : ℕ) : f.coeff m = ∑ j : Fin (t + 1), (C (c j) * X ^ (j : ℕ)).coeff m := by
    simpa only [f, Polynomial.lcoeff_apply] using
      map_sum (Polynomial.lcoeff ℚ m) (fun j : Fin (t + 1) ↦ C (c j) * X ^ (j : ℕ)) Finset.univ
  have hf_ann : (aeval Bℚ f) *ᵥ kℚ = 0 := by
    dsimp [f]; rw [map_sum, Matrix.sum_mulVec]
    convert hc using 1; ext i; simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
  have hf0 : f = 0 := by
    by_contra hne
    have hdeg_f : f.natDegree ≤ t := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
      rw [hf_coeff]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (fun h ↦ by omega), mul_zero]
    have hle := Polynomial.natDegree_le_of_dvd (hmk_min f hf_ann) hne; omega
  intro j
  have hcj : f.coeff (j : ℕ) = c j := by
    rw [hf_coeff, Finset.sum_eq_single j]
    · simp
    · intro l _ hlj
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right (fun h ↦ absurd h.symm (Fin.val_ne_of_ne hlj)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [← hcj, hf0, Polynomial.coeff_zero]

private lemma katznelson_minor_bound (B : Matrix d d ℤ) {k : d → ℤ} {mkℂ : ℂ[X]}
    (hmkℂ_mon : mkℂ.Monic)
    (hmk_annℂ : (aeval (toComplexMatrix B) mkℂ) *ᵥ (fun i ↦ (k i : ℂ)) = 0)
    {t : ℕ} (ht_def : t = (csFactor mkℂ).natDegree) (ht_lt_card : t < Fintype.card d)
    (ι : Fin (t + 1) → d)
    (hSℤ_det : (Matrix.of fun a b : Fin (t + 1) ↦ ((B ^ (b : ℕ)) *ᵥ k) (ι a)).det ≠ 0) :
    (1 : ℝ) ≤ ((Fintype.card d + 1).factorial : ℝ) *
      matOpC (toComplexMatrix B) ^ (Fintype.card d * Fintype.card d) *
      (matOpC (toComplexMatrix B) + 1) ^ Fintype.card d * ‖(fun i : d ↦ (k i : ℂ))‖ ^ t *
      ‖uProj B (fun i : d ↦ (k i : ℂ))‖ := by
  set Bℂ := toComplexMatrix B; set kℂ : d → ℂ := fun i ↦ (k i : ℂ)
  let Sℤ : Matrix (Fin (t + 1)) (Fin (t + 1)) ℤ := Matrix.of fun a b ↦ ((B ^ (b : ℕ)) *ᵥ k) (ι a)
  let Sℂ : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ := Sℤ.map (Int.castRingHom ℂ)
  have hSℂ_det_ge1 : (1 : ℝ) ≤ ‖Sℂ.det‖ := by
    rw [show Sℂ.det = (Sℤ.det : ℂ) from ((Int.castRingHom ℂ).map_det Sℤ).symm, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hSℤ_det
  have hSℂ_entry (a b : Fin (t + 1)) : Sℂ a b = ((Bℂ ^ (b : ℕ)) *ᵥ kℂ) (ι a) := by
    have hpow : Bℂ ^ (b : ℕ) = (Int.castRingHom ℂ).mapMatrix (B ^ (b : ℕ)) :=
      (map_pow (Int.castRingHom ℂ).mapMatrix B (b : ℕ)).symm
    simp [Sℂ, Sℤ, kℂ, hpow, Matrix.mulVec, dotProduct]
  have hcs_ann_cs : (aeval Bℂ (csFactor mkℂ)) *ᵥ (csProj B kℂ) = 0 := by
    set z : d → ℂ := (aeval Bℂ (csFactor mkℂ)) *ᵥ (csProj B kℂ)
    have hz_u : (aeval Bℂ (uFactor mkℂ)) *ᵥ z = 0 := by
      dsimp [z]; rw [Matrix.mulVec_mulVec, ← map_mul, mul_comm, csFactor_mul_uFactor hmkℂ_mon,
        ← csProj_aeval_mulVec, hmk_annℂ, map_zero]
    obtain ⟨u, v, huv⟩ := isCoprime_csFactor_uFactor (minpoly ℂ Bℂ) mkℂ
    rw [← csMinpoly_def B] at huv
    have h1 : (aeval Bℂ (u * csMinpoly B + v * uFactor mkℂ)) *ᵥ z = z := by
      rw [huv, map_one, Matrix.one_mulVec]
    rw [map_add, map_mul, map_mul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec,
      (mem_csSubspace_iff B z).mp (aeval_mulVec_mem_csSubspace B _ (csProj_mem B kℂ)), hz_u,
      Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero] at h1
    exact h1.symm
  let S' : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ := Matrix.of fun a b ↦
    if b = Fin.last t then ∑ j : Fin (t + 1), (csFactor mkℂ).coeff (j : ℕ) * Sℂ a j else Sℂ a b
  have hS'_det : S'.det = Sℂ.det := det_replace_last_col Sℂ
    (fun j ↦ (csFactor mkℂ).coeff (j : ℕ))
    (by rw [Fin.val_last, ht_def]; exact (monic_csFactor mkℂ).coeff_natDegree)
  have hlast_eq (a : Fin (t + 1)) :
      ∑ j : Fin (t + 1), (csFactor mkℂ).coeff (j : ℕ) * Sℂ a j =
        ((aeval Bℂ (csFactor mkℂ)) *ᵥ (uProj B kℂ)) (ι a) := by
    have hpoly : csFactor mkℂ =
        ∑ j : Fin (t + 1), C ((csFactor mkℂ).coeff (j : ℕ)) * X ^ (j : ℕ) := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ C ((csFactor mkℂ).coeff j) * X ^ j) (t + 1), ht_def]
      exact (csFactor mkℂ).as_sum_range_C_mul_X_pow
    have h1 : ∑ j : Fin (t + 1), (csFactor mkℂ).coeff (j : ℕ) * Sℂ a j =
        ((aeval Bℂ (csFactor mkℂ)) *ᵥ kℂ) (ι a) := by
      conv_rhs => rw [hpoly]
      rw [map_sum, Matrix.sum_mulVec, Finset.sum_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hSℂ_entry, map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one,
        Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    rw [h1]; conv_lhs => rw [← csProj_add_uProj B kℂ]
    rw [Matrix.mulVec_add, hcs_ann_cs, zero_add]
  refine hSℂ_det_ge1.trans (hS'_det ▸ norm_det_le_of_col_bounds ht_lt_card (one_le_matOpC Bℂ)
    (norm_nonneg kℂ) (norm_nonneg _) S' fun b a ↦ ?_)
  dsimp [S']; split_ifs with hb
  · rw [hlast_eq a]
    have hcard : (mkℂ.roots.filter fun z ↦ ‖z‖ ≤ 1).card = t := by
      have h := (IsAlgClosed.splits (csFactor mkℂ)).natDegree_eq_card_roots
      rw [roots_csFactor] at h; rw [ht_def, h]
    exact (norm_le_pi_norm _ (ι a)).trans (by
      simpa only [csFactor_def, hcard] using aeval_prod_X_sub_C_mulVec_norm_le Bℂ
        (mkℂ.roots.filter fun z ↦ ‖z‖ ≤ 1) (fun z hz ↦ (Multiset.mem_filter.mp hz).2)
        (uProj B kℂ))
  · rw [hSℂ_entry a b]; exact (norm_le_pi_norm _ (ι a)).trans (matOpC_pow_mulVec_le Bℂ b kℂ)

/-- **Katznelson's Diophantine lemma.**
If `B: Matrix d d ℤ` has `B.det ≠ 0` and no root of unity as a complex eigenvalue, then with
`r = csDegree B`, there exists `cK > 0` such that
$$\|k_u\| \ge c_{\mathrm{K}} \|k\|^{-r}$$
for every nonzero integer vector $k \in \mathbb{Z}^d$. -/
theorem exists_katznelson_lower_bound {B : Matrix d d ℤ} (hdet : B.det ≠ 0)
    (hno : ∀ μ : ℂ, Polynomial.IsRoot (toComplexMatrix B).charpoly μ →
      ∀ m : ℕ, 0 < m → μ ^ m ≠ 1) :
    ∃ cK > 0, ∀ k : d → ℤ, k ≠ 0 →
      cK * ‖(fun i : d ↦ (k i : ℂ))‖ ^ (-(csDegree B : ℝ)) ≤
        ‖uProj B (fun i : d ↦ (k i : ℂ))‖ := by
  set Bℚ : Matrix d d ℚ := B.map (Int.castRingHom ℚ)
  set Bℂ : Matrix d d ℂ := toComplexMatrix B; set r := csDegree B
  have hM1 : 1 ≤ matOpC Bℂ := one_le_matOpC Bℂ
  let D : ℝ := ((Fintype.card d + 1).factorial : ℝ) *
      matOpC Bℂ ^ (Fintype.card d * Fintype.card d) * (matOpC Bℂ + 1) ^ Fintype.card d
  have hD_pos : 0 < D := by
    have : (0 : ℝ) < ((Fintype.card d + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    positivity
  refine ⟨D⁻¹, inv_pos.mpr hD_pos, fun k hk ↦ ?_⟩
  let kℚ : d → ℚ := fun i ↦ (k i : ℚ); let kℂ : d → ℂ := fun i ↦ (k i : ℂ)
  have hkℚ : kℚ ≠ 0 := fun h0 ↦ hk (funext fun i ↦ by
    have hi : (k i : ℚ) = 0 := congrFun h0 i; exact_mod_cast hi)
  have hkℂ_ge1 : 1 ≤ ‖kℂ‖ := by
    obtain ⟨i, hi⟩ : ∃ i : d, k i ≠ 0 := by by_contra h; push Not at h; exact hk (funext h)
    exact (show (1 : ℝ) ≤ ‖kℂ i‖ by
      dsimp [kℂ]; rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hi).trans
      (norm_le_pi_norm kℂ i)
  obtain ⟨mk, hmk_mon, hmk_ann, hmk_min⟩ := exists_monic_annihilator_rat Bℚ kℚ
  have hmk_deg_pos : 0 < mk.natDegree := by
    by_contra h0; push Not at h0
    rw [eq_one_of_monic_natDegree_zero hmk_mon (Nat.eq_zero_of_le_zero h0), map_one,
      Matrix.one_mulVec] at hmk_ann; exact hkℚ hmk_ann
  let mkℂ : ℂ[X] := mk.map (algebraMap ℚ ℂ); have hmkℂ_mon : mkℂ.Monic := hmk_mon.map _
  have hmkℂ_dvd_min : mkℂ ∣ minpoly ℂ Bℂ := by
    rw [← map_minpoly_rat_eq_minpoly_complex B]
    exact Polynomial.map_dvd (algebraMap ℚ ℂ)
      (hmk_min _ (by rw [minpoly.aeval ℚ Bℚ, Matrix.zero_mulVec]))
  have hmkℂ_dvd_char : mkℂ ∣ Bℂ.charpoly :=
    hmkℂ_dvd_min.trans (minpoly.dvd ℂ Bℂ (Matrix.aeval_self_charpoly Bℂ))
  set t : ℕ := (csFactor mkℂ).natDegree
  have ht_le_r : t ≤ r := Polynomial.natDegree_le_of_dvd
    (csFactor_dvd_csFactor_of_dvd (minpoly.monic (Matrix.isIntegral Bℂ)).ne_zero hmkℂ_dvd_min)
    (monic_csMinpoly B).ne_zero
  have hu_deg_pos : 0 < (uFactor mkℂ).natDegree :=
    uFactor_natDegree_pos_of_dvd_charpoly hdet hno hmk_mon hmk_deg_pos hmkℂ_dvd_char
  have ht_lt_mk : t < mk.natDegree := by
    have hsum : t + (uFactor mkℂ).natDegree = mkℂ.natDegree := by
      rw [← (monic_csFactor mkℂ).natDegree_mul (monic_uFactor mkℂ), csFactor_mul_uFactor hmkℂ_mon]
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective] at hsum; omega
  have ht_lt_card : t < Fintype.card d := by
    have h1 := Polynomial.natDegree_le_of_dvd hmkℂ_dvd_char Bℂ.charpoly_monic.ne_zero
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective,
      Matrix.charpoly_natDegree_eq_dim] at h1; omega
  let A : Matrix d (Fin (t + 1)) ℚ := Matrix.of fun i j ↦ ((Bℚ ^ (j : ℕ)) *ᵥ kℚ) i
  obtain ⟨ι, hι_det⟩ := exists_submatrix_det_ne_zero_of_linearIndependent A
    (linearIndependent_pow_mulVec_of_lt_annihilator Bℚ kℚ hmk_min ht_lt_mk)
  have hSℤ_det : (Matrix.of fun a b : Fin (t + 1) ↦ ((B ^ (b : ℕ)) *ᵥ k) (ι a)).det ≠ 0 :=
    fun h0 ↦ hι_det (by
      have heq : A.submatrix ι id = (Int.castRingHom ℚ).mapMatrix
          (Matrix.of fun a b : Fin (t + 1) ↦ ((B ^ (b : ℕ)) *ᵥ k) (ι a)) := by
        ext a b; have hpow : Bℚ ^ (b : ℕ) = (Int.castRingHom ℚ).mapMatrix (B ^ (b : ℕ)) :=
          (map_pow (Int.castRingHom ℚ).mapMatrix B (b : ℕ)).symm
        simp [A, kℚ, hpow, Matrix.mulVec, dotProduct]
      rw [heq, ← (Int.castRingHom ℚ).map_det _, h0, map_zero])
  have hmk_annℂ : (aeval Bℂ mkℂ) *ᵥ kℂ = 0 := by
    have hmap_B : (algebraMap ℚ ℂ).mapMatrix Bℚ = Bℂ := by
      ext i j; simp [Bℚ, Bℂ, toComplexMatrix_def]
    ext i; have hi : ((aeval Bℚ mk *ᵥ kℚ) i : ℂ) = 0 := by rw [congrFun hmk_ann i]; simp
    rw [← hmap_B, aeval_map_rat_complex]; simpa [Matrix.mulVec, dotProduct, kℚ, kℂ] using hi
  have h1_le : (1 : ℝ) ≤ D * ‖kℂ‖ ^ r * ‖uProj B kℂ‖ := by
    have hpow_le : ‖kℂ‖ ^ t ≤ ‖kℂ‖ ^ r := pow_le_pow_right₀ hkℂ_ge1 ht_le_r
    refine (katznelson_minor_bound B hmkℂ_mon hmk_annℂ rfl ht_lt_card ι hSℤ_det).trans ?_
    have := norm_nonneg (uProj B kℂ); gcongr
  have hkℂ_pos : 0 < ‖kℂ‖ := lt_of_lt_of_le zero_lt_one hkℂ_ge1
  have hmul_pos : 0 < D * ‖kℂ‖ ^ r := by positivity
  rw [Real.rpow_neg hkℂ_pos.le, Real.rpow_natCast]
  calc D⁻¹ * (‖kℂ‖ ^ r)⁻¹ = (D * ‖kℂ‖ ^ r)⁻¹ := (mul_inv _ _).symm
    _ ≤ (D * ‖kℂ‖ ^ r)⁻¹ * (D * ‖kℂ‖ ^ r * ‖uProj B kℂ‖) :=
        le_mul_of_one_le_right (inv_nonneg.mpr hmul_pos.le) h1_le
    _ = ‖uProj B kℂ‖ := by field_simp [hmul_pos.ne']

end KatznelsonLemma
end UnitAddTorus
