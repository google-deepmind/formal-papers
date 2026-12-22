module

public import PaperLib.Analysis.Toeplitz.Distribution
public import PaperLib.Analysis.Toeplitz.Matrix
public import PaperLib.Analysis.Toeplitz.TorusFourier

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Symmetry, Hermiticity, and Positive Definiteness of Multilevel Toeplitz Matrices

This module proves the structural characterizations of `Matrix.multilevelToeplitz`:
complex-symmetry (and real-symmetry) for even symbols, the exact almost-everywhere real-valuedness
iff characterization of Hermiticity for $f \in L^1([-\pi, \pi]^k)$, eventual non-Hermiticity when
`f` is not real-valued almost everywhere, and Hermitian positive definiteness for nonnegative
symbols that are not almost everywhere zero.

## Main declarations

* `Matrix.isSymm_multilevelToeplitz_of_even`: even symbols yield `IsSymm` Toeplitz matrices.
* `Matrix.multilevelToeplitz_im_eq_zero_of_real_even`: real-valued even symbols yield real
  symmetric Toeplitz matrices.
* `Matrix.isHermitian_multilevelToeplitz_iff_ae_real`: `∀ n, (T_n(f)).IsHermitian` iff `f` is
  real-valued a.e. on `symmPiBox k`.
* `Matrix.eventually_not_isHermitian_multilevelToeplitz_of_not_ae_real`: non-a.e.-real symbols
  yield non-Hermitian `T_n(f)` for all sufficiently large `n`.
* `Matrix.posDef_multilevelToeplitz_of_nonneg` and
  `Matrix.posDef_multilevelToeplitz_of_nonneg_of_not_ae_zero`: Hermitian positive definiteness of
  `T_n(f)` for nonnegative $L^1$ symbols with positive integral / non-a.e.-zero real part.

## References

* Paola Ferrari, Isabella Furci, Stefano Serra-Capizzano, *Multilevel symmetrized Toeplitz
  structures and spectral distribution results for the related matrix-sequences*,
  arXiv:2011.10835 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal Matrix

namespace Matrix

section SymmetryAndPositivity

/-- An even symbol on `MeasureTheory.symmPiBox k` generates a complex-symmetric multilevel Toeplitz
matrix `T_n(f)ᵀ = T_n(f)`. -/
theorem isSymm_multilevelToeplitz_of_even {k : ℕ} (n : Fin k → ℕ) {f : (Fin k → ℝ) → ℂ}
    (heven : ∀ θ ∈ symmPiBox k, f (-θ) = f θ) :
    (multilevelToeplitz n f).IsSymm := by
  have hcoeff (j : Fin k → ℤ) : torusFourierCoeff f (-j) = torusFourierCoeff f j := by
    rw [torusFourierCoeff_def, torusFourierCoeff_def]
    congr 1
    let g₁ : (Fin k → ℝ) → ℂ := fun θ ↦
      f θ * Complex.exp (-Complex.I * ∑ i : Fin k, ((-j) i : ℂ) * θ i)
    let g₂ : (Fin k → ℝ) → ℂ := fun θ ↦
      f θ * Complex.exp (-Complex.I * ∑ i : Fin k, (j i : ℂ) * θ i)
    have hind : (fun θ ↦ (symmPiBox k).indicator g₁ (-θ)) = (symmPiBox k).indicator g₂ := by
      ext θ
      have hmem : -θ ∈ symmPiBox k ↔ θ ∈ symmPiBox k := by
        simp only [mem_symmPiBox_iff, Pi.neg_apply]; exact forall_congr' fun _ ↦ by
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      by_cases hθ : θ ∈ symmPiBox k
      · rw [Set.indicator_of_mem (hmem.mpr hθ), Set.indicator_of_mem hθ]
        dsimp only [g₁, g₂]; rw [heven θ hθ]; congr 2
        simp only [Pi.neg_apply, Int.cast_neg, Complex.ofReal_neg, neg_mul, mul_neg, neg_neg]
      · rw [Set.indicator_of_notMem (mt hmem.mp hθ), Set.indicator_of_notMem hθ]
    calc ∫ θ in symmPiBox k, g₁ θ
        = ∫ θ, (symmPiBox k).indicator g₁ θ :=
          (integral_indicator (measurableSet_symmPiBox k)).symm
      _ = ∫ θ, (symmPiBox k).indicator g₁ (-θ) := (integral_neg_eq_self _ volume).symm
      _ = ∫ θ, (symmPiBox k).indicator g₂ θ := by rw [hind]
      _ = ∫ θ in symmPiBox k, g₂ θ := integral_indicator (measurableSet_symmPiBox k)
  ext x y
  obtain ⟨a, rfl⟩ := (multiIdxEquivFin n).surjective x
  obtain ⟨b, rfl⟩ := (multiIdxEquivFin n).surjective y
  rw [transpose_apply, multilevelToeplitz_apply_multiIdxEquivFin,
    multilevelToeplitz_apply_multiIdxEquivFin]
  have hneg : (fun i : Fin k ↦ ((b i).val : ℤ) - ((a i).val : ℤ)) =
      -(fun i : Fin k ↦ ((a i).val : ℤ) - ((b i).val : ℤ)) := by ext i; simp
  rw [hneg, hcoeff]

/-- If `f` is real-valued and even on `MeasureTheory.symmPiBox k`, then every entry of
`Matrix.multilevelToeplitz n f` is real (and the matrix is real symmetric). -/
theorem multilevelToeplitz_im_eq_zero_of_real_even {k : ℕ} (n : Fin k → ℕ)
    {f : (Fin k → ℝ) → ℂ} (hf_real : ∀ θ ∈ symmPiBox k, (f θ).im = 0)
    (hf_even : ∀ θ ∈ symmPiBox k, f (-θ) = f θ) (x y : Fin (∏ i, n i)) :
    (multilevelToeplitz n f x y).im = 0 := by
  have hHerm := (isHermitian_multilevelToeplitz_of_real n hf_real).apply y x
  have hSymm := congrFun (congrFun (isSymm_multilevelToeplitz_of_even n hf_even).eq y) x
  rw [transpose_apply] at hSymm
  have hconj : star (multilevelToeplitz n f x y) = multilevelToeplitz n f x y := by
    simpa [hSymm] using hHerm
  exact Complex.conj_eq_iff_im.mp hconj

/-- **Hermiticity characterization of multilevel Toeplitz matrices**: for `f ∈ L¹([-π, π]^k)`,
`T_n(f)` is Hermitian for all `n` if and only if `f` is real-valued almost everywhere on
`MeasureTheory.symmPiBox k`. -/
theorem isHermitian_multilevelToeplitz_iff_ae_real {k : ℕ} {f : (Fin k → ℝ) → ℂ}
    (hf : IntegrableOn f (symmPiBox k) volume) :
    (∀ n : Fin k → ℕ, (multilevelToeplitz n f).IsHermitian) ↔
      ∀ᵐ θ ∂(volume.restrict (symmPiBox k)), (f θ).im = 0 := by
  have hstar_coeff (g : (Fin k → ℝ) → ℂ) (j : Fin k → ℤ) :
      star (torusFourierCoeff g j) = torusFourierCoeff (fun θ ↦ star (g θ)) (-j) := by
    rw [torusFourierCoeff_def, torusFourierCoeff_def, Complex.star_def, map_mul,
      show starRingEnd ℂ (((2 * Real.pi) ^ k : ℂ)⁻¹) = ((2 * Real.pi) ^ k : ℂ)⁻¹ by
        simp [Complex.conj_ofReal, map_ofNat], ← integral_conj]
    congr 1
    refine setIntegral_congr_fun (measurableSet_symmPiBox k) fun θ _ ↦ ?_
    rw [map_mul]; congr 1
    rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, map_neg, Complex.conj_I, neg_neg, map_sum, Complex.conj_ofReal,
      map_intCast, Pi.neg_apply, Int.cast_neg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  constructor
  · intro hHerm
    have hcoeff_neg : ∀ j : Fin k → ℤ,
        torusFourierCoeff (fun θ ↦ star (f θ)) (-j) = torusFourierCoeff f (-j) := by
      intro j
      let n : Fin k → ℕ := fun i ↦ (j i).natAbs + 1
      let a : ∀ i : Fin k, Fin (n i) := fun i ↦
        if 0 ≤ j i then ⟨(j i).natAbs, by dsimp only [n]; omega⟩
        else ⟨0, by dsimp only [n]; omega⟩
      let b : ∀ i : Fin k, Fin (n i) := fun i ↦
        if 0 ≤ j i then ⟨0, by dsimp only [n]; omega⟩
        else ⟨(j i).natAbs, by dsimp only [n]; omega⟩
      have hdiff : (fun i : Fin k ↦ ((a i).val : ℤ) - ((b i).val : ℤ)) = j := by
        ext i; dsimp only [a, b]; split_ifs with hi
        · simp [Int.natAbs_of_nonneg hi]
        · have hneg : ((j i).natAbs : ℤ) = -(j i) := by
            rw [Int.natCast_natAbs, abs_of_neg (not_le.mp hi)]
          simp [hneg]
      have hneg_diff : (fun i : Fin k ↦ ((b i).val : ℤ) - ((a i).val : ℤ)) = -j := by
        ext i; simp only [Pi.neg_apply, ← congrFun hdiff i]; ring
      have he := congrFun (congrFun (hHerm n).eq (multiIdxEquivFin n b)) (multiIdxEquivFin n a)
      rw [conjTranspose_apply, multilevelToeplitz_apply_multiIdxEquivFin,
        multilevelToeplitz_apply_multiIdxEquivFin, hdiff, hneg_diff, hstar_coeff f j] at he
      exact he
    have hcoeff_eq : ∀ j : Fin k → ℤ,
        torusFourierCoeff (fun θ ↦ star (f θ)) j = torusFourierCoeff f j := by
      intro j
      simpa using hcoeff_neg (-j)
    have hf_star : IntegrableOn (fun θ ↦ star (f θ)) (symmPiBox k) volume :=
      Complex.conjCLE.toContinuousLinearMap.integrableOn_comp hf
    have hae := ae_eq_of_forall_torusFourierCoeff_eq hf_star hf hcoeff_eq
    filter_upwards [hae] with θ hθ
    have him : -(f θ).im = (f θ).im := by
      simpa [Complex.star_def] using congrArg Complex.im hθ
    linarith
  · intro hae n
    ext x y
    obtain ⟨a, rfl⟩ := (multiIdxEquivFin n).surjective x
    obtain ⟨b, rfl⟩ := (multiIdxEquivFin n).surjective y
    rw [conjTranspose_apply, multilevelToeplitz_apply_multiIdxEquivFin,
      multilevelToeplitz_apply_multiIdxEquivFin, hstar_coeff f]
    rw [show -(fun i ↦ ((b i).val : ℤ) - ((a i).val : ℤ)) =
        fun i ↦ ((a i).val : ℤ) - ((b i).val : ℤ) by ext i; simp]
    refine torusFourierCoeff_congr_ae ?_ _
    filter_upwards [hae] with θ hθ
    exact Complex.conj_eq_iff_im.mpr hθ

/-- If `f ∈ L¹([-π, π]^k)` is not real-valued almost everywhere on `MeasureTheory.symmPiBox k`,
then `Matrix.multilevelToeplitz n f` is non-Hermitian for all sufficiently large `n` along
`Filter.multiIndexAtTop k`. -/
theorem eventually_not_isHermitian_multilevelToeplitz_of_not_ae_real {k : ℕ}
    {f : (Fin k → ℝ) → ℂ} (hf : IntegrableOn f (symmPiBox k) volume)
    (hnot : ¬ ∀ᵐ θ ∂(volume.restrict (symmPiBox k)), (f θ).im = 0) :
    ∀ᶠ n in multiIndexAtTop k, ¬ (multilevelToeplitz n f).IsHermitian := by
  have hex : ∃ n₀ : Fin k → ℕ, ¬ (multilevelToeplitz n₀ f).IsHermitian := by
    by_contra hforall
    push Not at hforall
    exact hnot ((isHermitian_multilevelToeplitz_iff_ae_real hf).mp hforall)
  obtain ⟨n₀, hn₀⟩ := hex
  have hne : ∃ a b : ∀ i : Fin k, Fin (n₀ i),
      star (torusFourierCoeff f (fun i ↦ ((b i).val : ℤ) - ((a i).val : ℤ))) ≠
        torusFourierCoeff f (fun i ↦ ((a i).val : ℤ) - ((b i).val : ℤ)) := by
    by_contra hall
    push Not at hall
    apply hn₀; ext x y
    obtain ⟨a, rfl⟩ := (multiIdxEquivFin n₀).surjective x
    obtain ⟨b, rfl⟩ := (multiIdxEquivFin n₀).surjective y
    rw [conjTranspose_apply, multilevelToeplitz_apply_multiIdxEquivFin,
      multilevelToeplitz_apply_multiIdxEquivFin]
    exact hall a b
  obtain ⟨a₀, b₀, hdiff0⟩ := hne
  let N : ℕ := Finset.univ.sup n₀
  refine eventually_multiIndexAtTop_iff.mpr ⟨N, fun n hn heq ↦ ?_⟩
  have hle (i : Fin k) : n₀ i ≤ n i := (Finset.le_sup (f := n₀) (Finset.mem_univ i)).trans (hn i)
  let a : ∀ i : Fin k, Fin (n i) := fun i ↦ Fin.castLE (hle i) (a₀ i)
  let b : ∀ i : Fin k, Fin (n i) := fun i ↦ Fin.castLE (hle i) (b₀ i)
  have hentry := congrFun (congrFun heq.eq (multiIdxEquivFin n a)) (multiIdxEquivFin n b)
  rw [conjTranspose_apply, multilevelToeplitz_apply_multiIdxEquivFin,
    multilevelToeplitz_apply_multiIdxEquivFin] at hentry
  exact hdiff0 (by simpa [a, b] using hentry)

private lemma measure_zero_trigPolyFin_symmPiBox :
    ∀ (k : ℕ) (n : Fin k → ℕ) (c : (∀ i : Fin k, Fin (n i)) → ℂ), c ≠ 0 →
      volume ({θ ∈ symmPiBox k |
        ∑ a : ∀ i : Fin k, Fin (n i),
          c a * Complex.exp (-Complex.I * ∑ i : Fin k, ((a i).val : ℂ) * θ i) = 0}) = 0
  | 0, n, c, hc => by
    let z0 : ∀ i : Fin 0, Fin (n i) := default
    have hc0 : c z0 ≠ 0 := fun h0 ↦ hc (funext fun a ↦ Subsingleton.elim a z0 ▸ h0)
    have hemp : {θ ∈ symmPiBox 0 |
        ∑ a : ∀ i : Fin 0, Fin (n i),
          c a * Complex.exp (-Complex.I * ∑ i : Fin 0, ((a i).val : ℂ) * θ i) = 0} = ∅ := by
      ext θ
      simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro _
      rw [Fintype.sum_unique]
      simpa [z0] using hc0
    rw [hemp, measure_empty]
  | k + 1, n, c, hc => by
    have hne_exists : ∃ m₀ : Fin (n 0), (fun a' : ∀ j : Fin k, Fin (n j.succ) ↦
        c (Fin.cons m₀ a')) ≠ 0 := by
      by_contra hzero
      push Not at hzero
      apply hc; ext a
      rw [show a = Fin.cons (a 0) (fun j ↦ a j.succ) by
        ext i; cases i using Fin.cases <;> rfl]
      exact congrFun (hzero (a 0)) _
    obtain ⟨m₀, hm₀⟩ := hne_exists
    let n' : Fin k → ℕ := fun j ↦ n j.succ
    let c' : Fin (n 0) → (∀ j : Fin k, Fin (n' j)) → ℂ := fun m a' ↦ c (Fin.cons m a')
    let Q' : Fin (n 0) → (Fin k → ℝ) → ℂ := fun m θ' ↦
      ∑ a' : ∀ j : Fin k, Fin (n' j),
        c' m a' * Complex.exp (-Complex.I * ∑ j : Fin k, ((a' j).val : ℂ) * θ' j)
    let P : (Fin (k + 1) → ℝ) → ℂ := fun θ ↦
      ∑ a : ∀ i : Fin (k + 1), Fin (n i),
        c a * Complex.exp (-Complex.I * ∑ i : Fin (k + 1), ((a i).val : ℂ) * θ i)
    have hsplit (t : ℝ) (θ' : Fin k → ℝ) :
        P (Fin.cons t θ') = ∑ m : Fin (n 0), Q' m θ' * Complex.exp (-Complex.I * t) ^ m.val := by
      let eCons : Fin (n 0) × (∀ j : Fin k, Fin (n' j)) ≃ ∀ i : Fin (k + 1), Fin (n i) :=
        { toFun := fun p ↦ Fin.cons p.1 p.2
          invFun := fun a ↦ (a 0, fun j ↦ a j.succ)
          left_inv := fun _ ↦ by ext <;> rfl
          right_inv := fun _ ↦ by ext i; cases i using Fin.cases <;> rfl }
      dsimp only [P]
      rw [← eCons.sum_comp, Fintype.sum_prod_type]
      simp_rw [Q', Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
      dsimp only [eCons, Equiv.coe_fn_mk, c']
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [mul_assoc, ← exp_natCast_mul, ← Complex.exp_add]
      congr 2; ring
    let e0 : (Fin (k + 1) → ℝ) ≃ᵐ ℝ × (Fin k → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0
    have hmp : MeasurePreserving e0 volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
    have he0_symm (p : ℝ × (Fin k → ℝ)) : e0.symm p = Fin.cons p.1 p.2 := by
      ext i; cases i using Fin.cases <;> rfl
    let S : Set (Fin (k + 1) → ℝ) := {θ ∈ symmPiBox (k + 1) | P θ = 0}
    let S_prod : Set (ℝ × (Fin k → ℝ)) := e0 '' S
    have hS_meas : MeasurableSet S := by
      refine (measurableSet_symmPiBox (k + 1)).inter (measurableSet_eq_fun ?_ measurable_const)
      refine Finset.measurable_sum Finset.univ fun a _ ↦ measurable_const.mul ?_
      refine Complex.continuous_exp.measurable.comp (measurable_const.mul ?_)
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply i))
    have hS_prod_meas : MeasurableSet S_prod :=
      e0.measurableEmbedding.measurableSet_image.mpr hS_meas
    have hS_vol : volume S = (volume.prod volume) S_prod := by
      rw [← hmp.map_eq, MeasurableEquiv.map_apply, e0.preimage_image S]
    have hih : volume {θ' ∈ symmPiBox k | Q' m₀ θ' = 0} = 0 :=
      measure_zero_trigPolyFin_symmPiBox k n' (c' m₀) hm₀
    have hS_prod_eq : S_prod = {p : ℝ × (Fin k → ℝ) |
        p.1 ∈ Set.Icc (-Real.pi) Real.pi ∧ p.2 ∈ symmPiBox k ∧ P (Fin.cons p.1 p.2) = 0} := by
      ext ⟨t, θ'⟩
      constructor
      · rintro ⟨x, hx, hxe⟩
        have hxs : x = Fin.cons t θ' := by
          rw [← he0_symm (t, θ'), ← hxe, e0.symm_apply_apply]
        rw [hxs] at hx
        have hmem := mem_symmPiBox_iff.mp hx.1
        refine ⟨hmem 0, mem_symmPiBox_iff.mpr fun i ↦ by simpa using hmem i.succ, hx.2⟩
      · rintro ⟨ht, hθ', hP⟩
        refine ⟨Fin.cons t θ', ⟨mem_symmPiBox_iff.mpr ?_, hP⟩, ?_⟩
        · intro i; cases i using Fin.cases with
          | zero => exact ht
          | succ j => exact (mem_symmPiBox_iff.mp hθ') j
        · rw [← he0_symm (t, θ'), e0.apply_symm_apply]
    have hfiber_null (θ' : Fin k → ℝ) (hθ' : Q' m₀ θ' ≠ 0) :
        volume {t : ℝ | (t, θ') ∈ S_prod} = 0 := by
      let R : Polynomial ℂ :=
        ∑ m : Fin (n 0), Polynomial.C (Q' m θ') * Polynomial.X ^ m.val
      have hR_ne : R ≠ 0 := by
        intro hR0
        have hcoeff : R.coeff m₀.val = Q' m₀ θ' := by
          dsimp only [R]
          rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single m₀]
          · simp
          · intro m _ hm
            have hne : m.val ≠ m₀.val := fun heq ↦ hm (Fin.ext heq)
            rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hne.symm]
          · intro hmem; exact absurd (Finset.mem_univ m₀) hmem
        rw [hR0, Polynomial.coeff_zero] at hcoeff
        exact hθ' hcoeff.symm
      have hsub : {t : ℝ | (t, θ') ∈ S_prod} ⊆
          {-Real.pi} ∪ {t ∈ Set.Ioc (-Real.pi) Real.pi |
            Complex.exp (-Complex.I * t) ∈ (R.roots.toFinset : Set ℂ)} := by
        intro t ht
        rw [hS_prod_eq] at ht
        rcases eq_or_lt_of_le ht.1.1 with rfl | hgt
        · exact Set.mem_union_left _ (Set.mem_singleton _)
        · refine Set.mem_union_right _ ⟨⟨hgt, ht.1.2⟩, ?_⟩
          rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hR_ne,
            Polynomial.IsRoot.def]
          have heval : R.eval (Complex.exp (-Complex.I * t)) =
              ∑ m : Fin (n 0), Q' m θ' * Complex.exp (-Complex.I * t) ^ m.val := by
            dsimp only [R]
            rw [← Polynomial.coe_evalRingHom, map_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            simp
          rw [heval, ← hsplit t θ']
          exact ht.2.2
      have hinj : Set.InjOn (fun t : ℝ ↦ Complex.exp (-Complex.I * t))
          (Set.Ioc (-Real.pi) Real.pi) := by
        intro t₁ ht₁ t₂ ht₂ heq
        obtain ⟨q, hq⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
        have him : -(t₁ : ℝ) = -(t₂ : ℝ) + (q : ℝ) * (2 * Real.pi) := by
          have := congrArg Complex.im hq
          simpa [Complex.mul_im, Complex.I_im, Complex.I_re] using this
        have hdiff : t₂ - t₁ = (q : ℝ) * (2 * Real.pi) := by linarith
        have hlt1 : -(2 * Real.pi) < t₂ - t₁ := by linarith [ht₁.2, ht₂.1]
        have hlt2 : t₂ - t₁ < 2 * Real.pi := by linarith [ht₁.1, ht₂.2]
        have hq0 : q = 0 := by
          by_contra hqne
          rcases Int.lt_or_gt_of_ne hqne with hql | hqg
          · have hqm : (q : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hql
            nlinarith [Real.two_pi_pos]
          · have hqm : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqg
            nlinarith [Real.two_pi_pos]
        simp only [hq0, Int.cast_zero, zero_mul] at hdiff; linarith
      have hfin : Set.Finite {t ∈ Set.Ioc (-Real.pi) Real.pi |
          Complex.exp (-Complex.I * t) ∈ (R.roots.toFinset : Set ℂ)} :=
        Set.Finite.of_injOn (fun _ ht ↦ ht.2) (hinj.mono fun _ ht ↦ ht.1)
          R.roots.toFinset.finite_toSet
      exact measure_mono_null hsub (measure_union_null (measure_singleton _)
        (hfin.countable.measure_zero volume))
    rw [hS_vol, Measure.prod_apply_symm hS_prod_meas]
    have hae_null : ∀ᵐ θ' ∂volume, volume {t : ℝ | (t, θ') ∈ S_prod} = 0 := by
      have hZ_null : volume {θ' : Fin k → ℝ | θ' ∈ symmPiBox k ∧ Q' m₀ θ' = 0} = 0 := hih
      rw [ae_iff]
      refine measure_mono_null (fun θ' hθ' ↦ ?_) hZ_null
      by_contra hbad
      rw [Set.mem_ofPred_eq, not_and] at hbad
      by_cases hmem : θ' ∈ symmPiBox k
      · exact hθ' (hfiber_null θ' (hbad hmem))
      · have hemp : {t : ℝ | (t, θ') ∈ S_prod} = ∅ := by
          ext t
          simp only [Set.mem_ofPred_eq, hS_prod_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro _ hmem' _
          exact hmem hmem'
        exact hθ' (by simp [hemp])
    exact lintegral_eq_zero_iff' (measurable_measure_prodMk_right hS_prod_meas).aemeasurable |>.mpr
      hae_null

private noncomputable def evalTrigPolyFin {k : ℕ} (n : Fin k → ℕ)
    (c : (∀ i : Fin k, Fin (n i)) → ℂ) (θ : Fin k → ℝ) : ℂ :=
  ∑ a : ∀ i : Fin k, Fin (n i),
    c a * Complex.exp (Complex.I * ∑ i : Fin k, ((a i).val : ℂ) * θ i)

private lemma continuous_evalTrigPolyFin {k : ℕ} (n : Fin k → ℕ)
    (c : (∀ i : Fin k, Fin (n i)) → ℂ) : Continuous (evalTrigPolyFin n c) :=
  continuous_finsetSum Finset.univ fun _ _ ↦ continuous_const.mul <|
    Complex.continuous_exp.comp <| continuous_const.mul <|
      continuous_finsetSum Finset.univ fun i _ ↦
        continuous_const.mul (Complex.continuous_ofReal.comp (@continuous_apply (Fin k) _ _ i))

private lemma norm_evalTrigPolyFin_sq_le {k : ℕ} (n : Fin k → ℕ)
    (c : (∀ i : Fin k, Fin (n i)) → ℂ) (θ : Fin k → ℝ) :
    ‖evalTrigPolyFin n c θ‖ ^ 2 ≤ (∑ a : ∀ i : Fin k, Fin (n i), ‖c a‖) ^ 2 := by
  have hnorm : ‖evalTrigPolyFin n c θ‖ ≤ ∑ a, ‖c a‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    have harg : Complex.I * ∑ i : Fin k, ((a i).val : ℂ) * θ i =
        (((∑ i : Fin k, ((a i).val : ℝ) * θ i) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

private lemma quadForm_multilevelToeplitz_eq_integral {k : ℕ} (n : Fin k → ℕ)
    {f : (Fin k → ℝ) → ℂ} (hf : IntegrableOn f (symmPiBox k) volume)
    (v : Fin (∏ i, n i) → ℂ) :
    star v ⬝ᵥ (multilevelToeplitz n f *ᵥ v) =
      ((2 * Real.pi) ^ k : ℂ)⁻¹ *
        ∫ θ in symmPiBox k,
          f θ * ((‖evalTrigPolyFin n (fun a ↦ v (multiIdxEquivFin n a)) θ‖ ^ 2 : ℝ) : ℂ) := by
  let c : (∀ i : Fin k, Fin (n i)) → ℂ := fun a ↦ v (multiIdxEquivFin n a)
  have heq_double : (star v ⬝ᵥ (multilevelToeplitz n f *ᵥ v)) =
      ∑ a : ∀ i : Fin k, Fin (n i), ∑ b : ∀ i : Fin k, Fin (n i),
        ((2 * Real.pi) ^ k : ℂ)⁻¹ * ∫ θ in symmPiBox k,
          f θ * (star (c a) * c b *
            Complex.exp (-Complex.I * ∑ i : Fin k,
              (((a i).val : ℤ) - ((b i).val : ℤ) : ℂ) * θ i)) := by
    rw [dotProduct]
    simp_rw [Pi.star_apply, mulVec, dotProduct, Finset.mul_sum]
    rw [← (multiIdxEquivFin n).sum_comp]
    have hinner (a : ∀ i : Fin k, Fin (n i)) :
        (∑ y : Fin (∏ i, n i),
            star (v (multiIdxEquivFin n a)) *
              (multilevelToeplitz n f (multiIdxEquivFin n a) y * v y)) =
          ∑ b : ∀ i : Fin k, Fin (n i),
            star (v (multiIdxEquivFin n a)) *
              (multilevelToeplitz n f (multiIdxEquivFin n a) (multiIdxEquivFin n b) *
                v (multiIdxEquivFin n b)) :=
      ((multiIdxEquivFin n).sum_comp _).symm
    simp_rw [hinner]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [multilevelToeplitz_apply_multiIdxEquivFin, torusFourierCoeff_def]
    let Iab : ℂ := ∫ θ in symmPiBox k,
      f θ * Complex.exp (-Complex.I * ∑ i : Fin k,
        ((((a i).val : ℤ) - ((b i).val : ℤ) : ℤ) : ℂ) * θ i)
    have hIab : star (v (multiIdxEquivFin n a)) * ((((2 * Real.pi) ^ k : ℂ)⁻¹ * Iab) *
        v (multiIdxEquivFin n b)) =
        ((2 * Real.pi) ^ k : ℂ)⁻¹ * ((star (c a) * c b) * Iab) := by
      dsimp only [c]; ring
    change star (v (multiIdxEquivFin n a)) * ((((2 * Real.pi) ^ k : ℂ)⁻¹ * Iab) *
        v (multiIdxEquivFin n b)) = _
    rw [hIab, ← integral_const_mul (star (c a) * c b)]
    congr 1
    refine setIntegral_congr_fun (measurableSet_symmPiBox k) fun θ _ ↦ ?_
    rw [mul_left_comm (star (c a) * c b) (f θ)]
    congr 3
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast; ring
  have heq : (star v ⬝ᵥ (multilevelToeplitz n f *ᵥ v)) =
      ∑ p : (∀ i : Fin k, Fin (n i)) × (∀ i : Fin k, Fin (n i)),
        ((2 * Real.pi) ^ k : ℂ)⁻¹ * ∫ θ in symmPiBox k,
          f θ * (star (c p.1) * c p.2 *
            Complex.exp (-Complex.I * ∑ i : Fin k,
              (((p.1 i).val : ℤ) - ((p.2 i).val : ℤ) : ℂ) * θ i)) := by
    rw [heq_double]
    symm
    exact Fintype.sum_prod_type _
  have hint_pair (p : (∀ i : Fin k, Fin (n i)) × (∀ i : Fin k, Fin (n i))) :
      IntegrableOn (fun θ ↦ f θ * (star (c p.1) * c p.2 *
        Complex.exp (-Complex.I * ∑ i : Fin k,
          (((p.1 i).val : ℤ) - ((p.2 i).val : ℤ) : ℂ) * θ i)))
        (symmPiBox k) volume := by
    refine (hf.norm.const_mul ‖star (c p.1) * c p.2‖).mono' ?_ (Eventually.of_forall fun θ ↦ ?_)
    · refine hf.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_)
      exact continuous_const.mul (Complex.continuous_exp.comp <| continuous_const.mul <|
        continuous_finsetSum Finset.univ fun i _ ↦
          continuous_const.mul (Complex.continuous_ofReal.comp (@continuous_apply (Fin k) _ _ i)))
    · have harg : -Complex.I * ∑ i : Fin k,
          (((p.1 i).val : ℤ) - ((p.2 i).val : ℤ) : ℂ) * θ i =
          ((-(∑ i : Fin k, ((((p.1 i).val : ℤ) - ((p.2 i).val : ℤ) : ℤ) : ℝ) *
            θ i) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [norm_mul, norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one, mul_comm]
  rw [heq, ← Finset.mul_sum]
  congr 1
  rw [← integral_finsetSum Finset.univ fun p _ ↦ hint_pair p]
  refine setIntegral_congr_fun (measurableSet_symmPiBox k) fun θ _ ↦ ?_
  have hnorm_sq : ((‖evalTrigPolyFin n c θ‖ ^ 2 : ℝ) : ℂ) =
      star (evalTrigPolyFin n c θ) * evalTrigPolyFin n c θ := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  let ea : (∀ i : Fin k, Fin (n i)) → ℂ := fun a ↦
    Complex.exp (Complex.I * ∑ i : Fin k, ((a i).val : ℂ) * θ i)
  have hQ_ea : evalTrigPolyFin n c θ = ∑ a : ∀ i : Fin k, Fin (n i), c a * ea a := rfl
  have hQ_prod : star (evalTrigPolyFin n c θ) * evalTrigPolyFin n c θ =
      ∑ a : ∀ i : Fin k, Fin (n i), ∑ b : ∀ i : Fin k, Fin (n i),
        (star (c a) * star (ea a)) * (c b * ea b) := by
    rw [hQ_ea, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [star_mul']
  rw [hnorm_sq, hQ_prod, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hstar_exp : star (ea a) = Complex.exp (-Complex.I * ∑ i : Fin k, ((a i).val : ℂ) * θ i) := by
    dsimp only [ea]
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1
    simp only [map_mul, Complex.conj_I, map_sum, map_natCast, Complex.conj_ofReal]
  have hexp_mul : Complex.exp (-Complex.I * ∑ i : Fin k, ((a i).val : ℂ) * θ i) * ea b =
      Complex.exp (-Complex.I * ∑ i : Fin k, (((a i).val : ℤ) - ((b i).val : ℤ) : ℂ) * θ i) := by
    dsimp only [ea]
    rw [← Complex.exp_add]; congr 1
    push_cast; simp only [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  dsimp only
  rw [hstar_exp, ← hexp_mul]; ring

private lemma integral_real_mul_norm_sq_trigPoly_pos {k : ℕ} (n : Fin k → ℕ)
    {f : (Fin k → ℝ) → ℂ} (hf : IntegrableOn f (symmPiBox k) volume)
    (hf_nonneg : ∀ θ ∈ symmPiBox k, 0 ≤ (f θ).re)
    (hf_pos : 0 < ∫ θ in symmPiBox k, (f θ).re)
    {c : (∀ i : Fin k, Fin (n i)) → ℂ} (hc : c ≠ 0) :
    0 < ∫ θ in symmPiBox k, (f θ).re * ‖evalTrigPolyFin n c θ‖ ^ 2 := by
  have hint_prod : IntegrableOn (fun θ ↦ f θ * ((‖evalTrigPolyFin n c θ‖ ^ 2 : ℝ) : ℂ))
      (symmPiBox k) volume :=
    (hf.norm.const_mul ((∑ a : ∀ i : Fin k, Fin (n i), ‖c a‖) ^ 2)).mono'
      (hf.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp
          ((continuous_evalTrigPolyFin n c).norm.pow 2)).aestronglyMeasurable)
      (Eventually.of_forall fun θ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), mul_comm]
        exact mul_le_mul_of_nonneg_right (norm_evalTrigPolyFin_sq_le n c θ) (norm_nonneg _))
  have hint_re_int : IntegrableOn (fun θ ↦ (f θ).re * ‖evalTrigPolyFin n c θ‖ ^ 2)
      (symmPiBox k) volume := by
    have hre_eq : (fun θ ↦ (f θ * ((‖evalTrigPolyFin n c θ‖ ^ 2 : ℝ) : ℂ)).re) =ᵐ[
        volume.restrict (symmPiBox k)]
        fun θ ↦ (f θ).re * ‖evalTrigPolyFin n c θ‖ ^ 2 := by
      filter_upwards with θ
      simp [Complex.mul_re, -Complex.ofReal_pow]
    exact (Complex.reCLM.integrableOn_comp hint_prod).congr_fun_ae hre_eq
  have hnonneg_ae : 0 ≤ᵐ[volume.restrict (symmPiBox k)]
      fun θ ↦ (f θ).re * ‖evalTrigPolyFin n c θ‖ ^ 2 := by
    filter_upwards [ae_restrict_mem (measurableSet_symmPiBox k)] with θ hθ
    exact mul_nonneg (hf_nonneg θ hθ) (sq_nonneg _)
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnonneg_ae) (fun hzero ↦ ?_)
  have hae_prod0 : (fun θ ↦ (f θ).re * ‖evalTrigPolyFin n c θ‖ ^ 2) =ᵐ[
      volume.restrict (symmPiBox k)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg_ae hint_re_int).mp hzero.symm
  have hc_star : (fun a ↦ star (c a)) ≠ 0 := fun h0 ↦ hc (funext fun a ↦ by
    simpa using congrArg star (congrFun h0 a))
  have hQ_star_null : volume {θ ∈ symmPiBox k | star (evalTrigPolyFin n c θ) = 0} = 0 := by
    have hstar_Q (θ : Fin k → ℝ) : star (evalTrigPolyFin n c θ) =
        ∑ a : ∀ i : Fin k, Fin (n i),
          star (c a) * Complex.exp (-Complex.I * ∑ i : Fin k, ((a i).val : ℂ) * θ i) := by
      simp only [evalTrigPolyFin, star_sum, star_mul']
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      congr 1
      rw [Complex.star_def, ← Complex.exp_conj]; congr 1
      simp only [map_mul, Complex.conj_I, map_sum, map_natCast, Complex.conj_ofReal]
    simp_rw [hstar_Q]
    exact measure_zero_trigPolyFin_symmPiBox k n (fun a ↦ star (c a)) hc_star
  have hae_Q_ne : ∀ᵐ θ ∂(volume.restrict (symmPiBox k)), evalTrigPolyFin n c θ ≠ 0 := by
    rw [ae_restrict_iff' (measurableSet_symmPiBox k), ae_iff]
    refine measure_mono_null (fun θ h ↦ ?_) hQ_star_null
    simp only [Set.mem_ofPred_eq, not_imp, not_not] at h
    exact ⟨h.1, by simp [h.2]⟩
  have hae_fre0 : ∀ᵐ θ ∂(volume.restrict (symmPiBox k)), (f θ).re = 0 := by
    filter_upwards [hae_prod0, hae_Q_ne] with θ hprod hQne
    have hsq : ‖evalTrigPolyFin n c θ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hQne)
    exact (mul_eq_zero.mp hprod).resolve_right hsq
  exact hf_pos.ne' (integral_eq_zero_of_ae hae_fre0)

/-- **Positive definiteness of multilevel Toeplitz matrices**: if `f ∈ L¹([-π, π]^k)` is
real-valued, nonnegative on `MeasureTheory.symmPiBox k`, and `0 < ∫ θ in symmPiBox k, (f θ).re`,
then `Matrix.multilevelToeplitz n f` is Hermitian positive definite for every `n : Fin k → ℕ`. -/
theorem posDef_multilevelToeplitz_of_nonneg {k : ℕ} (n : Fin k → ℕ)
    {f : (Fin k → ℝ) → ℂ} (hf : IntegrableOn f (symmPiBox k) volume)
    (hf_real : ∀ θ ∈ symmPiBox k, (f θ).im = 0)
    (hf_nonneg : ∀ θ ∈ symmPiBox k, 0 ≤ (f θ).re)
    (hf_pos : 0 < ∫ θ in symmPiBox k, (f θ).re) :
    (multilevelToeplitz n f).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_multilevelToeplitz_of_real n hf_real) ?_
  intro v hv
  let c : (∀ i : Fin k, Fin (n i)) → ℂ := fun a ↦ v (multiIdxEquivFin n a)
  have hc : c ≠ 0 := by
    intro hc0; apply hv; ext x
    obtain ⟨a, rfl⟩ := (multiIdxEquivFin n).surjective x
    exact congrFun hc0 a
  have hquad := quadForm_multilevelToeplitz_eq_integral n hf v
  have hae_real :
      (fun θ ↦ f θ * ((‖evalTrigPolyFin n c θ‖ ^ 2 : ℝ) : ℂ)) =ᵐ[volume.restrict (symmPiBox k)]
        fun θ ↦ (((f θ).re * ‖evalTrigPolyFin n c θ‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [ae_restrict_mem (measurableSet_symmPiBox k)] with θ hθ
    apply Complex.ext
    · simp [Complex.mul_re, -Complex.ofReal_pow]
    · simp [Complex.mul_im, hf_real θ hθ, -Complex.ofReal_pow]
  have hint_real_eq : ((2 * Real.pi) ^ k : ℂ)⁻¹ *
      ∫ θ in symmPiBox k, f θ * ((‖evalTrigPolyFin n c θ‖ ^ 2 : ℝ) : ℂ) =
      ((((2 * Real.pi) ^ k : ℝ)⁻¹ *
        ∫ θ in symmPiBox k, (f θ).re * ‖evalTrigPolyFin n c θ‖ ^ 2 : ℝ) : ℂ) := by
    rw [integral_congr_ae hae_real, integral_complex_ofReal]
    push_cast; rfl
  rw [hquad, hint_real_eq]
  exact Complex.zero_lt_real.mpr (mul_pos (by positivity)
    (integral_real_mul_norm_sq_trigPoly_pos n hf hf_nonneg hf_pos hc))

/-- **Positive definiteness of multilevel Toeplitz matrices (not-a.e.-zero form)**: if
`f ∈ L¹([-π, π]^k)` is real-valued, nonnegative on `MeasureTheory.symmPiBox k`, and not
identically zero almost everywhere on `MeasureTheory.symmPiBox k`, then
`Matrix.multilevelToeplitz n f` is Hermitian positive definite for every `n`. -/
theorem posDef_multilevelToeplitz_of_nonneg_of_not_ae_zero {k : ℕ} (n : Fin k → ℕ)
    {f : (Fin k → ℝ) → ℂ} (hf : IntegrableOn f (symmPiBox k) volume)
    (hf_real : ∀ θ ∈ symmPiBox k, (f θ).im = 0)
    (hf_nonneg : ∀ θ ∈ symmPiBox k, 0 ≤ (f θ).re)
    (hf_ne : ¬ ∀ᵐ θ ∂(volume.restrict (symmPiBox k)), f θ = 0) :
    (multilevelToeplitz n f).PosDef := by
  have hre_int : IntegrableOn (fun θ ↦ (f θ).re) (symmPiBox k) volume :=
    Complex.reCLM.integrableOn_comp hf
  have hnonneg_ae : 0 ≤ᵐ[volume.restrict (symmPiBox k)] fun θ ↦ (f θ).re := by
    filter_upwards [ae_restrict_mem (measurableSet_symmPiBox k)] with θ hθ
    exact hf_nonneg θ hθ
  have hf_pos : 0 < ∫ θ in symmPiBox k, (f θ).re := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnonneg_ae) (fun hzero ↦ hf_ne ?_)
    have hae_re := (integral_eq_zero_iff_of_nonneg_ae hnonneg_ae hre_int).mp hzero.symm
    filter_upwards [ae_restrict_mem (measurableSet_symmPiBox k), hae_re] with θ hθ hre
    exact Complex.ext hre (hf_real θ hθ)
  exact posDef_multilevelToeplitz_of_nonneg n hf hf_real hf_nonneg hf_pos

end SymmetryAndPositivity

end Matrix
