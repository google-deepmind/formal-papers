module

public import PaperLib.Combinatorics.Additive.GeneralizedProgression.Basic
public import Mathlib.Algebra.Group.Monoid

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Analysis.Convex.Body
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Int.NatAbs
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
import TauCeti.Algebra.Order.BigOperators.Factorial
import TauCeti.Analysis.Convex.Body
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond

/-!
# Proper Compression of Generalized Arithmetic Progressions

Every generalized arithmetic progression (GAP) `P` in a torsion-free abelian group `G` is
contained in a proper GAP `P'` of dimension `P'.dim ≤ P.dim` (strictly smaller if `P` is not
already proper) and formal volume `P'.volume ≤ properCompressionBound P.dim * P.volume`, where
`properCompressionBound d` depends only on the dimension `d`.

This module proves this proper-embedding theorem via:
1. **Explicit dimension-dependent bounds**: `singleStepCompressionBound` and its iterated product
   `properCompressionBound`, both `≥ 1` and monotone in `d`.
2. **Single-step dimension reduction (`exists_drop_dim_of_not_isProper`)**:
   - Coordinates with `P.length j = 0` are eliminated without increasing dimension or volume.
   - In dimension `1`, non-properness forces the step to vanish by torsion-freeness, collapsing
     `P` to a `0`-dimensional singleton of volume `1`.
   - In dimension `d = m + 1 ≥ 2`, non-properness yields a primitive integer relation `b' ∈ ℤ^d`
     with `|b' j| ≤ P.length j` and `∑ j, b' j • P.step j = 0`. Projecting orthogonally onto
     `(ℝ ∙ b')ᗮ`, applying Cavalieri's slice inequality
     (`TauCeti.volume_eq_lintegral_volume_lineSection`), lifting a Minkowski/Cassels reduced
     lattice basis (`ZLattice.exists_basis_mem_smul_successiveMin`), and bounding lattice
     coordinates via Minkowski's second theorem
     (`ZLattice.two_pow_div_factorial_mul_covolume_le_prod_mul_measure` and
     `ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume`) produces a covering
     GAP `P'` of dimension `m = d - 1` and volume at most
     `singleStepCompressionBound d * P.volume`.
3. **Full proper compression (`exists_isProper_subset_le_dim`)**: strong induction on `P.dim`.
4. **Non-vacuity and torsion sharpness witnesses**: an explicit improper `2`-dimensional GAP in
   `ℤ` strictly compressed to a proper `1`-dimensional GAP, and an explicit improper
   `2`-dimensional GAP of size `4` in `Fin 2 → ZMod 2` that admits no embedding into a GAP of
   dimension `≤ 1`.

## Main declarations

- `AddCommGroup.GeneralizedProgression.singleStepCompressionBound`,
  `AddCommGroup.GeneralizedProgression.properCompressionBound`: explicit computable compression
  factors together with positivity and monotonicity lemmas.
- `AddCommGroup.GeneralizedProgression.exists_drop_dim_of_not_isProper`: single-step dimension
  reduction for improper GAPs in torsion-free abelian groups.
- `AddCommGroup.GeneralizedProgression.exists_isProper_subset_le_dim`: proper embedding of any
  GAP in a torsion-free abelian group with dimension `≤ P.dim` and controlled volume.
- `AddCommGroup.GeneralizedProgression.exists_proper_compression_int_witness`,
  `AddCommGroup.GeneralizedProgression.not_exists_proper_compression_fin_zmod_two`: concrete
  integer compression and `2`-torsion obstruction witnesses.

## References

* D. Krachun, F. Petrov, *Tight lower bound on $|A+\lambda A|$ for algebraic integer $\lambda$*,
  arXiv:2311.09399 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset Module Submodule
open scoped BigOperators Pointwise RealInnerProductSpace

namespace AddCommGroup.GeneralizedProgression

/-! ### Explicit Dimension-Dependent Compression Bounds -/

/-- Explicit single-step volume blowup factor for compressing a `d`-dimensional improper GAP to
dimension `≤ d - 1`: `(2 * (d - 1)! ^ 2 + 1) ^ (d - 1) * (d - 1)! * 3 ^ d`. -/
@[expose] def singleStepCompressionBound (d : ℕ) : ℕ :=
  (2 * (d - 1).factorial ^ 2 + 1) ^ (d - 1) * (d - 1).factorial * 3 ^ d

theorem singleStepCompressionBound_def (d : ℕ) :
    singleStepCompressionBound d =
      (2 * (d - 1).factorial ^ 2 + 1) ^ (d - 1) * (d - 1).factorial * 3 ^ d := by
  rfl

theorem one_le_singleStepCompressionBound (d : ℕ) : 1 ≤ singleStepCompressionBound d := by
  rw [singleStepCompressionBound_def]
  have h1 : 0 < (2 * (d - 1).factorial ^ 2 + 1) ^ (d - 1) := by positivity
  have h2 : 0 < (d - 1).factorial := Nat.factorial_pos _
  have h3 : 0 < 3 ^ d := by positivity
  exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos h1 h2) h3)

theorem singleStepCompressionBound_mono : Monotone singleStepCompressionBound := by
  intro a b hab
  rw [singleStepCompressionBound_def, singleStepCompressionBound_def]
  have hsub : a - 1 ≤ b - 1 := Nat.sub_le_sub_right hab 1
  have hfac : (a - 1).factorial ≤ (b - 1).factorial := Nat.factorial_le hsub
  have hbase : 2 * (a - 1).factorial ^ 2 + 1 ≤ 2 * (b - 1).factorial ^ 2 + 1 := by gcongr
  have hpow :
      (2 * (a - 1).factorial ^ 2 + 1) ^ (a - 1) ≤
        (2 * (b - 1).factorial ^ 2 + 1) ^ (b - 1) :=
    (Nat.pow_le_pow_left hbase (a - 1)).trans (Nat.pow_le_pow_right (by omega) hsub)
  have h3 : 3 ^ a ≤ 3 ^ b := Nat.pow_le_pow_right (by omega) hab
  exact Nat.mul_le_mul (Nat.mul_le_mul hpow hfac) h3

/-- Iterated dimension-dependent volume blowup bound `C(d) = ∏_{k=1}^d C₁(k) = d^{O(d^3)}` for
embedding a `d`-dimensional GAP in a torsion-free abelian group into a proper GAP of dimension
`≤ d`. -/
@[expose] def properCompressionBound : ℕ → ℕ
  | 0 => 1
  | d + 1 => singleStepCompressionBound (d + 1) * properCompressionBound d

@[simp]
theorem properCompressionBound_zero : properCompressionBound 0 = 1 := rfl

@[simp]
theorem properCompressionBound_succ (d : ℕ) :
    properCompressionBound (d + 1) =
      singleStepCompressionBound (d + 1) * properCompressionBound d :=
  rfl

theorem one_le_properCompressionBound (d : ℕ) : 1 ≤ properCompressionBound d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [properCompressionBound_succ]
    exact Nat.succ_le_of_lt (Nat.mul_pos (one_le_singleStepCompressionBound (d + 1)) ih)

theorem properCompressionBound_mono : Monotone properCompressionBound := by
  refine monotone_nat_of_le_succ fun d ↦ ?_
  rw [properCompressionBound_succ]
  exact Nat.le_mul_of_pos_left _ (one_le_singleStepCompressionBound (d + 1))

/-! ### Elementary Coordinate-Dropping and Low-Dimensional Reductions -/

private theorem zsmul_eq_zero_of_isAddTorsionFree {G : Type*} [AddCommGroup G]
    [IsAddTorsionFree G] {n : ℤ} (hn : n ≠ 0) {g : G} (hg : n • g = 0) : g = 0 := by
  have hnat : n.natAbs • g = 0 := by
    rcases Int.natAbs_eq n with h | h
    · rw [← natCast_zsmul, ← h]; exact hg
    · rw [h, neg_smul, natCast_zsmul, neg_eq_zero] at hg; exact hg
  exact IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute (Int.natAbs_ne_zero.mpr hn)
    (AddCommute.all g 0) (by simpa using hnat)

private theorem isProper_of_dim_zero {G : Type*} [AddCommMonoid G]
    {P : GeneralizedProgression G} (hdim : P.dim = 0) : P.IsProper := by
  rw [isProper_def]
  intro ℓ₁ _ ℓ₂ _ _
  ext j
  exact absurd j.isLt (by omega)

private theorem exists_drop_dim_of_length_zero {G : Type*} [AddCommMonoid G]
    (P : GeneralizedProgression G) (hpos : 0 < P.dim) (j₀ : Fin P.dim) (hj₀ : P.length j₀ = 0) :
    ∃ P' : GeneralizedProgression G,
      P.toFinset ⊆ P'.toFinset ∧ P'.dim < P.dim ∧ P'.volume = P.volume := by
  cases P with
  | mk dim base step length =>
    dsimp only at hpos hj₀
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    let step' : Fin n → G := fun i ↦ step (j₀.succAbove i)
    let length' : Fin n → ℕ := fun i ↦ length (j₀.succAbove i)
    let P' : GeneralizedProgression G := ⟨n, base, step', length'⟩
    refine ⟨P', fun x hx ↦ ?_, Nat.lt_succ_self n, ?_⟩
    · obtain ⟨ℓ, hℓ, rfl⟩ := mem_toFinset.mp hx
      have hev : P'.eval (fun i ↦ ℓ (j₀.succAbove i)) =
          (⟨n.succ, base, step, length⟩ : GeneralizedProgression G).eval ℓ := by
        rw [eval_def, eval_def]
        congr 1
        rw [Fin.sum_univ_succAbove _ j₀]
        have hℓ0 : ℓ j₀ = 0 := Nat.eq_zero_of_le_zero ((hℓ j₀).trans_eq hj₀)
        simp [P', step', hℓ0]
      rw [← hev]
      exact eval_mem_toFinset (P := P') (fun i ↦ by simpa [P', length'] using hℓ (j₀.succAbove i))
    · simp only [volume_def, P', length']
      rw [Fin.prod_univ_succAbove _ j₀, hj₀, zero_add, one_mul]

private theorem exists_drop_dim_of_dim_one {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    (P : GeneralizedProgression G) (hdim : P.dim = 1) (hnot : ¬ P.IsProper) :
    ∃ P' : GeneralizedProgression G,
      P.toFinset ⊆ P'.toFinset ∧ P'.dim = 0 ∧ P'.volume = 1 := by
  cases P with
  | mk dim base step length =>
    dsimp only at hdim
    subst hdim
    rw [isProper_def] at hnot
    have hex : ∃ ℓ₁ ∈ (⟨1, base, step, length⟩ : GeneralizedProgression G).box,
        ∃ ℓ₂ ∈ (⟨1, base, step, length⟩ : GeneralizedProgression G).box,
          (⟨1, base, step, length⟩ : GeneralizedProgression G).eval ℓ₁ =
            (⟨1, base, step, length⟩ : GeneralizedProgression G).eval ℓ₂ ∧ ℓ₁ ≠ ℓ₂ := by
      by_contra h
      push Not at h
      exact hnot fun ℓ₁ h₁ ℓ₂ h₂ heq ↦ h ℓ₁ h₁ ℓ₂ h₂ heq
    obtain ⟨ℓ₁, _, ℓ₂, _, heval, hne⟩ := hex
    have h0ne : (ℓ₁ 0 : ℤ) - (ℓ₂ 0 : ℤ) ≠ 0 := fun h0 ↦ hne <| funext fun j ↦ by
      rw [Fin.eq_zero j]; omega
    have hsmul : ((ℓ₁ 0 : ℤ) - (ℓ₂ 0 : ℤ)) • step 0 = 0 := by
      rw [eval_def, eval_def] at heval
      simp only [Fin.sum_univ_one] at heval
      have h1 : (ℓ₁ 0 : ℤ) • step 0 = (ℓ₂ 0 : ℤ) • step 0 := by
        simpa [natCast_zsmul] using add_left_cancel heval
      rw [sub_smul, h1, sub_self]
    have hstep0 : step 0 = 0 := zsmul_eq_zero_of_isAddTorsionFree h0ne hsmul
    let P' : GeneralizedProgression G := ⟨0, base, finZeroElim, finZeroElim⟩
    refine ⟨P', fun x hx ↦ ?_, rfl, by simp [P', volume_def]⟩
    obtain ⟨ℓ, _, rfl⟩ := mem_toFinset.mp hx
    have hev : (⟨1, base, step, length⟩ : GeneralizedProgression G).eval ℓ = base := by
      rw [eval_def]
      simp [hstep0]
    rw [hev]
    exact P'.base_mem_toFinset

/-! ### Primitive Relations and Integer Basis Extensions -/

private theorem exists_primitive_relation {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    (m : ℕ) (base : G) (step : Fin (m + 1) → G) (length : Fin (m + 1) → ℕ)
    (hnot : ¬ (⟨m + 1, base, step, length⟩ : GeneralizedProgression G).IsProper) :
    ∃ b' : Fin (m + 1) → ℤ,
      b' ≠ 0 ∧
      Finset.univ.gcd (fun j ↦ (b' j).natAbs) = 1 ∧
      (∀ j, |b' j| ≤ (length j : ℤ)) ∧
      ∑ j : Fin (m + 1), b' j • step j = 0 := by
  let P : GeneralizedProgression G := ⟨m + 1, base, step, length⟩
  rw [isProper_def] at hnot
  have hex : ∃ ℓ₁ ∈ P.box, ∃ ℓ₂ ∈ P.box, P.eval ℓ₁ = P.eval ℓ₂ ∧ ℓ₁ ≠ ℓ₂ := by
    by_contra h
    push Not at h
    exact hnot fun ℓ₁ h₁ ℓ₂ h₂ heq ↦ h ℓ₁ h₁ ℓ₂ h₂ heq
  obtain ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, heval, hne⟩ := hex
  rw [mem_box] at hℓ₁ hℓ₂
  let b : Fin (m + 1) → ℤ := fun j ↦ (ℓ₁ j : ℤ) - (ℓ₂ j : ℤ)
  have hb_ne_at : ∃ j₀ : Fin (m + 1), b j₀ ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hne (funext fun j ↦ by have hj := h0 j; dsimp only [b] at hj; omega)
  obtain ⟨j₀, hj₀⟩ := hb_ne_at
  let g : ℕ := Finset.univ.gcd (fun j ↦ (b j).natAbs)
  have hg_ne : g ≠ 0 :=
    Finset.gcd_ne_zero_iff.mpr ⟨j₀, Finset.mem_univ j₀, Int.natAbs_ne_zero.mpr hj₀⟩
  have hg_pos : 0 < g := Nat.pos_of_ne_zero hg_ne
  let b' : Fin (m + 1) → ℤ := fun j ↦ b j / (g : ℤ)
  have hb_eq : ∀ j, b j = (g : ℤ) * b' j := fun j ↦ by
    have hdvd_nat : g ∣ (b j).natAbs := Finset.gcd_dvd (Finset.mem_univ j)
    have hdvd : (g : ℤ) ∣ b j := Int.natCast_dvd.mpr hdvd_nat
    exact (Int.mul_ediv_cancel' hdvd).symm
  have hb'_natAbs : ∀ j, (b' j).natAbs = (b j).natAbs / g := fun j ↦ by
    have hmul : (b j).natAbs = g * (b' j).natAbs := by
      have := congr_arg Int.natAbs (hb_eq j)
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
    rw [hmul, Nat.mul_div_right _ hg_pos]
  have hb'_prim : Finset.univ.gcd (fun j ↦ (b' j).natAbs) = 1 := by
    rw [Finset.gcd_congr rfl fun j _ ↦ hb'_natAbs j]
    exact Finset.gcd_div_eq_one (Finset.mem_univ j₀) (Int.natAbs_ne_zero.mpr hj₀)
  have hb'_ne : b' ≠ 0 := fun h0 ↦ by
    have hgcd0 : Finset.univ.gcd (fun j ↦ (b' j).natAbs) = 0 :=
      Finset.gcd_eq_zero_iff.mpr fun j _ ↦ by simp [h0]
    omega
  have hb'_bd : ∀ j, |b' j| ≤ (length j : ℤ) := fun j ↦ by
    have hbj : |b j| ≤ (length j : ℤ) := by
      have h1 : ℓ₁ j ≤ length j := hℓ₁ j
      have h2 : ℓ₂ j ≤ length j := hℓ₂ j
      dsimp only [b]
      rw [abs_le]
      omega
    have habs : |b' j| ≤ |b j| := by
      have hmul : |b j| = (g : ℤ) * |b' j| := by
        rw [hb_eq j, abs_mul, abs_of_nonneg (Nat.cast_nonneg g)]
      have hg1 : (1 : ℤ) ≤ (g : ℤ) := Int.ofNat_le.mpr hg_pos
      nlinarith [abs_nonneg (b' j)]
    exact habs.trans hbj
  have hb_sum : ∑ j : Fin (m + 1), b j • step j = 0 := by
    rw [eval_def, eval_def] at heval
    have hev : ∑ j : Fin (m + 1), ℓ₁ j • step j = ∑ j : Fin (m + 1), ℓ₂ j • step j :=
      add_left_cancel heval
    simp only [b, sub_smul, Finset.sum_sub_distrib, natCast_zsmul, hev, sub_self]
  have hb'_sum : ∑ j : Fin (m + 1), b' j • step j = 0 := by
    refine zsmul_eq_zero_of_isAddTorsionFree (Int.natCast_ne_zero.mpr hg_ne) ?_
    rw [Finset.smul_sum]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hb_sum
    rw [smul_smul, ← hb_eq j]
  exact ⟨b', hb'_ne, hb'_prim, hb'_bd, hb'_sum⟩

private theorem exists_basis_complement_of_primitive {m : ℕ} (b' : Fin (m + 1) → ℤ)
    (hb'_ne : b' ≠ 0) (hb'_prim : Finset.univ.gcd (fun j ↦ (b' j).natAbs) = 1) :
    ∃ bZ : Basis (Fin (m + 1)) ℤ (Fin (m + 1) → ℤ), bZ 0 = b' := by
  let Z := Fin (m + 1) → ℤ
  let S : Submodule ℤ Z := Submodule.span ℤ {b'}
  let Q := Z ⧸ S
  have htorsQ : Module.IsTorsionFree ℤ Q := Module.IsTorsionFree.of_smul_eq_zero fun n q hnq ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · exact Or.inl rfl
    · refine Or.inr ?_
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_span_singleton] at hnq
      obtain ⟨k, hk⟩ := hnq
      have hdvd_nat : n.natAbs ∣ k.natAbs := by
        have hdvd_each : ∀ j : Fin (m + 1), n.natAbs ∣ k.natAbs * (b' j).natAbs := fun j ↦ by
          have hj : k * b' j = n * x j := congr_fun hk j
          have hj_nat : k.natAbs * (b' j).natAbs = n.natAbs * (x j).natAbs := by
            rw [← Int.natAbs_mul, ← Int.natAbs_mul, hj]
          exact ⟨(x j).natAbs, hj_nat⟩
        have hgcd := Finset.dvd_gcd fun j (_ : j ∈ Finset.univ) ↦ hdvd_each j
        rw [Finset.gcd_mul_left, normalize_eq, hb'_prim, mul_one] at hgcd
        exact hgcd
      obtain ⟨q', hq'⟩ := Int.natAbs_dvd_natAbs.mp hdvd_nat
      have hx_eq : x = q' • b' := by
        ext j
        have hj : n * x j = k * b' j := (congr_fun hk j).symm
        rw [hq', mul_assoc] at hj
        exact mul_left_cancel₀ hn0 hj
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
      exact ⟨q', hx_eq.symm⟩
  have hfinZ : Module.Finite ℤ Z := inferInstance
  have hfinQ : Module.Finite ℤ Q := Module.Finite.quotient ℤ S
  obtain ⟨r, bQ⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := Q)
  choose w hw using fun i : Fin r ↦ Submodule.Quotient.mk_surjective S (bQ i)
  let ψ : (ℤ × (Fin r → ℤ)) →ₗ[ℤ] Z :=
    { toFun := fun p ↦ p.1 • b' + ∑ i : Fin r, p.2 i • w i
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          smul_add, Finset.smul_sum, smul_smul] }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨c₀, c⟩ hc
    have hq0 : S.mkQ (ψ (c₀, c)) = 0 := by rw [hc, map_zero]
    have hb'0 : S.mkQ b' = 0 :=
      (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span (Set.mem_singleton b'))
    simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_zsmul, map_sum,
      hb'0, smul_zero, zero_add] at hq0
    have hq1 : ∑ i : Fin r, c i • bQ i = 0 := by
      rw [← hq0]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change c i • bQ i = c i • (Submodule.Quotient.mk (w i) : Q)
      rw [hw i]
    have hc_zero : ∀ i : Fin r, c i = 0 := fun i ↦
      Fintype.linearIndependent_iff.mp bQ.linearIndependent c hq1 i
    have hc0_smul : c₀ • b' = 0 := by
      have hc' : c₀ • b' + ∑ i : Fin r, c i • w i = 0 := hc
      simp only [hc_zero, zero_smul, Finset.sum_const_zero, add_zero] at hc'
      exact hc'
    have hc0 : c₀ = 0 := by
      by_contra hc0_ne
      exact hb'_ne (zsmul_eq_zero_of_isAddTorsionFree hc0_ne hc0_smul)
    ext <;> simp [hc0, hc_zero]
  have hψ_surj : Function.Surjective ψ := fun x ↦ by
    let c : Fin r → ℤ := fun i ↦ bQ.repr (S.mkQ x) i
    have hsub : x - ∑ i : Fin r, c i • w i ∈ S := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change S.mkQ (x - ∑ i : Fin r, c i • w i) = 0
      rw [map_sub, map_sum]
      have hsum : ∑ i : Fin r, S.mkQ (c i • w i) = S.mkQ x := by
        calc
          ∑ i : Fin r, S.mkQ (c i • w i) = ∑ i : Fin r, c i • bQ i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_zsmul]
            change c i • (Submodule.Quotient.mk (w i) : Q) = c i • bQ i
            rw [hw i]
          _ = S.mkQ x := bQ.sum_repr (S.mkQ x)
      rw [hsum, sub_self]
    obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.mp hsub
    refine ⟨(c₀, c), ?_⟩
    change c₀ • b' + ∑ i : Fin r, c i • w i = x
    rw [hc₀, sub_add_cancel]
  let eProd : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] Z := LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
  let eFin : (Fin (r + 1) → ℤ) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ)) :=
    { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
      invFun := fun p ↦ Fin.cases p.1 p.2
      left_inv := fun f ↦ funext fun j ↦ by induction j using Fin.cases <;> simp
      right_inv := fun ⟨a, b⟩ ↦ by ext <;> simp
      map_add' := fun f g ↦ by ext <;> simp
      map_smul' := fun c f ↦ by ext <;> simp }
  let eAll : (Fin (r + 1) → ℤ) ≃ₗ[ℤ] Z := eFin.trans eProd
  have hrank : r + 1 = m + 1 := by
    calc
      r + 1 = Module.finrank ℤ (Fin (r + 1) → ℤ) := (Module.finrank_fin_fun ℤ).symm
      _ = Module.finrank ℤ Z := eAll.finrank_eq
      _ = m + 1 := Module.finrank_fin_fun ℤ
  have hr : r = m := Nat.succ.inj hrank
  let eFinEq : Fin (r + 1) ≃ Fin (m + 1) := finCongr (congrArg Nat.succ hr)
  let eCast : (Fin (m + 1) → ℤ) ≃ₗ[ℤ] (Fin (r + 1) → ℤ) :=
    LinearEquiv.funCongrLeft ℤ ℤ eFinEq
  let bZ : Basis (Fin (m + 1)) ℤ Z := (Pi.basisFun ℤ (Fin (m + 1))).map (eCast.trans eAll)
  refine ⟨bZ, ?_⟩
  let x₀ : Fin (m + 1) → ℤ := Pi.single (0 : Fin (m + 1)) 1
  dsimp only [bZ]
  rw [Basis.map_apply, Pi.basisFun_apply]
  change ψ (eFin (eCast x₀)) = b'
  have h0_eq : eFinEq (0 : Fin (r + 1)) = (0 : Fin (m + 1)) := Fin.ext rfl
  have h0_val : (eCast x₀) (0 : Fin (r + 1)) = 1 := by
    change x₀ (eFinEq (0 : Fin (r + 1))) = 1
    rw [h0_eq]
    dsimp only [x₀]
    rw [Pi.single_eq_same]
  have hsucc_val : ∀ i : Fin r, (eCast x₀) i.succ = 0 := fun i ↦ by
    change x₀ (eFinEq i.succ) = 0
    refine Pi.single_eq_of_ne ?_ _
    intro h
    have hv := congr_arg Fin.val h
    simp [eFinEq] at hv
  simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, eFin, LinearEquiv.coe_mk, h0_val, hsucc_val,
    one_smul, zero_smul, Finset.sum_const_zero, add_zero]

/-! ### Geometric and Lattice-Minkowski Helpers -/

private noncomputable def toEuclid (d : ℕ) : (Fin d → ℤ) →+ EuclideanSpace ℝ (Fin d) where
  toFun z := WithLp.toLp 2 (fun k ↦ (z k : ℝ))
  map_zero' := by ext k; simp
  map_add' x y := by ext k; simp

@[simp]
private theorem toEuclid_apply (d : ℕ) (z : Fin d → ℤ) (k : Fin d) :
    toEuclid d z k = (z k : ℝ) :=
  rfl

private theorem toEuclid_zsmul (d : ℕ) (c : ℤ) (z : Fin d → ℤ) :
    toEuclid d (c • z) = (c : ℝ) • toEuclid d z := by
  ext k; simp

private theorem toEuclid_sum {d : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℤ)
    (z : ι → (Fin d → ℤ)) :
    toEuclid d (∑ i ∈ s, c i • z i) = ∑ i ∈ s, (c i : ℝ) • toEuclid d (z i) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ toEuclid_zsmul d (c i) (z i)

private theorem toEuclid_single (d : ℕ) (k : Fin d) :
    toEuclid d (Pi.single k 1) = EuclideanSpace.basisFun (Fin d) ℝ k := by
  ext j
  rw [toEuclid_apply, EuclideanSpace.basisFun_apply]
  rcases eq_or_ne j k with rfl | hjk
  · simp
  · simp [EuclideanSpace.single, hjk]

private theorem abs_det_toEuclid_basis {d : ℕ} (bZ : Basis (Fin d) ℤ (Fin d → ℤ)) :
    |(EuclideanSpace.basisFun (Fin d) ℝ).toBasis.det (fun k ↦ toEuclid d (bZ k))| = 1 := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let eZ := Pi.basisFun ℤ (Fin d)
  have hmat : e.toBasis.toMatrix (fun k ↦ toEuclid d (bZ k)) =
      (eZ.toMatrix bZ).map (fun x : ℤ ↦ (x : ℝ)) := by
    ext r k
    simp only [Basis.toMatrix_apply, Matrix.map_apply, e, eZ,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, toEuclid_apply,
      Pi.basisFun_repr]
  rw [Basis.det_apply, hmat, ← Int.cast_det]
  have hunit : IsUnit (eZ.det bZ) := eZ.isUnit_det bZ
  rcases Int.isUnit_iff.mp hunit with h | h
  · rw [Basis.det_apply] at h; simp [h]
  · rw [Basis.det_apply] at h; simp [h]

private theorem isCompact_boxSet (d : ℕ) (bound : Fin d → ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin d) | ∀ j, |x j| ≤ bound j} := by
  have hpre : {x : EuclideanSpace ℝ (Fin d) | ∀ j, |x j| ≤ bound j} =
      (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)) ⁻¹' Set.Icc (-bound) bound := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, abs_le]
    exact ⟨fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩, fun h j ↦ ⟨h.1 j, h.2 j⟩⟩
  rw [hpre, (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).isCompact_preimage, ← Set.pi_univ_Icc]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private noncomputable def coordBoxBody (d : ℕ) (length : Fin d → ℕ) :
    ConvexBody (EuclideanSpace ℝ (Fin d)) where
  carrier := {x : EuclideanSpace ℝ (Fin d) | ∀ j, |x j| ≤ (length j : ℝ)}
  convex' := fun x hx y hy a b ha hb hab j ↦ by
    calc
      |(a • x + b • y) j| = |a * x j + b * y j| := rfl
      _ ≤ |a * x j| + |b * y j| := abs_add_le _ _
      _ = a * |x j| + b * |y j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (length j : ℝ) + b * (length j : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (hx j) ha) (mul_le_mul_of_nonneg_left (hy j) hb)
      _ = (length j : ℝ) := by rw [← add_mul, hab, one_mul]
  isCompact' := isCompact_boxSet d (fun j ↦ (length j : ℝ))
  nonempty' := ⟨0, fun _ ↦ by simp⟩

private theorem zero_mem_interior_coordBoxBody {d : ℕ} {length : Fin d → ℕ}
    (hlen : ∀ j, 1 ≤ length j) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈
      interior (coordBoxBody d length : Set (EuclideanSpace ℝ (Fin d))) := by
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)) ⁻¹'
      Set.pi Set.univ fun j ↦ Set.Ioo (-(length j : ℝ)) (length j : ℝ)
  refine mem_interior.mpr ⟨U, fun x hx j ↦ ?_, ?_, ?_⟩
  · have hmem : x j ∈ Set.Ioo (-(length j : ℝ)) (length j : ℝ) := hx j (Set.mem_univ j)
    exact abs_le.mpr ⟨hmem.1.le, hmem.2.le⟩
  · exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
      (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).continuous
  · intro j _
    have hj : (0 : ℝ) < (length j : ℝ) := Nat.cast_pos.mpr (hlen j)
    exact ⟨neg_lt_zero.mpr hj, hj⟩

private theorem volume_scaled_coordBoxBody_le (d : ℕ) (length : Fin d → ℕ) :
    MeasureTheory.volume.real
        {z : EuclideanSpace ℝ (Fin d) | ∀ j, |z j| ≤ (3 / 2 : ℝ) * (length j : ℝ)} ≤
      3 ^ d * (∏ j : Fin d, ((length j : ℝ) + 1)) := by
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    {z : EuclideanSpace ℝ (Fin d) | ∀ j, |z j| ≤ (3 / 2 : ℝ) * (length j : ℝ)}
  let bound : Fin d → ℝ := fun j ↦ (3 / 2 : ℝ) * (length j : ℝ)
  have hpre : S = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.Icc (-bound) bound := by
    ext z
    simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, abs_le]
    exact ⟨fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩, fun h j ↦ ⟨h.1 j, h.2 j⟩⟩
  have hmp : MeasureTheory.MeasurePreserving (@WithLp.ofLp 2 (Fin d → ℝ)) :=
    PiLp.volume_preserving_ofLp (Fin d)
  have hmeas : MeasureTheory.volume S = MeasureTheory.volume (Set.Icc (-bound) bound) := by
    rw [hpre, hmp.measure_preimage measurableSet_Icc.nullMeasurableSet]
  have hle : -bound ≤ bound := fun j ↦ by
    simp only [bound, Pi.neg_apply]
    have hj : 0 ≤ (3 / 2 : ℝ) * (length j : ℝ) := by positivity
    linarith
  have hvol : MeasureTheory.volume.real S = ∏ j : Fin d, (3 * (length j : ℝ)) := by
    rw [MeasureTheory.measureReal_def, hmeas, Real.volume_Icc_pi_toReal hle]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [bound, Pi.neg_apply]
    ring
  rw [hvol]
  calc
    ∏ j : Fin d, (3 * (length j : ℝ)) ≤ ∏ j : Fin d, (3 * ((length j : ℝ) + 1)) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ by linarith
    _ = 3 ^ d * (∏ j : Fin d, ((length j : ℝ) + 1)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]

private theorem basis_det_replace_col {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (U : Basis ι ℝ W) (i : ι) (y : W) (c : ι → ℤ)
    (hy : y = ∑ j : ι, (c j : ℝ) • U j) :
    U.det (fun j ↦ if j = i then y else U j) = (c i : ℝ) := by
  let b : ι → W := fun j ↦ if j = i then y else U j
  have hmat : U.toMatrix b =
      (1 : Matrix ι ι ℝ).updateCol i
        (fun r ↦ ∑ j, (c j : ℝ) • (1 : Matrix ι ι ℝ) r j) := by
    ext r k
    rw [Basis.toMatrix_apply]
    by_cases hki : k = i
    · subst hki
      rw [Matrix.updateCol_self]
      simp only [b, ↓reduceIte]
      change U.repr y r = _
      rw [hy, map_sum, sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, Basis.repr_self, smul_apply, smul_eq_mul, Finsupp.single_apply,
        Matrix.one_apply]
      by_cases hrj : r = j
      · subst hrj; simp
      · simp [hrj]
    · rw [Matrix.updateCol_ne hki]
      have hbk : b k = U k := by simp [b, hki]
      rw [hbk, Basis.repr_self]
      by_cases hrk : r = k
      · subst hrk; simp
      · simp [Finsupp.single_eq_of_ne hrk, hrk]
  rw [Basis.det_apply, hmat, Matrix.det_updateCol_sum, Matrix.det_one, smul_eq_mul, mul_one]

private theorem exists_drop_dim_of_succ_not_isProper {G : Type*} [AddCommGroup G]
    [IsAddTorsionFree G] (m : ℕ) (base : G) (step : Fin (m + 1) → G)
    (length : Fin (m + 1) → ℕ) (hlen : ∀ j, 1 ≤ length j)
    (hnot : ¬ (⟨m + 1, base, step, length⟩ : GeneralizedProgression G).IsProper) :
    ∃ P' : GeneralizedProgression G,
      (⟨m + 1, base, step, length⟩ : GeneralizedProgression G).toFinset ⊆ P'.toFinset ∧
      P'.dim < m + 1 ∧
      P'.volume ≤
        singleStepCompressionBound (m + 1) *
          (⟨m + 1, base, step, length⟩ : GeneralizedProgression G).volume := by
  let P : GeneralizedProgression G := ⟨m + 1, base, step, length⟩
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let e : OrthonormalBasis (Fin (m + 1)) ℝ E := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  obtain ⟨b', hb'_ne, hb'_prim, hb'_bd, hb'_sum⟩ :=
    exists_primitive_relation m base step length hnot
  obtain ⟨bZ, hbZ0⟩ := exists_basis_complement_of_primitive b' hb'_ne hb'_prim
  let b'_R : E := toEuclid (m + 1) b'
  have hb'_R_ne : b'_R ≠ 0 := fun h0 ↦ hb'_ne <| funext fun j ↦ by
    have hj : b'_R j = 0 := by rw [h0]; rfl
    exact Int.cast_eq_zero.mp hj
  have hnb'_pos : 0 < ‖b'_R‖ := norm_pos_iff.mpr hb'_R_ne
  let u_b : E := ‖b'_R‖⁻¹ • b'_R
  have hu_b_norm : ‖u_b‖ = 1 := norm_smul_inv_norm hb'_R_ne
  have hu_b_ne : u_b ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_b_norm]; exact one_ne_zero)
  have hb'_eq_smul : b'_R = ‖b'_R‖ • u_b := by
    rw [smul_smul, mul_inv_cancel₀ hnb'_pos.ne', one_smul]
  let W : Submodule ℝ E := (ℝ ∙ u_b)ᗮ
  have : Fact (Module.finrank ℝ E = m + 1) := ⟨finrank_euclideanSpace_fin⟩
  let o_W : OrthonormalBasis (Fin m) ℝ W :=
    OrthonormalBasis.fromOrthogonalSpanSingleton m hu_b_ne
  have hmW : Module.finrank ℝ W = m := Submodule.finrank_orthogonal_span_singleton hu_b_ne
  let o_E_vec : Fin (m + 1) → E := Fin.cases u_b (fun i ↦ (o_W i : E))
  have ho_E_ortho : Orthonormal ℝ o_E_vec := by
    rw [orthonormal_iff_ite]
    intro i j
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero =>
        simp only [o_E_vec, Fin.cases_zero, ↓reduceIte, real_inner_self_eq_norm_sq, hu_b_norm,
          one_pow]
      | succ k =>
        simp only [o_E_vec, Fin.cases_zero, Fin.cases_succ]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.succ_ne_zero _).symm)]
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (o_W k).property
    | succ i' =>
      induction j using Fin.cases with
      | zero =>
        simp only [o_E_vec, Fin.cases_succ, Fin.cases_zero, Fin.succ_ne_zero, ↓reduceIte]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (o_W i').property
      | succ j' =>
        simp only [o_E_vec, Fin.cases_succ, Fin.succ_inj]
        change ⟪o_W i', o_W j'⟫ = if i' = j' then 1 else 0
        exact orthonormal_iff_ite.mp o_W.orthonormal i' j'
  have ho_E_span : ⊤ ≤ Submodule.span ℝ (Set.range o_E_vec) := by
    have hcard : Fintype.card (Fin (m + 1)) = Module.finrank ℝ E := by
      rw [Fintype.card_fin, finrank_euclideanSpace_fin]
    let b_tmp :=
      basisOfLinearIndependentOfCardEqFinrank' o_E_vec ho_E_ortho.linearIndependent hcard
    have hb_coe : ⇑b_tmp = o_E_vec :=
      coe_basisOfLinearIndependentOfCardEqFinrank' o_E_vec ho_E_ortho.linearIndependent hcard
    rw [← hb_coe]
    exact b_tmp.span_eq.ge
  let o_E : OrthonormalBasis (Fin (m + 1)) ℝ E := OrthonormalBasis.mk ho_E_ortho ho_E_span
  have ho_E_coe : ⇑o_E = o_E_vec := OrthonormalBasis.coe_mk ho_E_ortho ho_E_span
  let π_W : E →L[ℝ] W := W.orthogonalProjectionOnto
  have hπ_b' : π_W b'_R = 0 := by
    rw [hb'_eq_smul, map_smul]
    change ‖b'_R‖ • W.orthogonalProjectionOnto u_b = 0
    rw [Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero, smul_zero]
  let B_vec : Fin (m + 1) → E := fun k ↦ toEuclid (m + 1) (bZ k)
  let v_W : Fin m → W := fun i ↦ π_W (B_vec i.succ)
  have hdet_factor : o_E.toBasis.det B_vec = ‖b'_R‖ * o_W.toBasis.det v_W := by
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := o_E.toBasis.toMatrix B_vec
    have hM00 : M 0 0 = ‖b'_R‖ := by
      simp only [M, Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, ho_E_coe, o_E_vec, Fin.cases_zero, B_vec, hbZ0]
      change ⟪u_b, b'_R⟫ = ‖b'_R‖
      conv_lhs => rw [hb'_eq_smul]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu_b_norm, one_pow, mul_one]
    have hM_succ0 : ∀ j : Fin m, M j.succ 0 = 0 := fun j ↦ by
      simp only [M, Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, ho_E_coe, o_E_vec, Fin.cases_succ, B_vec, hbZ0]
      change ⟪(o_W j : E), b'_R⟫ = 0
      conv_lhs => rw [hb'_eq_smul]
      rw [real_inner_smul_right,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (o_W j).property, mul_zero]
    have hM_sub : M.submatrix Fin.succ Fin.succ = o_W.toBasis.toMatrix v_W := by
      ext j i
      simp only [Matrix.submatrix_apply, M, Basis.toMatrix_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, ho_E_coe,
        o_E_vec, Fin.cases_succ, v_W]
      exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (o_W j) (B_vec i.succ)).symm
    rw [Basis.det_apply]
    change M.det = _
    rw [Matrix.det_succ_column_zero M, Fin.sum_univ_succ]
    have htail : ∑ j : Fin m, (-1) ^ (j.succ : ℕ) * M j.succ 0 *
        Matrix.det (M.submatrix j.succ.succAbove Fin.succ) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hM_succ0 j, mul_zero, zero_mul]
    rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul, hM00, Fin.succAbove_zero, hM_sub,
      ← Basis.det_apply]
  have hdet_E_abs : |o_E.toBasis.det B_vec| = 1 := by
    have hsq : |o_E.toBasis.det B_vec| ^ 2 = 1 := by
      have h1 := o_E.det_gram_eq_norm_det_sq B_vec
      have h2 := e.det_gram_eq_norm_det_sq B_vec
      simp only [Real.norm_eq_abs, RCLike.ofReal_real_eq_id, id_eq] at h1 h2
      rw [← h1, h2, abs_det_toEuclid_basis bZ, one_pow]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [abs_nonneg (o_E.toBasis.det B_vec)])
  have hdet_W_abs : |o_W.toBasis.det v_W| = 1 / ‖b'_R‖ := by
    have hmul : ‖b'_R‖ * |o_W.toBasis.det v_W| = 1 := by
      rw [← abs_of_pos hnb'_pos, ← abs_mul, ← hdet_factor, hdet_E_abs]
    rw [eq_one_div_of_mul_eq_one_right hmul]
  have hdet_W_unit : IsUnit (o_W.toBasis.det v_W) := by
    refine Ne.isUnit ?_
    intro hz
    rw [hz, abs_zero] at hdet_W_abs
    have hpos : 0 < 1 / ‖b'_R‖ := one_div_pos.mpr hnb'_pos
    linarith
  have hv_W_basis : LinearIndependent ℝ v_W ∧ Submodule.span ℝ (Set.range v_W) = ⊤ :=
    (o_W.toBasis.is_basis_iff_det).mpr hdet_W_unit
  let bW : Basis (Fin m) ℝ W := Basis.mk hv_W_basis.1 hv_W_basis.2.ge
  have hbW_coe : ⇑bW = v_W := Basis.coe_mk hv_W_basis.1 hv_W_basis.2.ge
  let Λ : Submodule ℤ W := Submodule.span ℤ (Set.range bW)
  have hcov_Λ : ZLattice.covolume Λ MeasureTheory.volume = 1 / ‖b'_R‖ := by
    let bΛ : Basis (Fin m) ℤ Λ := bW.restrictScalars ℤ
    rw [ZLattice.covolume_eq_det_mul_measureReal Λ MeasureTheory.volume bΛ o_W.toBasis,
      o_W.volume_real_fundamentalDomain, mul_one]
    have hcomp : ((↑) ∘ bΛ : Fin m → W) = v_W := funext fun i ↦ by
      rw [Function.comp_apply, Basis.restrictScalars_apply, hbW_coe]
    rw [hcomp, hdet_W_abs]
  let B_R : ConvexBody E := coordBoxBody (m + 1) length
  have hB0 : (0 : E) ∈ interior (B_R : Set E) := zero_mem_interior_coordBoxBody hlen
  let K : ConvexBody W := B_R.map π_W
  have hπ_surj : Function.Surjective π_W := fun y ↦
    ⟨(y : E), Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y⟩
  have hK0 : (0 : W) ∈ interior (K : Set W) := by
    have hopen : IsOpen (π_W '' interior (B_R : Set E)) :=
      (π_W.toLinearMap.isOpenMap_of_finiteDimensional hπ_surj) _ isOpen_interior
    refine mem_interior.mpr ⟨π_W '' interior (B_R : Set E), ?_, hopen,
      ⟨0, hB0, map_zero π_W⟩⟩
    rintro y ⟨x, hx, rfl⟩
    rw [ConvexBody.coe_map]
    exact ⟨x, interior_subset hx, rfl⟩
  have hKs : ∀ y ∈ K, -y ∈ K := by
    intro y hy
    rw [ConvexBody.mem_map] at hy ⊢
    obtain ⟨x, hx, rfl⟩ := hy
    refine ⟨-x, fun j ↦ ?_, map_neg π_W x⟩
    rw [WithLp.ofLp_neg, Pi.neg_apply, abs_neg]
    exact hx j
  have hvol_K : ‖b'_R‖ * MeasureTheory.volume.real (K : Set W) ≤
      3 ^ (m + 1) * (P.volume : ℝ) := by
    let S : Set E := {z : E | ∀ j, |z j| ≤ (3 / 2 : ℝ) * (length j : ℝ)}
    have hS_comp : IsCompact S :=
      isCompact_boxSet (m + 1) fun j ↦ (3 / 2 : ℝ) * (length j : ℝ)
    have hS_null : MeasureTheory.NullMeasurableSet S MeasureTheory.volume :=
      hS_comp.isClosed.measurableSet.nullMeasurableSet
    have hslice : ENNReal.ofReal ‖b'_R‖ * MeasureTheory.volume (K : Set W) ≤
        MeasureTheory.volume S := by
      rw [TauCeti.volume_eq_lintegral_volume_lineSection u_b hu_b_norm hS_null]
      have hK_meas : MeasurableSet (K : Set W) := K.isCompact.measurableSet
      rw [← MeasureTheory.lintegral_indicator_const hK_meas]
      refine MeasureTheory.lintegral_mono fun y ↦ ?_
      by_cases hy : y ∈ (K : Set W)
      · rw [Set.indicator_of_mem hy]
        obtain ⟨x, hx, hxy⟩ := (ConvexBody.mem_map).mp hy
        have hdiff_mem : x - (y : E) ∈ ℝ ∙ u_b := by
          have hsub : x - W.starProjection x ∈ Wᗮ := W.sub_starProjection_mem_orthogonal x
          have hW_perp : Wᗮ = ℝ ∙ u_b := Submodule.orthogonal_orthogonal (ℝ ∙ u_b)
          have hy_eq : (y : E) = W.starProjection x := by
            rw [← hxy]; rfl
          rw [hW_perp] at hsub
          rw [hy_eq]
          exact hsub
        obtain ⟨t₀, ht₀⟩ := Submodule.mem_span_singleton.mp hdiff_mem
        have hx_eq : (y : E) + t₀ • u_b = x := by rw [ht₀]; abel
        have hshift := TauCeti.volume_lineSection_add_smul u_b S (y : E) t₀
        rw [hx_eq] at hshift
        rw [← hshift]
        have hIcc_sub : Set.Icc (-(‖b'_R‖ / 2)) (‖b'_R‖ / 2) ⊆
            {t : ℝ | x + t • u_b ∈ S} := fun t ht j ↦ by
          have htu : t • u_b = (t / ‖b'_R‖) • b'_R := by
            simp only [u_b, smul_smul, div_eq_mul_inv]
          have ht_bd : |t / ‖b'_R‖| ≤ 1 / 2 := by
            rw [abs_div, abs_of_pos hnb'_pos, div_le_iff₀ hnb'_pos]
            have ht' := Set.mem_Icc.mp ht
            rw [abs_le]
            constructor <;> linarith
          have hcomp : (x + t • u_b) j = x j + (t / ‖b'_R‖) * (b' j : ℝ) := by
            rw [htu]; rfl
          rw [hcomp]
          have hxj : |x j| ≤ (length j : ℝ) := hx j
          have hbj : |(b' j : ℝ)| ≤ (length j : ℝ) := by exact_mod_cast hb'_bd j
          calc
            |x j + (t / ‖b'_R‖) * (b' j : ℝ)| ≤ |x j| + |(t / ‖b'_R‖) * (b' j : ℝ)| :=
              abs_add_le _ _
            _ = |x j| + |t / ‖b'_R‖| * |(b' j : ℝ)| := by rw [abs_mul]
            _ ≤ (length j : ℝ) + (1 / 2 : ℝ) * (length j : ℝ) :=
              add_le_add hxj (mul_le_mul ht_bd hbj (abs_nonneg _) (by positivity))
            _ = (3 / 2 : ℝ) * (length j : ℝ) := by ring
        calc
          ENNReal.ofReal ‖b'_R‖ = ENNReal.ofReal (‖b'_R‖ / 2 - (-(‖b'_R‖ / 2))) := by
            congr 1; ring
          _ = MeasureTheory.volume (Set.Icc (-(‖b'_R‖ / 2)) (‖b'_R‖ / 2)) :=
            (Real.volume_Icc).symm
          _ ≤ MeasureTheory.volume {t : ℝ | x + t • u_b ∈ S} :=
            MeasureTheory.measure_mono hIcc_sub
      · simp [hy]
    have hS_lt_top : MeasureTheory.volume S ≠ ⊤ := hS_comp.measure_lt_top.ne
    have hreal :
        ‖b'_R‖ * MeasureTheory.volume.real (K : Set W) ≤ MeasureTheory.volume.real S := by
      have h1 := ENNReal.toReal_mono hS_lt_top hslice
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnb'_pos.le,
        ← MeasureTheory.measureReal_def, ← MeasureTheory.measureReal_def] at h1
    refine hreal.trans ?_
    simpa [P, volume_def] using volume_scaled_coordBoxBody_le (m + 1) length
  have hvol_K_cov : MeasureTheory.volume.real (K : Set W) ≤
      3 ^ (m + 1) * (P.volume : ℝ) * ZLattice.covolume Λ MeasureTheory.volume := by
    rw [hcov_Λ, mul_one_div, le_div_iff₀ hnb'_pos,
      mul_comm (MeasureTheory.volume.real (K : Set W))]
    exact hvol_K
  let lam : Fin (Module.finrank ℝ W) → ℝ := ZLattice.successiveMin Λ K
  have hlam_pos : ∀ i, 0 < lam i := fun i ↦ ZLattice.successiveMin_pos Λ hK0 i
  have hlam_le_one : ∀ i, lam i ≤ 1 := fun i ↦ by
    rw [ZLattice.successiveMin_le_iff_finrank Λ hK0 zero_le_one]
    have hsub_span : ⊤ ≤ Submodule.span ℝ ((Λ : Set W) ∩ (1 : ℝ) • (K : Set W)) := by
      have hspan_top : Submodule.span ℝ (Set.range fun j : Fin (m + 1) ↦ π_W (e j)) = ⊤ := by
        change Submodule.span ℝ (Set.range (π_W.toLinearMap ∘ e)) = ⊤
        rw [Set.range_comp, ← Submodule.map_span]
        have he_top : Submodule.span ℝ (Set.range e) = ⊤ := e.toBasis.span_eq
        rw [he_top, Submodule.map_top]
        exact LinearMap.range_eq_top.mpr hπ_surj
      refine hspan_top.ge.trans (Submodule.span_mono ?_)
      rintro _ ⟨j, rfl⟩
      refine ⟨?_, ?_⟩
      · change π_W (e j) ∈ Λ
        have hrepr : Pi.single j (1 : ℤ) =
            ∑ k : Fin (m + 1), bZ.repr (Pi.single j (1 : ℤ)) k • bZ k :=
          (bZ.sum_repr _).symm
        have he_eq : e j = ∑ k : Fin (m + 1),
            (bZ.repr (Pi.single j (1 : ℤ)) k : ℝ) • B_vec k := by
          conv_lhs => rw [← toEuclid_single (m + 1) j, hrepr, toEuclid_sum]
        rw [he_eq, map_sum, Fin.sum_univ_succ]
        have h0 : π_W ((bZ.repr (Pi.single j (1 : ℤ)) 0 : ℝ) • B_vec 0) = 0 := by
          rw [map_smul]
          have hB0 : B_vec 0 = b'_R := by simp [B_vec, hbZ0, b'_R]
          rw [hB0, hπ_b', smul_zero]
        rw [h0, zero_add]
        refine Submodule.sum_mem Λ fun k _ ↦ ?_
        rw [map_smul, Int.cast_smul_eq_zsmul ℝ]
        exact Λ.smul_mem _ (Submodule.subset_span ⟨k, by simp [hbW_coe, v_W]⟩)
      · rw [one_smul, ConvexBody.coe_map]
        refine ⟨e j, fun k ↦ ?_, rfl⟩
        rw [EuclideanSpace.basisFun_apply]
        rcases eq_or_ne k j with rfl | hkj
        · have hk1 : (1 : ℝ) ≤ (length k : ℝ) := by exact_mod_cast hlen k
          simpa [EuclideanSpace.single] using hk1
        · simp [EuclideanSpace.single, hkj]
    have hfin_eq : Module.finrank ℝ (Submodule.span ℝ ((Λ : Set W) ∩ (1 : ℝ) • (K : Set W))) =
        Module.finrank ℝ W := by
      rw [top_le_iff.mp hsub_span, finrank_top]
    rw [hfin_eq]
    exact i.isLt
  obtain ⟨u, hu⟩ := ZLattice.exists_basis_mem_smul_successiveMin Λ hK0 hKs
  let U : Basis (Fin (Module.finrank ℝ W)) ℝ W := u.ofZLatticeBasis ℝ Λ
  have hU_coe : ∀ i, U i = (u i : W) := fun i ↦ u.ofZLatticeBasis_apply ℝ Λ i
  have hc_bound : ∀ {y : W} (hyK : y ∈ (K : Set W)) (hyΛ : y ∈ Λ)
      (i : Fin (Module.finrank ℝ W)),
      |(u.repr ⟨y, hyΛ⟩ i : ℝ)| ≤ ((Module.finrank ℝ W).factorial : ℝ) ^ 2 / lam i := by
    intro y hyK hyΛ i
    let c : Fin (Module.finrank ℝ W) → ℤ := fun j ↦ u.repr ⟨y, hyΛ⟩ j
    change |(c i : ℝ)| ≤ _
    rcases eq_or_ne (c i) 0 with hci0 | hci_ne
    · rw [hci0, Int.cast_zero, abs_zero]
      exact div_nonneg (sq_nonneg _) (hlam_pos i).le
    · let b : Fin (Module.finrank ℝ W) → W := fun j ↦ if j = i then y else (u j : W)
      have hy_exp : y = ∑ j, (c j : ℝ) • U j := by
        have hsum := congr_arg Subtype.val (u.sum_repr ⟨y, hyΛ⟩).symm
        change y = (∑ j, u.repr ⟨y, hyΛ⟩ j • u j : Λ) at hsum
        rw [Submodule.coe_sum] at hsum
        rw [hsum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [coe_smul_of_tower, Int.cast_smul_eq_zsmul ℝ, hU_coe j]
      have hU_det : U.det b = (c i : ℝ) := by
        have hb_eq : b = fun j ↦ if j = i then y else U j := funext fun j ↦ by
          simp only [b, hU_coe]
        rw [hb_eq]
        exact basis_det_replace_col U i y c hy_exp
      have hb_unit : IsUnit (U.det b) := by
        rw [hU_det]
        exact (Int.cast_ne_zero.mpr hci_ne).isUnit
      have hb_basis : LinearIndependent ℝ b ∧ Submodule.span ℝ (Set.range b) = ⊤ :=
        (U.is_basis_iff_det).mpr hb_unit
      let B_w : Basis (Fin (Module.finrank ℝ W)) ℝ W := Basis.mk hb_basis.1 hb_basis.2.ge
      have hB_w_coe : ⇑B_w = b := Basis.coe_mk hb_basis.1 hb_basis.2.ge
      let L' : Submodule ℤ W := Submodule.span ℤ (Set.range B_w)
      have hcov_Λ_U : ZLattice.covolume Λ MeasureTheory.volume =
          MeasureTheory.volume.real (ZSpan.fundamentalDomain U) := by
        rw [ZLattice.covolume_eq_det_mul_measureReal Λ MeasureTheory.volume u U]
        have hcomp : ((↑) ∘ u : Fin (Module.finrank ℝ W) → W) = ⇑U :=
          funext fun j ↦ (hU_coe j).symm
        rw [hcomp, Basis.det_self, abs_one, one_mul]
      have hcov_L' : ZLattice.covolume L' MeasureTheory.volume =
          |(c i : ℝ)| * ZLattice.covolume Λ MeasureTheory.volume := by
        let bL' : Basis (Fin (Module.finrank ℝ W)) ℤ L' := B_w.restrictScalars ℤ
        rw [ZLattice.covolume_eq_det_mul_measureReal L' MeasureTheory.volume bL' U, hcov_Λ_U]
        have hcomp : ((↑) ∘ bL' : Fin (Module.finrank ℝ W) → W) = b := funext fun j ↦ by
          rw [Function.comp_apply, Basis.restrictScalars_apply, hB_w_coe]
        rw [hcomp, hU_det]
      let M : Fin (Module.finrank ℝ W) → ℝ := fun j ↦ max 1 ((((j : ℕ) : ℝ) + 1) / 2)
      let a : Fin (Module.finrank ℝ W) → ℝ := fun j ↦ if j = i then 1 else M j * lam j
      have ha_nn : ∀ j, 0 ≤ a j := fun j ↦ by
        by_cases hji : j = i
        · simp [a, hji]
        · simp only [a, ite_eq_right_iff.mpr fun h ↦ absurd h hji, M]
          exact mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (hlam_pos j).le
      have hB_mem : ∀ j, B_w j ∈ a j • (K : Set W) := fun j ↦ by
        rw [hB_w_coe]
        by_cases hji : j = i
        · subst hji
          simpa [b, a] using hyK
        · simpa [b, a, hji, M] using hu j
      have hmink_low := ZLattice.two_pow_div_factorial_mul_covolume_le_prod_mul_measure L'
        MeasureTheory.volume K.convex (interior_subset hK0) hKs B_w
        (fun j ↦ Submodule.subset_span ⟨j, rfl⟩) ha_nn hB_mem
      have hmink_low_real :
          2 ^ Module.finrank ℝ W / ((Module.finrank ℝ W).factorial : ℝ) *
              ZLattice.covolume L' MeasureTheory.volume ≤
            (∏ j, a j) * MeasureTheory.volume.real (K : Set W) := by
        have hlt : (ENNReal.ofReal (∏ j, a j) * MeasureTheory.volume (K : Set W)) ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top K.isCompact.measure_lt_top.ne
        have h1 := ENNReal.toReal_mono hlt hmink_low
        rwa [ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ ↦ ha_nn j),
          ENNReal.toReal_ofReal
            (mul_nonneg (by positivity) (ZLattice.covolume_pos L' MeasureTheory.volume).le),
          ← MeasureTheory.measureReal_def] at h1
      have hprod_a : ∏ j, a j =
          (∏ j ∈ Finset.univ.erase i, M j) * (∏ j ∈ Finset.univ.erase i, lam j) := by
        rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i)]
        have hai : a i = 1 := by simp [a]
        rw [hai, one_mul, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [a, hji]
      have hprod_M : ∏ j ∈ Finset.univ.erase i, M j ≤ ((Module.finrank ℝ W).factorial : ℝ) := by
        have hMi : 1 ≤ M i := le_max_left _ _
        have hnn : 0 ≤ ∏ j ∈ Finset.univ.erase i, M j :=
          Finset.prod_nonneg fun j _ ↦ le_trans zero_le_one (le_max_left _ _)
        calc
          ∏ j ∈ Finset.univ.erase i, M j ≤ M i * ∏ j ∈ Finset.univ.erase i, M j :=
            le_mul_of_one_le_left hnn hMi
          _ = ∏ j : Fin (Module.finrank ℝ W), M j :=
            Finset.mul_prod_erase Finset.univ M (Finset.mem_univ i)
          _ = ((Module.finrank ℝ W).factorial : ℝ) / 2 ^ (Module.finrank ℝ W - 1) :=
            TauCeti.prod_max_one_add_one_div_two (Module.finrank ℝ W)
          _ ≤ ((Module.finrank ℝ W).factorial : ℝ) :=
            div_le_self (by positivity) (one_le_pow₀ (by norm_num))
      have hmink_up :
          (∏ j, lam j) * MeasureTheory.volume.real (K : Set W) ≤
            2 ^ Module.finrank ℝ W * ZLattice.covolume Λ MeasureTheory.volume :=
        ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume Λ
          MeasureTheory.volume hKs
      have hcomb :
          (2 ^ Module.finrank ℝ W / ((Module.finrank ℝ W).factorial : ℝ) *
              (|(c i : ℝ)| * ZLattice.covolume Λ MeasureTheory.volume)) * lam i ≤
            ((Module.finrank ℝ W).factorial : ℝ) *
              (2 ^ Module.finrank ℝ W * ZLattice.covolume Λ MeasureTheory.volume) := by
        calc
          (2 ^ Module.finrank ℝ W / ((Module.finrank ℝ W).factorial : ℝ) *
              (|(c i : ℝ)| * ZLattice.covolume Λ MeasureTheory.volume)) * lam i
            = (2 ^ Module.finrank ℝ W / ((Module.finrank ℝ W).factorial : ℝ) *
                ZLattice.covolume L' MeasureTheory.volume) * lam i := by rw [hcov_L']
          _ ≤ ((∏ j, a j) * MeasureTheory.volume.real (K : Set W)) * lam i :=
              mul_le_mul_of_nonneg_right hmink_low_real (hlam_pos i).le
          _ = (∏ j ∈ Finset.univ.erase i, M j) *
                ((lam i * ∏ j ∈ Finset.univ.erase i, lam j) *
                  MeasureTheory.volume.real (K : Set W)) := by
              rw [hprod_a]; ring
          _ = (∏ j ∈ Finset.univ.erase i, M j) *
                ((∏ j, lam j) * MeasureTheory.volume.real (K : Set W)) := by
              rw [Finset.mul_prod_erase Finset.univ lam (Finset.mem_univ i)]
          _ ≤ ((Module.finrank ℝ W).factorial : ℝ) *
                (2 ^ Module.finrank ℝ W * ZLattice.covolume Λ MeasureTheory.volume) :=
              mul_le_mul hprod_M hmink_up
                (mul_nonneg (Finset.prod_nonneg fun j _ ↦ (hlam_pos j).le)
                  MeasureTheory.measureReal_nonneg)
                (by positivity)
      have hcov_pos : 0 < ZLattice.covolume Λ MeasureTheory.volume :=
        ZLattice.covolume_pos Λ MeasureTheory.volume
      have h2_pos : (0 : ℝ) < 2 ^ Module.finrank ℝ W := by positivity
      have hfac_pos : (0 : ℝ) < ((Module.finrank ℝ W).factorial : ℝ) := by positivity
      rw [le_div_iff₀ (hlam_pos i)]
      have hdiv :
          (2 ^ Module.finrank ℝ W * ZLattice.covolume Λ MeasureTheory.volume) *
              (|(c i : ℝ)| * lam i / ((Module.finrank ℝ W).factorial : ℝ)) ≤
            (2 ^ Module.finrank ℝ W * ZLattice.covolume Λ MeasureTheory.volume) *
              ((Module.finrank ℝ W).factorial : ℝ) := by
        calc
          _ = (2 ^ Module.finrank ℝ W / ((Module.finrank ℝ W).factorial : ℝ) *
                (|(c i : ℝ)| * ZLattice.covolume Λ MeasureTheory.volume)) * lam i := by ring
          _ ≤ ((Module.finrank ℝ W).factorial : ℝ) *
                (2 ^ Module.finrank ℝ W * ZLattice.covolume Λ MeasureTheory.volume) := hcomb
          _ = _ := by ring
      have hcancel := le_of_mul_le_mul_left hdiv (mul_pos h2_pos hcov_pos)
      rwa [div_le_iff₀ hfac_pos, ← sq] at hcancel
  have hlift : ∀ i : Fin (Module.finrank ℝ W),
      ∃ z_i : Fin (m + 1) → ℤ, π_W (toEuclid (m + 1) z_i) = (u i : W) := fun i ↦ by
    have hui : (u i : W) ∈ Submodule.span ℤ (Set.range bW) := (u i).property
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hui
    obtain ⟨α, hα⟩ := hui
    have hα' : ∑ j : Fin m, α j • bW j = (u i : W) := by
      rw [← hα]
      exact (Finsupp.sum_fintype α (fun j a ↦ a • bW j) (fun _ ↦ zero_smul _ _)).symm
    refine ⟨∑ j : Fin m, α j • bZ j.succ, ?_⟩
    rw [toEuclid_sum, map_sum, ← hα']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, Int.cast_smul_eq_zsmul ℝ, hbW_coe]
  choose z hz using hlift
  let step' : Fin (Module.finrank ℝ W) → G := fun i ↦ ∑ k : Fin (m + 1), z i k • step k
  let L' : Fin (Module.finrank ℝ W) → ℕ :=
    fun i ↦ ⌊((Module.finrank ℝ W).factorial : ℝ) ^ 2 / lam i⌋₊
  let P' : GeneralizedProgression G :=
    ⟨Module.finrank ℝ W, base - ∑ i, L' i • step' i, step', fun i ↦ 2 * L' i⟩
  refine ⟨P', fun x hx ↦ ?_, hmW.symm ▸ Nat.lt_succ_self m, ?_⟩
  · obtain ⟨ℓ, hℓ, rfl⟩ := mem_toFinset.mp hx
    let ℓ_Z : Fin (m + 1) → ℤ := fun k ↦ (ℓ k : ℤ)
    let y : W := π_W (toEuclid (m + 1) ℓ_Z)
    have hyK : y ∈ (K : Set W) := by
      rw [ConvexBody.coe_map]
      refine ⟨toEuclid (m + 1) ℓ_Z, fun k ↦ ?_, rfl⟩
      simpa [B_R, coordBoxBody, ℓ_Z] using hℓ k
    have hyΛ : y ∈ Λ := by
      have hrepr : ℓ_Z = ∑ k : Fin (m + 1), bZ.repr ℓ_Z k • bZ k := (bZ.sum_repr ℓ_Z).symm
      have hy_eq : y = ∑ k : Fin (m + 1), (bZ.repr ℓ_Z k : ℝ) • π_W (B_vec k) := by
        dsimp only [y]
        conv_lhs => rw [hrepr, toEuclid_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul]
      rw [hy_eq, Fin.sum_univ_succ]
      have h0 : (bZ.repr ℓ_Z 0 : ℝ) • π_W (B_vec 0) = 0 := by
        have hB0 : B_vec 0 = b'_R := by simp [B_vec, hbZ0, b'_R]
        rw [hB0, hπ_b', smul_zero]
      rw [h0, zero_add]
      exact Submodule.sum_mem Λ fun j _ ↦ by
        rw [Int.cast_smul_eq_zsmul ℝ]
        exact Λ.smul_mem _ (Submodule.subset_span ⟨j, by simp [hbW_coe, v_W]⟩)
    let c : Fin (Module.finrank ℝ W) → ℤ := fun i ↦ u.repr ⟨y, hyΛ⟩ i
    have hc_le : ∀ i, |c i| ≤ (L' i : ℤ) := fun i ↦ by
      have hcast : ((c i).natAbs : ℝ) = |(c i : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have hnat : (c i).natAbs ≤ L' i := by
        rw [← Nat.cast_le (α := ℝ)]
        have h1 : ((c i).natAbs : ℝ) ≤ ((Module.finrank ℝ W).factorial : ℝ) ^ 2 / lam i :=
          hcast ▸ hc_bound hyK hyΛ i
        exact Nat.cast_le.mpr
          ((Nat.le_floor_iff (div_nonneg (sq_nonneg _) (hlam_pos i).le)).mpr h1)
      rw [Int.abs_eq_natAbs]
      exact Int.ofNat_le.mpr hnat
    let δ : Fin (m + 1) → ℤ := ℓ_Z - ∑ i, c i • z i
    have hδ_proj : π_W (toEuclid (m + 1) δ) = 0 := by
      have hy_sum : y = ∑ i, c i • (u i : W) := by
        have hsum := congr_arg Subtype.val (u.sum_repr ⟨y, hyΛ⟩)
        rw [Submodule.coe_sum] at hsum
        exact hsum.symm
      dsimp only [δ]
      rw [map_sub, toEuclid_sum, map_sub, map_sum]
      have hsub_sum : ∑ i, π_W ((c i : ℝ) • toEuclid (m + 1) (z i)) = y := by
        rw [hy_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, Int.cast_smul_eq_zsmul ℝ, hz i]
      change y - ∑ i, π_W ((c i : ℝ) • toEuclid (m + 1) (z i)) = 0
      rw [hsub_sum, sub_self]
    have hδ_span : ∃ d₀ : ℤ, δ = d₀ • b' := by
      have hrepr : δ = ∑ k : Fin (m + 1), bZ.repr δ k • bZ k := (bZ.sum_repr δ).symm
      have hproj_exp : ∑ j : Fin m, (bZ.repr δ j.succ : ℝ) • v_W j = 0 := by
        have h0 := hδ_proj
        conv_lhs at h0 => rw [hrepr, toEuclid_sum, map_sum, Fin.sum_univ_succ]
        have hb0 : π_W ((bZ.repr δ 0 : ℝ) • toEuclid (m + 1) (bZ 0)) = 0 := by
          rw [hbZ0, map_smul]
          change (bZ.repr δ 0 : ℝ) • π_W b'_R = 0
          rw [hπ_b', smul_zero]
        rw [hb0, zero_add] at h0
        simpa [v_W, B_vec, map_smul] using h0
      have hd_zero : ∀ j : Fin m, bZ.repr δ j.succ = 0 := fun j ↦ by
        have hj := Fintype.linearIndependent_iff.mp hv_W_basis.1
          (fun j ↦ (bZ.repr δ j.succ : ℝ)) hproj_exp j
        exact Int.cast_eq_zero.mp hj
      refine ⟨bZ.repr δ 0, ?_⟩
      conv_lhs => rw [hrepr, Fin.sum_univ_succ, hbZ0]
      simp [hd_zero]
    let evalG : (Fin (m + 1) → ℤ) →+ G :=
      { toFun := fun a ↦ ∑ k : Fin (m + 1), a k • step k
        map_zero' := by simp
        map_add' := fun a b ↦ by simp [add_smul, Finset.sum_add_distrib] }
    have hevalG_b' : evalG b' = 0 := hb'_sum
    have hevalG_δ : evalG δ = 0 := by
      obtain ⟨d₀, hd₀⟩ := hδ_span
      rw [hd₀]
      change ∑ k : Fin (m + 1), (d₀ * b' k) • step k = 0
      simp_rw [mul_smul, ← Finset.smul_sum]
      change d₀ • evalG b' = 0
      rw [hevalG_b', smul_zero]
    have heval_eq : P.eval ℓ = base + ∑ i, c i • step' i := by
      have hℓ_ev : P.eval ℓ = base + evalG ℓ_Z := by
        dsimp only [P]
        rw [eval_def]
        simp [evalG, ℓ_Z, natCast_zsmul]
      have hz_ev : ∀ i, evalG (z i) = step' i := fun _ ↦ rfl
      have hδ_ev : evalG ℓ_Z = ∑ i, c i • step' i := by
        have hsub : evalG ℓ_Z - evalG (∑ i, c i • z i) = 0 := by
          rw [← map_sub]; exact hevalG_δ
        rw [sub_eq_zero] at hsub
        rw [hsub, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsm : evalG (c i • z i) = c i • evalG (z i) := by
          change ∑ k : Fin (m + 1), (c i * z i k) • step k = _
          simp_rw [mul_smul, ← Finset.smul_sum]
          rfl
        rw [hsm, hz_ev i]
      rw [hℓ_ev, hδ_ev]
    let ℓ' : Fin (Module.finrank ℝ W) → ℕ := fun i ↦ (c i + (L' i : ℤ)).toNat
    have hℓ'_bd : ∀ i, ℓ' i ≤ 2 * L' i := fun i ↦ by
      have hi := abs_le.mp (hc_le i)
      dsimp only [ℓ']
      omega
    have hℓ'_cast : ∀ i, (ℓ' i : ℤ) = c i + (L' i : ℤ) := fun i ↦ by
      have hi := abs_le.mp (hc_le i)
      dsimp only [ℓ']
      omega
    refine mem_toFinset.mpr ⟨ℓ', hℓ'_bd, ?_⟩
    rw [heval_eq]
    simp only [P', eval_def]
    have hsum_cast :
        ∑ i, ℓ' i • step' i = ∑ i, c i • step' i + ∑ i, L' i • step' i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← natCast_zsmul, ← natCast_zsmul, hℓ'_cast i, add_smul]
    rw [hsum_cast]
    abel
  · have hmink_low :=
      ZLattice.two_pow_div_factorial_mul_covolume_le_prod_successiveMin_mul_measureReal
        Λ MeasureTheory.volume hK0 hKs
    have hprod_pos : 0 < ∏ i, lam i := Finset.prod_pos fun i _ ↦ hlam_pos i
    have hcov_pos : 0 < ZLattice.covolume Λ MeasureTheory.volume :=
      ZLattice.covolume_pos Λ MeasureTheory.volume
    have hK_pos : 0 < MeasureTheory.volume.real (K : Set W) := by
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK0)
      have hb_pos : 0 < MeasureTheory.volume.real (Metric.ball (0 : W) r) := by
        rw [MeasureTheory.measureReal_def]
        exact ENNReal.toReal_pos
          (Metric.measure_ball_pos MeasureTheory.volume (0 : W) hr).ne'
          Metric.isBounded_ball.measure_lt_top.ne
      exact hb_pos.trans_le (MeasureTheory.measureReal_mono hball K.isCompact.measure_lt_top.ne)
    have hprod_inv :
        (∏ i, lam i)⁻¹ ≤
          ((Module.finrank ℝ W).factorial : ℝ) / 2 ^ Module.finrank ℝ W *
            (MeasureTheory.volume.real (K : Set W) /
              ZLattice.covolume Λ MeasureTheory.volume) := by
      rw [inv_le_iff_one_le_mul₀ hprod_pos]
      have h2_pos : (0 : ℝ) < 2 ^ Module.finrank ℝ W := by positivity
      have hfac_pos : (0 : ℝ) < ((Module.finrank ℝ W).factorial : ℝ) := by positivity
      calc
        1 = ((2 ^ Module.finrank ℝ W / ((Module.finrank ℝ W).factorial : ℝ) *
                ZLattice.covolume Λ MeasureTheory.volume) /
                MeasureTheory.volume.real (K : Set W)) *
              (((Module.finrank ℝ W).factorial : ℝ) / 2 ^ Module.finrank ℝ W *
                (MeasureTheory.volume.real (K : Set W) /
                  ZLattice.covolume Λ MeasureTheory.volume)) := by
          field_simp [hK_pos.ne', hcov_pos.ne', h2_pos.ne', hfac_pos.ne']
        _ ≤ (∏ i, lam i) *
              (((Module.finrank ℝ W).factorial : ℝ) / 2 ^ Module.finrank ℝ W *
                (MeasureTheory.volume.real (K : Set W) /
                  ZLattice.covolume Λ MeasureTheory.volume)) := by
          gcongr
          exact (div_le_iff₀ hK_pos).mpr hmink_low
        _ = _ := by ring
    have hvol_real :
        (P'.volume : ℝ) ≤
          (singleStepCompressionBound (m + 1) : ℝ) * (P.volume : ℝ) := by
      have hP'v : (P'.volume : ℝ) = ∏ i : Fin (Module.finrank ℝ W), (2 * (L' i : ℝ) + 1) := by
        simp only [P', volume_def, Nat.cast_prod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_one]
      have hfactor : ∀ i : Fin (Module.finrank ℝ W),
          2 * (L' i : ℝ) + 1 ≤
            (2 * ((Module.finrank ℝ W).factorial : ℝ) ^ 2 + 1) * (lam i)⁻¹ := fun i ↦ by
        have hfl : (L' i : ℝ) ≤ ((Module.finrank ℝ W).factorial : ℝ) ^ 2 / lam i :=
          Nat.floor_le (div_nonneg (sq_nonneg _) (hlam_pos i).le)
        have hlam1 : 1 ≤ (lam i)⁻¹ := one_le_inv₀ (hlam_pos i) |>.mpr (hlam_le_one i)
        calc
          2 * (L' i : ℝ) + 1 ≤ 2 * (((Module.finrank ℝ W).factorial : ℝ) ^ 2 / lam i) + 1 := by
            linarith
          _ = 2 * ((Module.finrank ℝ W).factorial : ℝ) ^ 2 * (lam i)⁻¹ + 1 := by
            rw [div_eq_mul_inv]; ring
          _ ≤ 2 * ((Module.finrank ℝ W).factorial : ℝ) ^ 2 * (lam i)⁻¹ + (lam i)⁻¹ := by
            linarith
          _ = (2 * ((Module.finrank ℝ W).factorial : ℝ) ^ 2 + 1) * (lam i)⁻¹ := by ring
      have hbound_prod :
          (P'.volume : ℝ) ≤
            (2 * ((Module.finrank ℝ W).factorial : ℝ) ^ 2 + 1) ^ Module.finrank ℝ W *
              (∏ i, lam i)⁻¹ := by
        rw [hP'v]
        calc
          ∏ i : Fin (Module.finrank ℝ W), (2 * (L' i : ℝ) + 1)
            ≤ ∏ i : Fin (Module.finrank ℝ W),
                ((2 * ((Module.finrank ℝ W).factorial : ℝ) ^ 2 + 1) * (lam i)⁻¹) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hfactor i
          _ = (∏ _i : Fin (Module.finrank ℝ W),
                (2 * ((Module.finrank ℝ W).factorial : ℝ) ^ 2 + 1)) *
                (∏ i : Fin (Module.finrank ℝ W), (lam i)⁻¹) :=
              Finset.prod_mul_distrib
          _ = (2 * ((Module.finrank ℝ W).factorial : ℝ) ^ 2 + 1) ^ Module.finrank ℝ W *
                (∏ i, lam i)⁻¹ := by
              rw [Finset.prod_const, Finset.card_fin, Finset.prod_inv_distrib]
      have hratio : MeasureTheory.volume.real (K : Set W) /
            ZLattice.covolume Λ MeasureTheory.volume ≤
          3 ^ (m + 1) * (P.volume : ℝ) :=
        (div_le_iff₀ hcov_pos).mpr hvol_K_cov
      have h2pow : 1 ≤ (2 : ℝ) ^ Module.finrank ℝ W := one_le_pow₀ (by norm_num)
      calc
        (P'.volume : ℝ) ≤
            (2 * ((Module.finrank ℝ W).factorial : ℝ) ^ 2 + 1) ^ Module.finrank ℝ W *
              (∏ i, lam i)⁻¹ := hbound_prod
        _ ≤ (2 * ((Module.finrank ℝ W).factorial : ℝ) ^ 2 + 1) ^ Module.finrank ℝ W *
              (((Module.finrank ℝ W).factorial : ℝ) / 2 ^ Module.finrank ℝ W *
                (MeasureTheory.volume.real (K : Set W) /
                  ZLattice.covolume Λ MeasureTheory.volume)) :=
            mul_le_mul_of_nonneg_left hprod_inv (by positivity)
        _ ≤ (2 * ((Module.finrank ℝ W).factorial : ℝ) ^ 2 + 1) ^ Module.finrank ℝ W *
              (((Module.finrank ℝ W).factorial : ℝ) *
                (3 ^ (m + 1) * (P.volume : ℝ))) := by
            gcongr
            exact div_le_self (by positivity) h2pow
        _ = (singleStepCompressionBound (m + 1) : ℝ) * (P.volume : ℝ) := by
            rw [hmW, singleStepCompressionBound_def]
            simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
              Nat.cast_ofNat, Nat.cast_one]
            ring
    exact_mod_cast hvol_real

/-! ### Main Dimension Reduction and Proper Embedding Theorems -/

/-- **Single-step dimension reduction**: every non-proper generalized arithmetic progression `P`
in a torsion-free abelian group `G` is contained in a GAP `P'` with strictly smaller dimension
`P'.dim < P.dim` and formal volume `P'.volume ≤ singleStepCompressionBound P.dim * P.volume`. -/
theorem exists_drop_dim_of_not_isProper {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    (P : GeneralizedProgression G) (hnot : ¬ P.IsProper) :
    ∃ P' : GeneralizedProgression G,
      P.toFinset ⊆ P'.toFinset ∧
      P.toSet ⊆ P'.toSet ∧
      P'.dim < P.dim ∧
      P'.volume ≤ singleStepCompressionBound P.dim * P.volume := by
  have hsub_toSet : ∀ {P₁ P₂ : GeneralizedProgression G},
      P₁.toFinset ⊆ P₂.toFinset → P₁.toSet ⊆ P₂.toSet := by
    intro P₁ P₂ h
    rw [← coe_toFinset, ← coe_toFinset]
    exact Finset.coe_subset.mpr h
  by_cases h0 : P.dim = 0
  · exact absurd (isProper_of_dim_zero h0) hnot
  by_cases hlen0 : ∃ j : Fin P.dim, P.length j = 0
  · obtain ⟨j₀, hj₀⟩ := hlen0
    obtain ⟨P', hsub, hdim, hvol⟩ :=
      exists_drop_dim_of_length_zero P (Nat.pos_of_ne_zero h0) j₀ hj₀
    refine ⟨P', hsub, hsub_toSet hsub, hdim, ?_⟩
    rw [hvol]
    exact Nat.le_mul_of_pos_left _ (one_le_singleStepCompressionBound P.dim)
  push Not at hlen0
  have hlen1 : ∀ j : Fin P.dim, 1 ≤ P.length j := fun j ↦ Nat.pos_of_ne_zero (hlen0 j)
  by_cases h1 : P.dim = 1
  · obtain ⟨P', hsub, hdim, hvol⟩ := exists_drop_dim_of_dim_one P h1 hnot
    refine ⟨P', hsub, hsub_toSet hsub, by omega, ?_⟩
    rw [hvol]
    exact Nat.succ_le_of_lt (Nat.mul_pos (one_le_singleStepCompressionBound P.dim) P.volume_pos)
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero h0
  cases P with
  | mk dim base step length =>
    dsimp only at hm_eq hlen1 hnot ⊢
    subst hm_eq
    obtain ⟨P', hsub, hdim, hvol⟩ :=
      exists_drop_dim_of_succ_not_isProper m base step length hlen1 hnot
    exact ⟨P', hsub, hsub_toSet hsub, hdim, hvol⟩

/-- **Proper embedding of GAPs in torsion-free abelian groups**: every generalized arithmetic
progression `P` in a torsion-free abelian group `G` is contained in a proper GAP `P'` with
`P'.dim ≤ P.dim` (and `P'.dim < P.dim` whenever `¬ P.IsProper`) and formal volume
`P'.volume ≤ properCompressionBound P.dim * P.volume`. -/
theorem exists_isProper_subset_le_dim {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    (P : GeneralizedProgression G) :
    ∃ P' : GeneralizedProgression G,
      P.toFinset ⊆ P'.toFinset ∧
      P.toSet ⊆ P'.toSet ∧
      P'.IsProper ∧
      P'.dim ≤ P.dim ∧
      (¬ P.IsProper → P'.dim < P.dim) ∧
      P'.volume ≤ properCompressionBound P.dim * P.volume := by
  have hstrong : ∀ d : ℕ, ∀ Q : GeneralizedProgression G, Q.dim ≤ d →
      ∃ P' : GeneralizedProgression G,
        Q.toFinset ⊆ P'.toFinset ∧
        Q.toSet ⊆ P'.toSet ∧
        P'.IsProper ∧
        P'.dim ≤ Q.dim ∧
        (¬ Q.IsProper → P'.dim < Q.dim) ∧
        P'.volume ≤ properCompressionBound Q.dim * Q.volume := by
    intro d
    induction d with
    | zero =>
      intro Q hQd
      have hQ0 : Q.dim = 0 := Nat.eq_zero_of_le_zero hQd
      have hQprop : Q.IsProper := isProper_of_dim_zero hQ0
      refine ⟨Q, Subset.rfl, Set.Subset.rfl, hQprop, le_rfl, fun h ↦ absurd hQprop h, ?_⟩
      rw [hQ0, properCompressionBound_zero, one_mul]
    | succ d ih =>
      intro Q hQd
      by_cases hQprop : Q.IsProper
      · refine ⟨Q, Subset.rfl, Set.Subset.rfl, hQprop, le_rfl, fun h ↦ absurd hQprop h, ?_⟩
        exact Nat.le_mul_of_pos_left _ (one_le_properCompressionBound Q.dim)
      · obtain ⟨Q₁, hsub₁, _, hdim₁, hvol₁⟩ := exists_drop_dim_of_not_isProper Q hQprop
        have hQ₁_le : Q₁.dim ≤ d := by omega
        obtain ⟨P', hsub', _, hprop', hdim', _, hvol'⟩ := ih Q₁ hQ₁_le
        have hsub_fin : Q.toFinset ⊆ P'.toFinset := hsub₁.trans hsub'
        have hsub_set : Q.toSet ⊆ P'.toSet := by
          rw [← coe_toFinset, ← coe_toFinset]
          exact Finset.coe_subset.mpr hsub_fin
        have hdim_lt : P'.dim < Q.dim := hdim'.trans_lt hdim₁
        have hQ_pos : 1 ≤ Q.dim := Nat.one_le_of_lt hdim₁
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hQ_pos)
        rw [Nat.succ_eq_add_one] at hk
        have hQ₁_le_k : Q₁.dim ≤ k := by omega
        have hvol_final : P'.volume ≤ properCompressionBound Q.dim * Q.volume := by
          calc
            P'.volume ≤ properCompressionBound Q₁.dim * Q₁.volume := hvol'
            _ ≤ properCompressionBound k * (singleStepCompressionBound (k + 1) * Q.volume) :=
              Nat.mul_le_mul (properCompressionBound_mono hQ₁_le_k) (hk ▸ hvol₁)
            _ = (singleStepCompressionBound (k + 1) * properCompressionBound k) * Q.volume := by
              ring
            _ = properCompressionBound Q.dim * Q.volume := by
              rw [← properCompressionBound_succ k, hk]
        exact ⟨P', hsub_fin, hsub_set, hprop', hdim_lt.le, fun _ ↦ hdim_lt, hvol_final⟩
  exact hstrong P.dim P le_rfl

/-! ### Non-Vacuity and `2`-Torsion Sharpness Witnesses -/

/-- **Non-vacuity compression witness in `ℤ`**: the `2`-dimensional GAP `(0; 1, 2; 2, 1)` in `ℤ`
is improper with `#P₀.toFinset = 5 < 6 = P₀.volume`, and embeds into the `1`-dimensional proper
GAP `P₁ = (0; 1; 4)` of volume `5 ≤ properCompressionBound 2 * 6`. -/
theorem exists_proper_compression_int_witness :
    let P₀ : GeneralizedProgression ℤ :=
      ⟨2, 0, fun j ↦ if j = 0 then 1 else 2, fun j ↦ if j = 0 then 2 else 1⟩
    P₀.dim = 2 ∧
    ¬ P₀.IsProper ∧
    #P₀.toFinset = 5 ∧
    P₀.volume = 6 ∧
    ∃ P₁ : GeneralizedProgression ℤ,
      P₀.toFinset ⊆ P₁.toFinset ∧
      P₁.IsProper ∧
      P₁.dim = 1 ∧
      P₁.dim < P₀.dim ∧
      P₁.volume = 5 ∧
      P₁.volume ≤ properCompressionBound P₀.dim * P₀.volume := by
  let P₀ : GeneralizedProgression ℤ :=
    ⟨2, 0, fun j ↦ if j = 0 then 1 else 2, fun j ↦ if j = 0 then 2 else 1⟩
  have hdim0 : P₀.dim = 2 := rfl
  have hnot0 : ¬ P₀.IsProper := by
    rw [isProper_def]
    intro h
    let ℓ₁ : Fin 2 → ℕ := fun j ↦ if j = 0 then 2 else 0
    let ℓ₂ : Fin 2 → ℕ := fun j ↦ if j = 0 then 0 else 1
    have h₁ : ℓ₁ ∈ (P₀.box : Set (Fin 2 → ℕ)) := by
      rw [Finset.mem_coe, mem_box]
      intro j
      fin_cases j <;> simp [ℓ₁, P₀]
    have h₂ : ℓ₂ ∈ (P₀.box : Set (Fin 2 → ℕ)) := by
      rw [Finset.mem_coe, mem_box]
      intro j
      fin_cases j <;> simp [ℓ₂, P₀]
    have hev : P₀.eval ℓ₁ = P₀.eval ℓ₂ := by
      rw [eval_def, eval_def]
      simp [P₀, ℓ₁, ℓ₂, Fin.sum_univ_two]
    have heq := h h₁ h₂ hev
    have h0 := congr_fun heq 0
    simp [ℓ₁, ℓ₂] at h0
  have hset0 : P₀.toFinset = ({0, 1, 2, 3, 4} : Finset ℤ) := by
    ext x
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [mem_toFinset, Fin.forall_fin_two, P₀, eval_def, Fin.sum_univ_two,
      zero_add, nsmul_eq_mul, mul_one, Finset.mem_insert, Finset.mem_singleton, h10, ↓reduceIte]
    constructor
    · rintro ⟨ℓ, ⟨h0, h1⟩, rfl⟩
      omega
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨fun _ ↦ 0, by simp, by simp⟩
      · exact ⟨fun j ↦ if j = 0 then 1 else 0, by simp, by simp⟩
      · exact ⟨fun j ↦ if j = 0 then 2 else 0, by simp, by simp⟩
      · exact ⟨fun j ↦ if j = 0 then 1 else 1, by simp, by norm_num⟩
      · exact ⟨fun j ↦ if j = 0 then 2 else 1, by simp, by norm_num⟩
  have hcard0 : #P₀.toFinset = 5 := by
    rw [hset0]
    decide
  have hvol0 : P₀.volume = 6 := by
    simp [P₀, volume_def, Fin.prod_univ_two]
  let P₁ : GeneralizedProgression ℤ := ⟨1, 0, fun _ ↦ 1, fun _ ↦ 4⟩
  have hprop1 : P₁.IsProper :=
    (isKProper_one_iff P₁).mp (isKProper_intInterval 4 1)
  have hsub : P₀.toFinset ⊆ P₁.toFinset := by
    rw [hset0]
    intro x hx
    rw [mem_toFinset]
    have hx04 : 0 ≤ x ∧ x ≤ 4 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
    refine ⟨fun _ ↦ x.toNat, fun _ ↦ ?_, ?_⟩
    · change x.toNat ≤ 4; omega
    · simp only [P₁, eval_def, zero_add, Fin.sum_univ_one, nsmul_eq_mul, mul_one]
      omega
  have hvol1 : P₁.volume = 5 := by simp [P₁, volume_def]
  have hbd1 : P₁.volume ≤ properCompressionBound P₀.dim * P₀.volume := by
    rw [hvol1, hvol0]
    exact Nat.le_trans (by omega)
      (Nat.mul_le_mul_right 6 (one_le_properCompressionBound P₀.dim))
  exact ⟨hdim0, hnot0, hcard0, hvol0, P₁, hsub, hprop1, rfl, by decide, hvol1, hbd1⟩

/-- **Torsion sharpness witness in `Fin 2 → ZMod 2`**: the `2`-dimensional GAP
`(0; (1, 0), (0, 1); 2, 2)` is improper and covers all `4` elements of `Fin 2 → ZMod 2`, yet
cannot be embedded into any GAP (proper or improper) of dimension `≤ 1`. -/
theorem not_exists_proper_compression_fin_zmod_two :
    let P : GeneralizedProgression (Fin 2 → ZMod 2) :=
      ⟨2, 0, fun j ↦ Pi.single j 1, fun _ ↦ 2⟩
    P.dim = 2 ∧
    ¬ P.IsProper ∧
    #P.toFinset = 4 ∧
    ¬ ∃ P' : GeneralizedProgression (Fin 2 → ZMod 2),
      P.toFinset ⊆ P'.toFinset ∧ P'.dim ≤ 1 := by
  let P : GeneralizedProgression (Fin 2 → ZMod 2) :=
    ⟨2, 0, fun j ↦ Pi.single j 1, fun _ ↦ 2⟩
  have hdim : P.dim = 2 := rfl
  have hnot : ¬ P.IsProper := by
    rw [isProper_def]
    intro h
    let ℓ₁ : Fin 2 → ℕ := fun _ ↦ 0
    let ℓ₂ : Fin 2 → ℕ := fun j ↦ if j = 0 then 2 else 0
    have h₁ : ℓ₁ ∈ (P.box : Set (Fin 2 → ℕ)) := by
      rw [Finset.mem_coe, mem_box]
      intro j; simp [P, ℓ₁]
    have h₂ : ℓ₂ ∈ (P.box : Set (Fin 2 → ℕ)) := by
      rw [Finset.mem_coe, mem_box]
      intro j
      fin_cases j <;> simp [P, ℓ₂]
    have hev : P.eval ℓ₁ = P.eval ℓ₂ := by
      have htwo : (2 : ℕ) • (Pi.single (0 : Fin 2) (1 : ZMod 2) : Fin 2 → ZMod 2) = 0 := by
        ext k
        fin_cases k
        · simp only [Fin.isValue, Fin.zero_eta, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul,
            Nat.cast_ofNat, mul_one, Pi.zero_apply]
          decide
        · simp only [Fin.isValue, Fin.mk_one, Pi.smul_apply, ne_eq, one_ne_zero,
            not_false_eq_true, Pi.single_eq_of_ne, smul_zero, Pi.zero_apply]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [P, eval_def, ℓ₁, ℓ₂, Fin.sum_univ_two, ↓reduceIte, h10, zero_smul, add_zero,
        htwo]
    have heq := h h₁ h₂ hev
    have h0 := congr_fun heq 0
    simp [ℓ₁, ℓ₂] at h0
  have huniv : P.toFinset = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true, mem_toFinset]
    refine ⟨fun j ↦ (x j).val, fun j ↦ ?_, ?_⟩
    · have hj : (x j).val < 2 := ZMod.val_lt (x j)
      change (x j).val ≤ 2
      omega
    · simp only [P, eval_def, zero_add]
      ext k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [Pi.single_eq_of_ne hjk.symm]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
  have hcard : #P.toFinset = 4 := by
    rw [huniv]
    simp
  have hno : ¬ ∃ P' : GeneralizedProgression (Fin 2 → ZMod 2),
      P.toFinset ⊆ P'.toFinset ∧ P'.dim ≤ 1 := by
    rintro ⟨P', hsub, hdim'⟩
    rw [huniv] at hsub
    exact AddCommGroup.not_exists_generalizedProgression_univ_fin_zmod_two 1 ⟨P', hdim', hsub⟩
  exact ⟨hdim, hnot, hcard, hno⟩

end AddCommGroup.GeneralizedProgression
