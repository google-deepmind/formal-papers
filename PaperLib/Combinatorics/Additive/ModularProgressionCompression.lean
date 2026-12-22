module

public import PaperLib.Combinatorics.Additive.GeneralizedProgression.Basic
public import Mathlib.Combinatorics.Additive.FreimanHom

import Mathlib.Data.Int.NatAbs
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Algebra.Order.BigOperators.Factorial
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond

/-!
# Modular Progression Compression and Integer Rectification

This module develops dimension reduction (compression) for centered generalized arithmetic
progressions (`AddCommGroup.CenteredProgression`) admitting primitive integer relations with
arbitrary coordinate bounds, coordinate base-`B` rectification of `s`-proper centered progressions
onto finite subsets of `ℤ`, and modular compression and Freiman `s`-rectification in `ZMod p` for
prime `p` (Freiman 1973; Bilu–Lev–Ruzsa 1998).

1. **Explicit compression bounds**: `singleStepRelCompressionBound d M`,
   `modSingleStepCompressionBound s d`, and the iterated modular compression bound
   `modCompressionBound s d`, together with positivity (`1 ≤ ...`) and monotonicity lemmas.
2. **Relation-driven single-step compression
   (`PaperLib.AddCommGroup.CenteredProgression.exists_drop_dim_of_primitive_relation`)**: given a
   primitive relation `b' ∈ ℤ^{m+1}` satisfying `∑ j, b' j • step j = 0` and
   `|b' j| ≤ M * length j` in an arbitrary additive abelian group `G` (without assuming
   torsion-freeness), orthogonal projection onto `(ℝ ∙ b')ᗮ`, Cavalieri's slice inequality, a
   Cassels-reduced lattice basis, and Minkowski's second theorem produce a covering centered
   progression `Q'` of strictly smaller dimension and volume at most
   `singleStepRelCompressionBound (m + 1) M * Q.volume`.
3. **Integer rectification of `s`-proper centered progressions
   (`exists_isAddFreimanIso_int_of_isKProper`, `exists_isAddFreimanIso_int_of_subset_isKProper`)**:
   evaluating `Q.coord s` in a sufficiently large integer base `B = 2 * s * sup Q.length + 1`
   induces an additive Freiman `s`-isomorphism from `Q.toSet` (and any subset `A ⊆ Q.toFinset`)
   onto a finite subset `Z : Finset ℤ`.
4. **Modular compression and rectification in `ZMod p`**: if `Q` in `ZMod p` (`p` prime) is not
   `s`-proper and `s * Q.volume ≤ p`, any non-zero collision vector has GCD `g` with `0 < g < p`,
   yielding a primitive integer relation `b'` with `|b' j| ≤ 2 * s * Q.length j` and dropping the
   dimension (`PaperLib.ZMod.exists_drop_dim_of_not_isKProper`). Iterating yields an `s`-proper
   cover (`PaperLib.ZMod.exists_isKProper_subset_le_dim`) and a Freiman `s`-isomorphism to `ℤ`
   whenever `s * modCompressionBound s Q.dim * Q.volume ≤ p`
   (`PaperLib.ZMod.exists_isAddFreimanIso_int_of_centeredProgression`).

## Main definitions

- `PaperLib.AddCommGroup.singleStepRelCompressionBound`: single-step volume factor for a
  primitive relation bounded by `M * length j`.
- `PaperLib.AddCommGroup.modSingleStepCompressionBound`: single-step modular compression factor at
  order `s` (`M = 2 * s`).
- `PaperLib.AddCommGroup.modCompressionBound`: iterated modular compression factor in dimension `d`.

## Main results

- `PaperLib.AddCommGroup.CenteredProgression.exists_drop_dim_of_primitive_relation`:
  torsion-freeness-independent single-step dimension drop from a primitive integer relation.
- `PaperLib.AddCommGroup.CenteredProgression.exists_isAddFreimanIso_int_of_isKProper`,
  `PaperLib.AddCommGroup.CenteredProgression.exists_isAddFreimanIso_int_of_subset_isKProper`:
  base-`B` Freiman `s`-rectification into `ℤ`.
- `PaperLib.ZMod.exists_drop_dim_of_not_isKProper`: single-step compression in `ZMod p`.
- `PaperLib.ZMod.exists_isKProper_subset_le_dim`: full `s`-proper compression in `ZMod p`.
- `PaperLib.ZMod.exists_isAddFreimanIso_int_of_centeredProgression`: Freiman `s`-rectification of
  small-volume subsets of centered progressions in `ZMod p` into `ℤ`.

## References

* G. A. Freiman, *Foundations of a Structural Theory of Set Addition*, Translations of Mathematical
  Monographs 37, Amer. Math. Soc., Providence, RI, 1973.
* Y. Bilu, V. F. Lev, and I. Z. Ruzsa, *Rectification principles in additive number theory*,
  Discrete Comput. Geom. 19 (1998), 343–353.
* T. Tao and V. Vu, *Additive Combinatorics*, Cambridge Studies in Advanced Mathematics 105,
  Cambridge Univ. Press, 2006.

## Tags

centered progression, modular compression, Freiman isomorphism, rectification, Minkowski, ZMod
-/

public section

open Finset Module Submodule
open scoped BigOperators Pointwise RealInnerProductSpace

namespace PaperLib.AddCommGroup

/-! ### Explicit Relation-Bound and Modular Compression Factors -/

/-- Explicit single-step volume blowup factor `(2 * (d - 1)! ^ 2 + 1) ^ (d - 1) * (d - 1)! *
(M + 1) ^ d` for compressing a `d`-dimensional centered progression along a primitive integer
relation satisfying `|b' j| ≤ M * length j`. -/
@[expose] def singleStepRelCompressionBound (d M : ℕ) : ℕ :=
  (2 * (d - 1).factorial ^ 2 + 1) ^ (d - 1) * (d - 1).factorial * (M + 1) ^ d

theorem one_le_singleStepRelCompressionBound (d M : ℕ) :
    1 ≤ singleStepRelCompressionBound d M := by
  rw [singleStepRelCompressionBound]
  have h1 : 0 < (2 * (d - 1).factorial ^ 2 + 1) ^ (d - 1) := by positivity
  have h2 : 0 < (d - 1).factorial := Nat.factorial_pos _
  have h3 : 0 < (M + 1) ^ d := by positivity
  exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos h1 h2) h3)

theorem singleStepRelCompressionBound_mono {d₁ d₂ M₁ M₂ : ℕ} (hd : d₁ ≤ d₂) (hM : M₁ ≤ M₂) :
    singleStepRelCompressionBound d₁ M₁ ≤ singleStepRelCompressionBound d₂ M₂ := by
  rw [singleStepRelCompressionBound, singleStepRelCompressionBound]
  have hsub : d₁ - 1 ≤ d₂ - 1 := Nat.sub_le_sub_right hd 1
  have hfac : (d₁ - 1).factorial ≤ (d₂ - 1).factorial := Nat.factorial_le hsub
  have hbase : 2 * (d₁ - 1).factorial ^ 2 + 1 ≤ 2 * (d₂ - 1).factorial ^ 2 + 1 := by gcongr
  have hpow₁ :
      (2 * (d₁ - 1).factorial ^ 2 + 1) ^ (d₁ - 1) ≤
        (2 * (d₂ - 1).factorial ^ 2 + 1) ^ (d₂ - 1) :=
    (Nat.pow_le_pow_left hbase (d₁ - 1)).trans (Nat.pow_le_pow_right (by omega) hsub)
  have hpow₂ : (M₁ + 1) ^ d₁ ≤ (M₂ + 1) ^ d₂ :=
    (Nat.pow_le_pow_left (by omega) d₁).trans (Nat.pow_le_pow_right (by omega) hd)
  exact Nat.mul_le_mul (Nat.mul_le_mul hpow₁ hfac) hpow₂

/-- Explicit single-step volume blowup factor at order `s` in `ZMod p`, corresponding to
`M = 2 * s`. -/
@[expose] def modSingleStepCompressionBound (s d : ℕ) : ℕ :=
  singleStepRelCompressionBound d (2 * s)

theorem one_le_modSingleStepCompressionBound (s d : ℕ) :
    1 ≤ modSingleStepCompressionBound s d :=
  one_le_singleStepRelCompressionBound d (2 * s)

theorem modSingleStepCompressionBound_mono {s₁ s₂ d₁ d₂ : ℕ} (hs : s₁ ≤ s₂) (hd : d₁ ≤ d₂) :
    modSingleStepCompressionBound s₁ d₁ ≤ modSingleStepCompressionBound s₂ d₂ :=
  singleStepRelCompressionBound_mono hd (Nat.mul_le_mul_left 2 hs)

/-- Iterated dimension- and order-dependent volume blowup factor for compressing a `d`-dimensional
centered progression in `ZMod p` to an `s`-proper centered progression of dimension `≤ d`. -/
@[expose] def modCompressionBound (s : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => modSingleStepCompressionBound s (d + 1) * modCompressionBound s d

@[simp]
theorem modCompressionBound_zero (s : ℕ) : modCompressionBound s 0 = 1 := rfl

@[simp]
theorem modCompressionBound_succ (s d : ℕ) :
    modCompressionBound s (d + 1) =
      modSingleStepCompressionBound s (d + 1) * modCompressionBound s d :=
  rfl

theorem one_le_modCompressionBound (s d : ℕ) : 1 ≤ modCompressionBound s d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [modCompressionBound_succ]
    exact Nat.succ_le_of_lt (Nat.mul_pos (one_le_modSingleStepCompressionBound s (d + 1)) ih)

theorem modCompressionBound_mono {s₁ s₂ d₁ d₂ : ℕ} (hs : s₁ ≤ s₂) (hd : d₁ ≤ d₂) :
    modCompressionBound s₁ d₁ ≤ modCompressionBound s₂ d₂ := by
  have hs_le : ∀ d : ℕ, modCompressionBound s₁ d ≤ modCompressionBound s₂ d := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [modCompressionBound_succ, modCompressionBound_succ]
      exact Nat.mul_le_mul (modSingleStepCompressionBound_mono hs le_rfl) ih
  have hd_mono : Monotone (modCompressionBound s₂) :=
    monotone_nat_of_le_succ fun d ↦ by
      rw [modCompressionBound_succ]
      exact Nat.le_mul_of_pos_left _ (one_le_modSingleStepCompressionBound s₂ (d + 1))
  exact (hs_le d₁).trans (hd_mono hd)

/-! ### Relation-Driven Single-Step Compression Without Torsion-Freeness -/

namespace CenteredProgression

private theorem cp_exists_basis_complement {m : ℕ} (b' : Fin (m + 1) → ℤ)
    (hb'_ne : b' ≠ 0) (hb'_prim : Finset.univ.gcd (fun j ↦ (b' j).natAbs) = 1) :
    ∃ bZ : Basis (Fin (m + 1)) ℤ (Fin (m + 1) → ℤ), bZ 0 = b' := by
  let Z := Fin (m + 1) → ℤ
  let S : Submodule ℤ Z := Submodule.span ℤ {b'}
  have : Module.IsTorsionFree ℤ (Z ⧸ S) :=
    Module.IsTorsionFree.of_smul_eq_zero fun n q hnq ↦ by
      by_cases hn0 : n = 0
      · exact Or.inl hn0
      refine Or.inr ?_
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_span_singleton] at hnq
      obtain ⟨k, hk⟩ := hnq
      have hkj : ∀ j, k * b' j = n * x j := fun j ↦ congr_fun hk j
      have hdvd_nat : n.natAbs ∣ k.natAbs := by
        have hdvd_each : ∀ j : Fin (m + 1), n.natAbs ∣ k.natAbs * (b' j).natAbs := fun j ↦
          ⟨(x j).natAbs, by rw [← Int.natAbs_mul, ← Int.natAbs_mul, hkj j]⟩
        have hgcd := Finset.dvd_gcd (s := Finset.univ) fun j _ ↦ hdvd_each j
        rwa [Finset.gcd_mul_left, normalize_eq, hb'_prim, mul_one] at hgcd
      obtain ⟨q', hq'⟩ := Int.natAbs_dvd_natAbs.mp hdvd_nat
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
      refine ⟨q', funext fun j ↦ mul_left_cancel₀ hn0 ?_⟩
      have hm : n * (q' • b') j = (n * q') * b' j := by change n * (q' * b' j) = _; ring
      rw [hm, ← hq', hkj j]
  have : Module.Finite ℤ (Z ⧸ S) := Module.Finite.quotient ℤ S
  obtain ⟨r, bQ⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := Z ⧸ S)
  choose w hw using fun i : Fin r ↦ Submodule.Quotient.mk_surjective S (bQ i)
  let ψ : (ℤ × (Fin r → ℤ)) →ₗ[ℤ] Z :=
    { toFun := fun p ↦ p.1 • b' + ∑ i : Fin r, p.2 i • w i
      map_add' := fun _ _ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun _ _ ↦ by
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
      change c i • bQ i = c i • (Submodule.Quotient.mk (w i) : Z ⧸ S)
      rw [hw i]
    have hc_zero := Fintype.linearIndependent_iff.mp bQ.linearIndependent c hq1
    have hc0 : c₀ = 0 := by
      by_contra hne
      have hc' : c₀ • b' + ∑ i, c i • w i = 0 := hc
      have h0 : c₀ • b' = 0 := by simpa [hc_zero] using hc'
      exact hb'_ne (funext fun j ↦ (mul_eq_zero.mp (congr_fun h0 j)).resolve_left hne)
    ext <;> simp [hc0, hc_zero]
  have hψ_surj : Function.Surjective ψ := fun x ↦ by
    let c : Fin r → ℤ := fun i ↦ bQ.repr (S.mkQ x) i
    have hsub : x - ∑ i : Fin r, c i • w i ∈ S := by
      have hsum_eq : ∑ i : Fin r, S.mkQ (c i • w i) = ∑ i : Fin r, c i • bQ i :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [map_zsmul]
          change c i • (Submodule.Quotient.mk (w i) : Z ⧸ S) = _
          rw [hw i]
      rw [← Submodule.Quotient.mk_eq_zero]
      change S.mkQ (x - ∑ i : Fin r, c i • w i) = 0
      rw [map_sub, map_sum, hsum_eq,
        show (∑ i : Fin r, c i • bQ i) = S.mkQ x from bQ.sum_repr (S.mkQ x), sub_self]
    obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.mp hsub
    exact ⟨(c₀, c), by change c₀ • b' + ∑ i, c i • w i = x; rw [hc₀, sub_add_cancel]⟩
  let eFin : (Fin (r + 1) → ℤ) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ)) :=
    { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
      invFun := fun p ↦ Fin.cases p.1 p.2
      left_inv := fun f ↦ funext fun j ↦ by induction j using Fin.cases <;> simp
      right_inv := fun _ ↦ by ext <;> simp
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  let eAll := eFin.trans (LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩)
  have hrank : r + 1 = m + 1 :=
    ((Module.finrank_fin_fun ℤ).symm.trans eAll.finrank_eq).trans (Module.finrank_fin_fun ℤ)
  let eFinEq : Fin (r + 1) ≃ Fin (m + 1) := finCongr (congrArg Nat.succ (Nat.succ.inj hrank))
  let eCast := LinearEquiv.funCongrLeft ℤ ℤ eFinEq
  refine ⟨(Pi.basisFun ℤ (Fin (m + 1))).map (eCast.trans eAll), ?_⟩
  let x₀ : Fin (m + 1) → ℤ := Pi.single (0 : Fin (m + 1)) 1
  rw [Basis.map_apply, Pi.basisFun_apply]
  change ψ (eFin (eCast x₀)) = b'
  have h0 : (eCast x₀) (0 : Fin (r + 1)) = 1 := by
    change x₀ (eFinEq (0 : Fin (r + 1))) = 1
    rw [show eFinEq (0 : Fin (r + 1)) = (0 : Fin (m + 1)) from Fin.ext rfl]
    simp [x₀]
  have hs : ∀ i : Fin r, (eCast x₀) i.succ = 0 := fun i ↦ by
    change x₀ (eFinEq i.succ) = 0
    exact Pi.single_eq_of_ne
      (fun h ↦ by have hv := congr_arg Fin.val h; simp [eFinEq] at hv) _
  simp [ψ, eFin, h0, hs]

private noncomputable def cpToEuclid (d : ℕ) : (Fin d → ℤ) →+ EuclideanSpace ℝ (Fin d) where
  toFun z := WithLp.toLp 2 (fun k ↦ (z k : ℝ))
  map_zero' := by ext k; simp
  map_add' _ _ := by ext k; simp

private theorem cpToEuclid_sum {d : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℤ)
    (z : ι → (Fin d → ℤ)) :
    cpToEuclid d (∑ i ∈ s, c i • z i) = ∑ i ∈ s, (c i : ℝ) • cpToEuclid d (z i) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ext k; simp [cpToEuclid, zsmul_eq_mul]

private theorem cpToEuclid_single (d : ℕ) (k : Fin d) :
    cpToEuclid d (Pi.single k 1) = EuclideanSpace.basisFun (Fin d) ℝ k := by
  ext j
  rw [EuclideanSpace.basisFun_apply]
  rcases eq_or_ne j k with rfl | hjk <;> simp [cpToEuclid, EuclideanSpace.single, *]

private theorem cp_abs_det_toEuclid_basis {d : ℕ} (bZ : Basis (Fin d) ℤ (Fin d → ℤ)) :
    |(EuclideanSpace.basisFun (Fin d) ℝ).toBasis.det (fun k ↦ cpToEuclid d (bZ k))| = 1 := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let eZ := Pi.basisFun ℤ (Fin d)
  have hmat : e.toBasis.toMatrix (fun k ↦ cpToEuclid d (bZ k)) =
      (eZ.toMatrix bZ).map (fun x : ℤ ↦ (x : ℝ)) := by
    ext r k
    simp only [Basis.toMatrix_apply, Matrix.map_apply, e, eZ,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      Pi.basisFun_repr]
    rfl
  rw [Basis.det_apply, hmat, ← Int.cast_det]
  rcases Int.isUnit_iff.mp (eZ.isUnit_det bZ) with h | h <;> · rw [Basis.det_apply] at h; simp [h]

private theorem cp_isCompact_boxSet (d : ℕ) (bound : Fin d → ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin d) | ∀ j, |x j| ≤ bound j} := by
  have hpre : {x : EuclideanSpace ℝ (Fin d) | ∀ j, |x j| ≤ bound j} =
      (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)) ⁻¹' Set.Icc (-bound) bound := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, abs_le]
    exact ⟨fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩, fun h j ↦ ⟨h.1 j, h.2 j⟩⟩
  rw [hpre, (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).isCompact_preimage, ← Set.pi_univ_Icc]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private noncomputable def cpBoxBody (d : ℕ) (length : Fin d → ℕ) :
    ConvexBody (EuclideanSpace ℝ (Fin d)) where
  carrier := {x : EuclideanSpace ℝ (Fin d) | ∀ j, |x j| ≤ (length j : ℝ)}
  convex' := fun x hx y hy a b ha hb hab j ↦
    ((abs_add_le (a * x j) (b * y j)).trans_eq (by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])).trans
      ((add_le_add (mul_le_mul_of_nonneg_left (hx j) ha)
        (mul_le_mul_of_nonneg_left (hy j) hb)).trans_eq (by rw [← add_mul, hab, one_mul]))
  isCompact' := cp_isCompact_boxSet d (fun j ↦ (length j : ℝ))
  nonempty' := ⟨0, fun _ ↦ by simp⟩

private theorem cp_zero_mem_interior_boxBody {d : ℕ} {length : Fin d → ℕ}
    (hlen : ∀ j, 1 ≤ length j) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈
      interior (cpBoxBody d length : Set (EuclideanSpace ℝ (Fin d))) :=
  mem_interior.mpr ⟨(PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)) ⁻¹'
      Set.pi Set.univ fun j ↦ Set.Ioo (-(length j : ℝ)) (length j : ℝ),
    fun _ hx j ↦ abs_le.mpr ⟨(hx j (Set.mem_univ j)).1.le, (hx j (Set.mem_univ j)).2.le⟩,
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
      (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).continuous,
    fun j _ ↦ ⟨neg_lt_zero.mpr (Nat.cast_pos.mpr (hlen j)), Nat.cast_pos.mpr (hlen j)⟩⟩

private theorem cp_volume_scaled_le (d M : ℕ) (length : Fin d → ℕ) :
    MeasureTheory.volume.real
      {z : EuclideanSpace ℝ (Fin d) | ∀ j, |z j| ≤ (1 + (M : ℝ) / 2) * (length j : ℝ)} ≤
      ((M : ℝ) + 1) ^ d * (∏ j : Fin d, (2 * (length j : ℝ) + 1)) := by
  let bound : Fin d → ℝ := fun j ↦ (1 + (M : ℝ) / 2) * (length j : ℝ)
  let S : Set (EuclideanSpace ℝ (Fin d)) := {z | ∀ j, |z j| ≤ bound j}
  have hpre : S = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.Icc (-bound) bound := by
    ext z
    simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, abs_le]
    exact ⟨fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩, fun h j ↦ ⟨h.1 j, h.2 j⟩⟩
  have hvol : MeasureTheory.volume.real S = ∏ j : Fin d, (((M : ℝ) + 2) * (length j : ℝ)) := by
    rw [MeasureTheory.measureReal_def, hpre,
      (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
        measurableSet_Icc.nullMeasurableSet,
      Real.volume_Icc_pi_toReal (fun j ↦ by
        simp only [bound, Pi.neg_apply]
        have hnn : 0 ≤ (1 + (M : ℝ) / 2) * (length j : ℝ) := by positivity
        linarith)]
    exact Finset.prod_congr rfl fun j _ ↦ by simp only [bound, Pi.neg_apply]; ring
  rw [hvol]
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ by
    have hL0 : (0 : ℝ) ≤ (length j : ℝ) := Nat.cast_nonneg (length j)
    nlinarith :
    ∏ j : Fin d, (((M : ℝ) + 2) * (length j : ℝ)) ≤
      ∏ j : Fin d, (((M : ℝ) + 1) * (2 * (length j : ℝ) + 1))).trans_eq
    (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin])

private theorem cp_basis_det_replace_col {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (U : Basis ι ℝ W) (i : ι) (y : W) (c : ι → ℤ) (hy : y = ∑ j : ι, (c j : ℝ) • U j) :
    U.det (fun j ↦ if j = i then y else U j) = (c i : ℝ) := by
  let b : ι → W := fun j ↦ if j = i then y else U j
  have hmat : U.toMatrix b =
      (1 : Matrix ι ι ℝ).updateCol i (fun r ↦ ∑ j, (c j : ℝ) • (1 : Matrix ι ι ℝ) r j) := by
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
      by_cases hrj : r = j <;> simp [hrj]
    · rw [Matrix.updateCol_ne hki, show b k = U k from by simp [b, hki], Basis.repr_self]
      by_cases hrk : r = k <;> simp [Finsupp.single_eq_of_ne, Matrix.one_apply, *]
  rw [Basis.det_apply, hmat, Matrix.det_updateCol_sum, Matrix.det_one, smul_eq_mul, mul_one]

private theorem cp_minkowski_coord_bound {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (K : ConvexBody W) (hK0 : (0 : W) ∈ interior (K : Set W)) (hKs : ∀ x ∈ K, -x ∈ K)
    (u : Basis (Fin (Module.finrank ℝ W)) ℤ Λ)
    (hu : ∀ i : Fin (Module.finrank ℝ W), (u i : W) ∈
      (max 1 ((((i : ℕ) : ℝ) + 1) / 2) * ZLattice.successiveMin Λ K i) • (K : Set W))
    {y : W} (hyK : y ∈ (K : Set W)) (hyΛ : y ∈ Λ) (i : Fin (Module.finrank ℝ W)) :
    |(u.repr ⟨y, hyΛ⟩ i : ℝ)| ≤
      ((Module.finrank ℝ W).factorial : ℝ) ^ 2 / ZLattice.successiveMin Λ K i := by
  let d := Module.finrank ℝ W
  let lam := ZLattice.successiveMin Λ K
  let μ : MeasureTheory.Measure W := MeasureTheory.volume
  have hlam_pos : ∀ j, 0 < lam j := ZLattice.successiveMin_pos Λ hK0
  let c : Fin d → ℤ := fun j ↦ u.repr ⟨y, hyΛ⟩ j
  change |(c i : ℝ)| ≤ _
  rcases eq_or_ne (c i) 0 with hci0 | hci_ne
  · rw [hci0, Int.cast_zero, abs_zero]
    exact div_nonneg (sq_nonneg _) (hlam_pos i).le
  · let U : Basis (Fin d) ℝ W := u.ofZLatticeBasis ℝ Λ
    have hU_coe : ∀ j, U j = (u j : W) := fun j ↦ u.ofZLatticeBasis_apply ℝ Λ j
    let b : Fin d → W := fun j ↦ if j = i then y else (u j : W)
    have hy_exp : y = ∑ j, (c j : ℝ) • U j := by
      have hsum := congr_arg Subtype.val (u.sum_repr ⟨y, hyΛ⟩).symm
      change y = (∑ j, u.repr ⟨y, hyΛ⟩ j • u j : Λ) at hsum
      rw [Submodule.coe_sum] at hsum
      rw [hsum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [coe_smul_of_tower, Int.cast_smul_eq_zsmul ℝ, hU_coe j]
    have hU_det : U.det b = (c i : ℝ) := by
      rw [show b = fun j ↦ if j = i then y else U j from funext fun j ↦ by simp [b, hU_coe]]
      exact cp_basis_det_replace_col U i y c hy_exp
    have hb_basis :=
      (U.is_basis_iff_det).mpr (by rw [hU_det]; exact (Int.cast_ne_zero.mpr hci_ne).isUnit)
    let B_w : Basis (Fin d) ℝ W := Basis.mk hb_basis.1 hb_basis.2.ge
    have hB_w_coe : ⇑B_w = b := Basis.coe_mk hb_basis.1 hb_basis.2.ge
    let L' : Submodule ℤ W := Submodule.span ℤ (Set.range B_w)
    have hcov_L' : ZLattice.covolume L' μ = |(c i : ℝ)| * ZLattice.covolume Λ μ := by
      have hcov_Λ_U : ZLattice.covolume Λ μ = μ.real (ZSpan.fundamentalDomain U) := by
        rw [ZLattice.covolume_eq_det_mul_measureReal Λ μ u U,
          show ((↑) ∘ u : Fin d → W) = ⇑U from funext fun j ↦ (hU_coe j).symm,
          Basis.det_self, abs_one, one_mul]
      rw [ZLattice.covolume_eq_det_mul_measureReal L' μ (B_w.restrictScalars ℤ) U, hcov_Λ_U,
        show ((↑) ∘ (B_w.restrictScalars ℤ) : Fin d → W) = b from
          funext fun j ↦ by rw [Function.comp_apply, Basis.restrictScalars_apply, hB_w_coe],
        hU_det]
    let Mf : Fin d → ℝ := fun j ↦ max 1 ((((j : ℕ) : ℝ) + 1) / 2)
    let a : Fin d → ℝ := fun j ↦ if j = i then 1 else Mf j * lam j
    have ha_nn : ∀ j, 0 ≤ a j := fun j ↦ by
      by_cases hji : j = i <;> simp [a, Mf, hji, (hlam_pos j).le]
    have hB_mem : ∀ j, B_w j ∈ a j • (K : Set W) := fun j ↦ by
      rw [hB_w_coe]
      by_cases hji : j = i
      · subst hji; simpa [b, a] using hyK
      · simpa [b, a, hji, Mf] using hu j
    have hmink_low_real :
        2 ^ d / (d.factorial : ℝ) * ZLattice.covolume L' μ ≤ (∏ j, a j) * μ.real (K : Set W) := by
      have h1 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top K.isCompact.measure_lt_top.ne)
        (ZLattice.two_pow_div_factorial_mul_covolume_le_prod_mul_measure L' μ K.convex
          (interior_subset hK0) hKs B_w (fun j ↦ Submodule.subset_span ⟨j, rfl⟩) ha_nn hB_mem)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ ↦ ha_nn j),
        ENNReal.toReal_ofReal (mul_nonneg (by positivity) (ZLattice.covolume_pos L' μ).le),
        ← MeasureTheory.measureReal_def] at h1
    have hprod_a : ∏ j, a j =
        (∏ j ∈ Finset.univ.erase i, Mf j) * (∏ j ∈ Finset.univ.erase i, lam j) := by
      rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i),
        show a i = 1 from by simp [a], one_mul, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j hj ↦ by simp [a, (Finset.mem_erase.mp hj).1]
    have hprod_M : ∏ j ∈ Finset.univ.erase i, Mf j ≤ (d.factorial : ℝ) := by
      have hle : ∏ j ∈ Finset.univ.erase i, Mf j ≤ Mf i * ∏ j ∈ Finset.univ.erase i, Mf j :=
        le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦ by positivity) (le_max_left _ _)
      rw [Finset.mul_prod_erase Finset.univ Mf (Finset.mem_univ i),
        TauCeti.prod_max_one_add_one_div_two d] at hle
      exact hle.trans (div_le_self (by positivity) (one_le_pow₀ (by norm_num)))
    have hcomb : (2 ^ d / (d.factorial : ℝ) * (|(c i : ℝ)| * ZLattice.covolume Λ μ)) * lam i ≤
        (d.factorial : ℝ) * (2 ^ d * ZLattice.covolume Λ μ) := by
      have h1 : (2 ^ d / (d.factorial : ℝ) * (|(c i : ℝ)| * ZLattice.covolume Λ μ)) * lam i ≤
          (∏ j ∈ Finset.univ.erase i, Mf j) * ((∏ j, lam j) * μ.real (K : Set W)) := by
        rw [← hcov_L']
        refine (mul_le_mul_of_nonneg_right hmink_low_real (hlam_pos i).le).trans_eq ?_
        rw [hprod_a, ← Finset.mul_prod_erase Finset.univ lam (Finset.mem_univ i)]
        ring
      exact h1.trans (mul_le_mul hprod_M
        (ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume Λ μ hKs)
        (mul_nonneg (Finset.prod_nonneg fun j _ ↦ (hlam_pos j).le)
          MeasureTheory.measureReal_nonneg) (by positivity))
    have hdiv : (2 ^ d * ZLattice.covolume Λ μ) * (|(c i : ℝ)| * lam i / (d.factorial : ℝ)) ≤
        (2 ^ d * ZLattice.covolume Λ μ) * (d.factorial : ℝ) :=
      (by ring : _ = (2 ^ d / (d.factorial : ℝ) *
        (|(c i : ℝ)| * ZLattice.covolume Λ μ)) * lam i).trans_le (hcomb.trans_eq (by ring))
    have hcancel :=
      le_of_mul_le_mul_left hdiv (mul_pos (by positivity) (ZLattice.covolume_pos Λ μ))
    rw [le_div_iff₀ (hlam_pos i)]
    rwa [div_le_iff₀ (by positivity), ← sq] at hcancel

private theorem cp_drop_dim_of_primitive_succ {G : Type*} [AddCommGroup G] {m M : ℕ}
    (step : Fin (m + 1) → G) (length : Fin (m + 1) → ℕ)
    (hlen : ∀ j, 1 ≤ length j) (b' : Fin (m + 1) → ℤ)
    (hb'_ne : b' ≠ 0) (hb'_prim : Finset.univ.gcd (fun j ↦ (b' j).natAbs) = 1)
    (hb'_bd : ∀ j, |b' j| ≤ (M : ℤ) * (length j : ℤ))
    (hb'_sum : ∑ j : Fin (m + 1), b' j • step j = 0) :
    ∃ Q' : _root_.AddCommGroup.CenteredProgression G,
      (⟨m + 1, step, length⟩ : _root_.AddCommGroup.CenteredProgression G).toFinset ⊆
        Q'.toFinset ∧
      Q'.dim < m + 1 ∧
      Q'.volume ≤ singleStepRelCompressionBound (m + 1) M *
        (⟨m + 1, step, length⟩ : _root_.AddCommGroup.CenteredProgression G).volume := by
  let Q : _root_.AddCommGroup.CenteredProgression G := ⟨m + 1, step, length⟩
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let e := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  obtain ⟨bZ, hbZ0⟩ := cp_exists_basis_complement b' hb'_ne hb'_prim
  let b'_R : E := cpToEuclid (m + 1) b'
  have hb'_R_ne : b'_R ≠ 0 := fun h0 ↦ hb'_ne <| funext fun j ↦
    (Int.cast_eq_zero (α := ℝ)).mp (by change b'_R j = 0; rw [h0]; rfl)
  have hnb'_pos : 0 < ‖b'_R‖ := norm_pos_iff.mpr hb'_R_ne
  let u_b : E := ‖b'_R‖⁻¹ • b'_R
  have hu_b_norm : ‖u_b‖ = 1 := norm_smul_inv_norm hb'_R_ne
  have hu_b_ne : u_b ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_b_norm]; exact one_ne_zero)
  have hb'_eq_smul : b'_R = ‖b'_R‖ • u_b := by
    rw [smul_smul, mul_inv_cancel₀ hnb'_pos.ne', one_smul]
  let W : Submodule ℝ E := (ℝ ∙ u_b)ᗮ
  have : Fact (Module.finrank ℝ E = m + 1) := ⟨finrank_euclideanSpace_fin⟩
  let o_W : OrthonormalBasis (Fin m) ℝ W := OrthonormalBasis.fromOrthogonalSpanSingleton m hu_b_ne
  have hmW : Module.finrank ℝ W = m := Submodule.finrank_orthogonal_span_singleton hu_b_ne
  let o_E_vec : Fin (m + 1) → E := Fin.cases u_b (fun i ↦ (o_W i : E))
  have ho_E_ortho : Orthonormal ℝ o_E_vec := by
    rw [orthonormal_iff_ite]
    intro i j
    induction i using Fin.cases <;> induction j using Fin.cases
    · simp [o_E_vec, hu_b_norm]
    · simpa [o_E_vec, (Fin.succ_ne_zero _).symm] using
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp (o_W _).property
    · simpa [o_E_vec, Fin.succ_ne_zero] using
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (o_W _).property
    · simp only [o_E_vec, Fin.cases_succ, Fin.succ_inj]
      exact orthonormal_iff_ite.mp o_W.orthonormal _ _
  have ho_E_span : ⊤ ≤ Submodule.span ℝ (Set.range o_E_vec) := by
    have hcard : Fintype.card (Fin (m + 1)) = Module.finrank ℝ E := by
      rw [Fintype.card_fin, finrank_euclideanSpace_fin]
    exact (coe_basisOfLinearIndependentOfCardEqFinrank' o_E_vec ho_E_ortho.linearIndependent
      hcard) ▸ (basisOfLinearIndependentOfCardEqFinrank'
        o_E_vec ho_E_ortho.linearIndependent hcard).span_eq.ge
  let o_E := OrthonormalBasis.mk ho_E_ortho ho_E_span
  have ho_E_coe : ⇑o_E = o_E_vec := OrthonormalBasis.coe_mk ho_E_ortho ho_E_span
  let π_W : E →L[ℝ] W := W.orthogonalProjectionOnto
  have hπ_b' : π_W b'_R = 0 := by
    rw [hb'_eq_smul, map_smul]
    change ‖b'_R‖ • W.orthogonalProjectionOnto u_b = 0
    rw [Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero, smul_zero]
  let B_vec : Fin (m + 1) → E := fun k ↦ cpToEuclid (m + 1) (bZ k)
  let v_W : Fin m → W := fun i ↦ π_W (B_vec i.succ)
  have hdet_factor : o_E.toBasis.det B_vec = ‖b'_R‖ * o_W.toBasis.det v_W := by
    let Mat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := o_E.toBasis.toMatrix B_vec
    have hM00 : Mat 0 0 = ‖b'_R‖ := by
      simp only [Mat, Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, ho_E_coe, o_E_vec, Fin.cases_zero, B_vec, hbZ0]
      change ⟪u_b, b'_R⟫ = ‖b'_R‖
      conv_lhs => rw [hb'_eq_smul]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu_b_norm, one_pow, mul_one]
    have hM_succ0 : ∀ j : Fin m, Mat j.succ 0 = 0 := fun j ↦ by
      simp only [Mat, Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, ho_E_coe, o_E_vec, Fin.cases_succ, B_vec, hbZ0]
      change ⟪(o_W j : E), b'_R⟫ = 0
      conv_lhs => rw [hb'_eq_smul]
      rw [real_inner_smul_right,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (o_W j).property, mul_zero]
    have hM_sub : Mat.submatrix Fin.succ Fin.succ = o_W.toBasis.toMatrix v_W := by
      ext j i
      simp only [Matrix.submatrix_apply, Mat, Basis.toMatrix_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, ho_E_coe,
        o_E_vec, Fin.cases_succ, v_W]
      exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (o_W j) (B_vec i.succ)).symm
    rw [Basis.det_apply]
    change Mat.det = _
    rw [Matrix.det_succ_column_zero Mat, Fin.sum_univ_succ,
      Finset.sum_eq_zero fun j _ ↦ by rw [hM_succ0 j, mul_zero, zero_mul], add_zero,
      Fin.val_zero, pow_zero, one_mul, hM00, Fin.succAbove_zero, hM_sub, ← Basis.det_apply]
  have hdet_E_abs : |o_E.toBasis.det B_vec| = 1 := by
    have hsq : |o_E.toBasis.det B_vec| ^ 2 = 1 := by
      have h1 := o_E.det_gram_eq_norm_det_sq B_vec
      have h2 := e.det_gram_eq_norm_det_sq B_vec
      simp only [Real.norm_eq_abs, RCLike.ofReal_real_eq_id, id_eq] at h1 h2
      rw [← h1, h2, cp_abs_det_toEuclid_basis bZ, one_pow]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [abs_nonneg (o_E.toBasis.det B_vec)])
  have hdet_W_abs : |o_W.toBasis.det v_W| = 1 / ‖b'_R‖ := eq_one_div_of_mul_eq_one_right
    (by rw [← abs_of_pos hnb'_pos, ← abs_mul, ← hdet_factor, hdet_E_abs])
  have hv_W_basis : LinearIndependent ℝ v_W ∧ Submodule.span ℝ (Set.range v_W) = ⊤ :=
    (o_W.toBasis.is_basis_iff_det).mpr (Ne.isUnit fun hz ↦ by
      rw [hz, abs_zero] at hdet_W_abs; linarith [one_div_pos.mpr hnb'_pos])
  let bW : Basis (Fin m) ℝ W := Basis.mk hv_W_basis.1 hv_W_basis.2.ge
  have hbW_coe : ⇑bW = v_W := Basis.coe_mk hv_W_basis.1 hv_W_basis.2.ge
  let Λ : Submodule ℤ W := Submodule.span ℤ (Set.range bW)
  let μW : MeasureTheory.Measure W := MeasureTheory.volume
  let μE : MeasureTheory.Measure E := MeasureTheory.volume
  have hcov_Λ : ZLattice.covolume Λ μW = 1 / ‖b'_R‖ := by
    let bΛ : Basis (Fin m) ℤ Λ := bW.restrictScalars ℤ
    rw [ZLattice.covolume_eq_det_mul_measureReal Λ μW bΛ o_W.toBasis,
      o_W.volume_real_fundamentalDomain, mul_one,
      show ((↑) ∘ bΛ : Fin m → W) = v_W from funext fun i ↦ by
        rw [Function.comp_apply, Basis.restrictScalars_apply, hbW_coe], hdet_W_abs]
  have hproj_mem_Λ : ∀ w : Fin (m + 1) → ℤ, π_W (cpToEuclid (m + 1) w) ∈ Λ := fun w ↦ by
    have hsum : π_W (cpToEuclid (m + 1) w) =
        ∑ k : Fin (m + 1), (bZ.repr w k : ℝ) • π_W (B_vec k) := by
      conv_lhs => rw [(bZ.sum_repr w).symm, cpToEuclid_sum, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _
    rw [hsum, Fin.sum_univ_succ,
      show (bZ.repr w 0 : ℝ) • π_W (B_vec 0) = 0 from by
        rw [show B_vec 0 = b'_R from by simp [B_vec, hbZ0, b'_R], hπ_b', smul_zero], zero_add]
    exact Submodule.sum_mem Λ fun j _ ↦ by
      rw [Int.cast_smul_eq_zsmul ℝ]
      exact Λ.smul_mem _ (Submodule.subset_span ⟨j, by simp [hbW_coe, v_W]⟩)
  let B_R := cpBoxBody (m + 1) length
  let K : ConvexBody W := B_R.map π_W
  have hB0 : (0 : E) ∈ interior (B_R : Set E) := cp_zero_mem_interior_boxBody hlen
  have hπ_surj : Function.Surjective π_W := fun y ↦
    ⟨(y : E), Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y⟩
  have hK0 : (0 : W) ∈ interior (K : Set W) := by
    refine mem_interior.mpr ⟨π_W '' interior (B_R : Set E), ?_,
      (π_W.toLinearMap.isOpenMap_of_finiteDimensional hπ_surj) _ isOpen_interior,
      ⟨0, hB0, map_zero π_W⟩⟩
    rintro y ⟨x, hx, rfl⟩
    rw [ConvexBody.coe_map]
    exact ⟨x, interior_subset hx, rfl⟩
  have hKs : ∀ y ∈ K, -y ∈ K := fun y hy ↦ by
    rw [ConvexBody.mem_map] at hy ⊢
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨-x, fun j ↦ by rw [WithLp.ofLp_neg, Pi.neg_apply, abs_neg]; exact hx j, map_neg π_W x⟩
  have hvol_K_cov :
      μW.real (K : Set W) ≤ ((M : ℝ) + 1) ^ (m + 1) * (Q.volume : ℝ) * ZLattice.covolume Λ μW := by
    let S : Set E := {z : E | ∀ j, |z j| ≤ (1 + (M : ℝ) / 2) * (length j : ℝ)}
    have hS_comp := cp_isCompact_boxSet (m + 1) fun j ↦ (1 + (M : ℝ) / 2) * (length j : ℝ)
    have hslice : ENNReal.ofReal ‖b'_R‖ * μW (K : Set W) ≤ μE S := by
      rw [TauCeti.volume_eq_lintegral_volume_lineSection u_b hu_b_norm
        hS_comp.isClosed.measurableSet.nullMeasurableSet,
        ← MeasureTheory.lintegral_indicator_const K.isCompact.measurableSet]
      refine MeasureTheory.lintegral_mono fun y ↦ ?_
      by_cases hy : y ∈ (K : Set W)
      · rw [Set.indicator_of_mem hy]
        obtain ⟨x, hx, hxy⟩ := (ConvexBody.mem_map).mp hy
        have hdiff := W.sub_starProjection_mem_orthogonal x
        rw [Submodule.orthogonal_orthogonal] at hdiff
        obtain ⟨t₀, ht₀⟩ := Submodule.mem_span_singleton.mp
          ((show (y : E) = W.starProjection x from by rw [← hxy]; rfl) ▸ hdiff)
        have hshift := TauCeti.volume_lineSection_add_smul u_b S (y : E) t₀
        rw [show (y : E) + t₀ • u_b = x from by rw [ht₀]; abel] at hshift
        rw [← hshift]
        have hIcc_sub : Set.Icc (-(‖b'_R‖ / 2)) (‖b'_R‖ / 2) ⊆ {t : ℝ | x + t • u_b ∈ S} :=
          fun t ht j ↦ by
          have ht_bd : |t / ‖b'_R‖| ≤ 1 / 2 := by
            rw [abs_div, abs_of_pos hnb'_pos, div_le_iff₀ hnb'_pos, abs_le]
            exact ⟨by linarith [(Set.mem_Icc.mp ht).1], by linarith [(Set.mem_Icc.mp ht).2]⟩
          rw [show (x + t • u_b) j = x j + (t / ‖b'_R‖) * (b' j : ℝ) from by
            rw [show t • u_b = (t / ‖b'_R‖) • b'_R from by
              simp [u_b, smul_smul, div_eq_mul_inv]]; rfl]
          have hbj : |(b' j : ℝ)| ≤ (M : ℝ) * (length j : ℝ) := by exact_mod_cast hb'_bd j
          exact ((abs_add_le _ _).trans_eq (by rw [abs_mul])).trans
            ((add_le_add (hx j) (mul_le_mul ht_bd hbj (abs_nonneg _) (by positivity))).trans_eq
              (by ring))
        exact (by rw [Real.volume_Icc]; congr 1; ring : ENNReal.ofReal ‖b'_R‖ =
          MeasureTheory.volume (Set.Icc (-(‖b'_R‖ / 2)) (‖b'_R‖ / 2))).le.trans
          (MeasureTheory.measure_mono hIcc_sub)
      · simp [hy]
    have hreal := ENNReal.toReal_mono hS_comp.measure_lt_top.ne hslice
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnb'_pos.le, ← MeasureTheory.measureReal_def,
      ← MeasureTheory.measureReal_def] at hreal
    rw [hcov_Λ, mul_one_div, le_div_iff₀ hnb'_pos, mul_comm (μW.real (K : Set W))]
    exact hreal.trans (by
      simpa [Q, _root_.AddCommGroup.CenteredProgression.volume_def] using
        cp_volume_scaled_le (m + 1) M length)
  let dW := Module.finrank ℝ W
  let lam := ZLattice.successiveMin Λ K
  have hlam_pos : ∀ i, 0 < lam i := ZLattice.successiveMin_pos Λ hK0
  have hlam_le_one : ∀ i, lam i ≤ 1 := fun i ↦ by
    rw [ZLattice.successiveMin_le_iff_finrank Λ hK0 zero_le_one]
    have hspan_top : Submodule.span ℝ (Set.range fun j : Fin (m + 1) ↦ π_W (e j)) = ⊤ := by
      have he_top : Submodule.span ℝ (Set.range e) = ⊤ := by simpa using e.toBasis.span_eq
      change Submodule.span ℝ (Set.range (π_W.toLinearMap ∘ e)) = ⊤
      rw [Set.range_comp, ← Submodule.map_span, he_top, Submodule.map_top]
      exact LinearMap.range_eq_top.mpr hπ_surj
    have hsub_span : ⊤ ≤ Submodule.span ℝ ((Λ : Set W) ∩ (1 : ℝ) • (K : Set W)) := by
      refine hspan_top.ge.trans (Submodule.span_mono ?_)
      rintro _ ⟨j, rfl⟩
      refine ⟨?_, ?_⟩
      · change π_W (e j) ∈ Λ; rw [← cpToEuclid_single (m + 1) j]; exact hproj_mem_Λ _
      · rw [one_smul, ConvexBody.coe_map]
        refine ⟨e j, fun k ↦ ?_, rfl⟩
        rw [EuclideanSpace.basisFun_apply]
        rcases eq_or_ne k j with rfl | hkj
        · simpa [EuclideanSpace.single] using (by exact_mod_cast hlen k : (1 : ℝ) ≤ length k)
        · simp [EuclideanSpace.single, hkj]
    rw [top_le_iff.mp hsub_span, finrank_top]
    exact i.isLt
  obtain ⟨u, hu⟩ := ZLattice.exists_basis_mem_smul_successiveMin Λ hK0 hKs
  have hlift : ∀ i : Fin dW,
      ∃ z_i : Fin (m + 1) → ℤ, π_W (cpToEuclid (m + 1) z_i) = (u i : W) := fun i ↦ by
    obtain ⟨α, hα⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (u i).property
    have hα' : ∑ j : Fin m, α j • bW j = (u i : W) :=
      (Finsupp.sum_fintype α (fun j a ↦ a • bW j) (fun _ ↦ zero_smul _ _)).symm.trans hα
    refine ⟨∑ j : Fin m, α j • bZ j.succ, ?_⟩
    rw [cpToEuclid_sum, map_sum, ← hα']
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, Int.cast_smul_eq_zsmul ℝ, hbW_coe]
  choose z hz using hlift
  let step' : Fin dW → G := fun i ↦ ∑ k : Fin (m + 1), z i k • step k
  let L' : Fin dW → ℕ := fun i ↦ ⌊(dW.factorial : ℝ) ^ 2 / lam i⌋₊
  let Q' : _root_.AddCommGroup.CenteredProgression G := ⟨dW, step', L'⟩
  refine ⟨Q', fun x hx ↦ ?_, hmW.symm ▸ Nat.lt_succ_self m, ?_⟩
  · obtain ⟨ℓ, hℓ, rfl⟩ := _root_.AddCommGroup.CenteredProgression.mem_toFinset.mp hx
    let y : W := π_W (cpToEuclid (m + 1) ℓ)
    have hyK : y ∈ (K : Set W) := by
      rw [ConvexBody.coe_map]
      exact ⟨cpToEuclid (m + 1) ℓ, fun k ↦ by
        change |(ℓ k : ℝ)| ≤ (length k : ℝ); exact_mod_cast hℓ k, rfl⟩
    have hyΛ : y ∈ Λ := hproj_mem_Λ ℓ
    let c : Fin dW → ℤ := fun i ↦ u.repr ⟨y, hyΛ⟩ i
    have hc_le : ∀ i, |c i| ≤ (L' i : ℤ) := fun i ↦ by
      have h1 : ((c i).natAbs : ℝ) ≤ (dW.factorial : ℝ) ^ 2 / lam i :=
        (by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] :
          ((c i).natAbs : ℝ) = |(c i : ℝ)|) ▸ cp_minkowski_coord_bound Λ K hK0 hKs u hu hyK hyΛ i
      rw [Int.abs_eq_natAbs]
      exact Int.ofNat_le.mpr
        ((Nat.le_floor_iff (div_nonneg (sq_nonneg _) (hlam_pos i).le)).mpr h1)
    let δ : Fin (m + 1) → ℤ := ℓ - ∑ i, c i • z i
    have hδ_proj : π_W (cpToEuclid (m + 1) δ) = 0 := by
      have hy_sum : y = ∑ i, c i • (u i : W) := by
        have hsum := congr_arg Subtype.val (u.sum_repr ⟨y, hyΛ⟩)
        rw [Submodule.coe_sum] at hsum
        exact hsum.symm
      dsimp only [δ]
      rw [map_sub, cpToEuclid_sum, map_sub, map_sum]
      rw [show ∑ i, π_W ((c i : ℝ) • cpToEuclid (m + 1) (z i)) = y from by
        rw [hy_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [map_smul, Int.cast_smul_eq_zsmul ℝ, hz i], sub_self]
    have hδ_span : ∃ d₀ : ℤ, δ = d₀ • b' := by
      have hproj_exp : ∑ j : Fin m, (bZ.repr δ j.succ : ℝ) • v_W j = 0 := by
        have h0 := hδ_proj
        conv_lhs at h0 => rw [(bZ.sum_repr δ).symm, cpToEuclid_sum, map_sum, Fin.sum_univ_succ]
        rw [show π_W ((bZ.repr δ 0 : ℝ) • cpToEuclid (m + 1) (bZ 0)) = 0 from by
          rw [hbZ0, map_smul]; change (bZ.repr δ 0 : ℝ) • π_W b'_R = 0; rw [hπ_b', smul_zero],
          zero_add] at h0
        simpa [v_W, B_vec, map_smul] using h0
      have hd_zero : ∀ j : Fin m, bZ.repr δ j.succ = 0 := fun j ↦
        Int.cast_eq_zero.mp (Fintype.linearIndependent_iff.mp hv_W_basis.1 _ hproj_exp j)
      refine ⟨bZ.repr δ 0, ?_⟩
      conv_lhs => rw [(bZ.sum_repr δ).symm, Fin.sum_univ_succ, hbZ0]
      simp only [hd_zero, zero_smul, Finset.sum_const_zero, add_zero]
    let evalG : (Fin (m + 1) → ℤ) →+ G :=
      { toFun := fun a ↦ ∑ k : Fin (m + 1), a k • step k
        map_zero' := by simp
        map_add' := fun a b ↦ by simp [add_smul, Finset.sum_add_distrib] }
    have hevalG_δ : evalG δ = 0 := by
      obtain ⟨d₀, hd₀⟩ := hδ_span
      rw [hd₀]
      change ∑ k, (d₀ * b' k) • step k = 0
      simp_rw [mul_smul, ← Finset.smul_sum]
      change d₀ • evalG b' = 0
      rw [show evalG b' = 0 from hb'_sum, smul_zero]
    have heval_eq : Q.eval ℓ = Q'.eval c := by
      rw [_root_.AddCommGroup.CenteredProgression.eval_def,
        show (∑ k, ℓ k • step k) = evalG ℓ from rfl,
        sub_eq_zero.mp (by rw [← map_sub]; exact hevalG_δ : evalG ℓ - evalG (∑ i, c i • z i) = 0),
        map_sum, _root_.AddCommGroup.CenteredProgression.eval_def]
      exact Finset.sum_congr rfl fun i _ ↦ by
        change ∑ k, (c i * z i k) • step k = c i • step' i
        simp_rw [mul_smul, ← Finset.smul_sum]
        rfl
    exact heval_eq ▸ _root_.AddCommGroup.CenteredProgression.eval_mem_toFinset (P := Q') hc_le
  · have hmink_low :=
      ZLattice.two_pow_div_factorial_mul_covolume_le_prod_successiveMin_mul_measureReal
        Λ μW hK0 hKs
    have hprod_pos : 0 < ∏ i, lam i := Finset.prod_pos fun i _ ↦ hlam_pos i
    have hcov_pos := ZLattice.covolume_pos Λ μW
    have hK_pos : 0 < μW.real (K : Set W) := by
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK0)
      rw [MeasureTheory.measureReal_def] at *
      exact (ENNReal.toReal_pos (Metric.measure_ball_pos μW (0 : W) hr).ne'
        Metric.isBounded_ball.measure_lt_top.ne).trans_le
        (MeasureTheory.measureReal_mono hball K.isCompact.measure_lt_top.ne)
    have hprod_inv : (∏ i, lam i)⁻¹ ≤
        (dW.factorial : ℝ) / 2 ^ dW * (μW.real (K : Set W) / ZLattice.covolume Λ μW) := by
      rw [inv_le_iff_one_le_mul₀ hprod_pos]
      exact (by field_simp [hK_pos.ne', hcov_pos.ne'] : (1 : ℝ) = ((dW.factorial : ℝ) / 2 ^ dW *
          (μW.real (K : Set W) / ZLattice.covolume Λ μW)) * ((2 ^ dW / (dW.factorial : ℝ) *
            ZLattice.covolume Λ μW) / μW.real (K : Set W))) ▸
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hK_pos).mpr hmink_low) (by positivity)
    have hfactor : ∀ i : Fin dW,
        2 * (L' i : ℝ) + 1 ≤ (2 * (dW.factorial : ℝ) ^ 2 + 1) * (lam i)⁻¹ := fun i ↦ by
      have hfl : (L' i : ℝ) ≤ (dW.factorial : ℝ) ^ 2 * (lam i)⁻¹ :=
        (Nat.floor_le (div_nonneg (sq_nonneg _) (hlam_pos i).le)).trans_eq (div_eq_mul_inv _ _)
      have hlam1 := (one_le_inv₀ (hlam_pos i)).mpr (hlam_le_one i)
      linarith
    have hvol_real : (Q'.volume : ℝ) ≤
        (singleStepRelCompressionBound (m + 1) M : ℝ) * (Q.volume : ℝ) := by
      rw [_root_.AddCommGroup.CenteredProgression.volume_def]
      dsimp only [Q']
      push_cast
      have h1 : ∏ i : Fin dW, (2 * (L' i : ℝ) + 1) ≤
          (2 * (dW.factorial : ℝ) ^ 2 + 1) ^ dW * (∏ i, lam i)⁻¹ := by
        refine (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hfactor i).trans_eq ?_
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Finset.prod_inv_distrib]
      have h2 : (2 * (dW.factorial : ℝ) ^ 2 + 1) ^ dW * (∏ i, lam i)⁻¹ ≤
          (2 * (dW.factorial : ℝ) ^ 2 + 1) ^ dW *
            ((dW.factorial : ℝ) * (((M : ℝ) + 1) ^ (m + 1) * (Q.volume : ℝ))) :=
        (mul_le_mul_of_nonneg_left hprod_inv (by positivity)).trans (by
          gcongr
          · exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))
          · exact (div_le_iff₀ hcov_pos).mpr hvol_K_cov)
      refine h1.trans (h2.trans_eq ?_)
      rw [show dW = m from hmW, singleStepRelCompressionBound]
      simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
        Nat.cast_ofNat, Nat.cast_one]
      ring
    exact_mod_cast hvol_real

/-- **Single-step dimension reduction from a primitive relation**: in any additive abelian group
`G` (without assuming torsion-freeness), if a centered progression `Q = (step, length)` of
dimension `m + 1` with `1 ≤ length j` satisfies a primitive relation `∑ j, b' j • step j = 0`
with `|b' j| ≤ M * length j`, then `Q` embeds into a centered progression `Q'` with
`Q'.dim < m + 1` and `Q'.volume ≤ singleStepRelCompressionBound (m + 1) M * Q.volume`. -/
theorem exists_drop_dim_of_primitive_relation {G : Type*} [AddCommGroup G] {m M : ℕ}
    (step : Fin (m + 1) → G) (length : Fin (m + 1) → ℕ) (hlen : ∀ j, 1 ≤ length j)
    (b' : Fin (m + 1) → ℤ) (hb'_ne : b' ≠ 0)
    (hb'_prim : Finset.univ.gcd (fun j ↦ (b' j).natAbs) = 1)
    (hb'_bd : ∀ j, |b' j| ≤ (M : ℤ) * (length j : ℤ))
    (hb'_sum : ∑ j : Fin (m + 1), b' j • step j = 0) :
    ∃ Q' : _root_.AddCommGroup.CenteredProgression G,
      (⟨m + 1, step, length⟩ : _root_.AddCommGroup.CenteredProgression G).toFinset ⊆
        Q'.toFinset ∧
      (⟨m + 1, step, length⟩ : _root_.AddCommGroup.CenteredProgression G).toSet ⊆ Q'.toSet ∧
      Q'.dim < m + 1 ∧
      Q'.volume ≤ singleStepRelCompressionBound (m + 1) M *
        (⟨m + 1, step, length⟩ : _root_.AddCommGroup.CenteredProgression G).volume := by
  have hsub_toSet : ∀ {Q₁ Q₂ : _root_.AddCommGroup.CenteredProgression G},
      Q₁.toFinset ⊆ Q₂.toFinset → Q₁.toSet ⊆ Q₂.toSet := fun h ↦ by
    rw [← _root_.AddCommGroup.CenteredProgression.coe_toFinset,
      ← _root_.AddCommGroup.CenteredProgression.coe_toFinset]
    exact Finset.coe_subset.mpr h
  rcases m with _ | m
  · have hnat : (b' 0).natAbs = 1 := by
      have h1 := hb'_prim
      rw [show (Finset.univ : Finset (Fin (0 + 1))) = {0} from by
        ext j; simp [Fin.eq_zero j], Finset.gcd_singleton, normalize_eq] at h1
      exact h1
    have hstep0 : step 0 = 0 := by
      rw [Fin.sum_univ_one] at hb'_sum
      rcases Int.natAbs_eq_iff.mp hnat with h | h
      · simpa [h] using hb'_sum
      · simpa [h] using hb'_sum
    let Q' : _root_.AddCommGroup.CenteredProgression G := ⟨0, finZeroElim, finZeroElim⟩
    have hsub : (⟨1, step, length⟩ : _root_.AddCommGroup.CenteredProgression G).toFinset ⊆
        Q'.toFinset := fun x hx ↦ by
      obtain ⟨ℓ, _, rfl⟩ := _root_.AddCommGroup.CenteredProgression.mem_toFinset.mp hx
      rw [show (⟨1, step, length⟩ : _root_.AddCommGroup.CenteredProgression G).eval ℓ = 0 by
        simp [_root_.AddCommGroup.CenteredProgression.eval_def, hstep0]]
      exact _root_.AddCommGroup.CenteredProgression.zero_mem_toFinset Q'
    refine ⟨Q', hsub, hsub_toSet hsub, Nat.zero_lt_one, ?_⟩
    rw [show Q'.volume = 1 by simp [Q', _root_.AddCommGroup.CenteredProgression.volume_def]]
    exact Nat.succ_le_of_lt (Nat.mul_pos (one_le_singleStepRelCompressionBound 1 M)
      (_root_.AddCommGroup.CenteredProgression.volume_pos _))
  · obtain ⟨Q', hsub, hdim, hvol⟩ :=
      cp_drop_dim_of_primitive_succ step length hlen b'
        hb'_ne hb'_prim hb'_bd hb'_sum
    exact ⟨Q', hsub, hsub_toSet hsub, hdim, hvol⟩

/-! ### Base-`B` Integer Rectification of `s`-Proper Centered Progressions -/

private def baseEval (d B : ℕ) : (Fin d → ℤ) →+ ℤ where
  toFun ℓ := ∑ j : Fin d, ℓ j * (B : ℤ) ^ (j : ℕ)
  map_zero' := by simp
  map_add' ℓ₁ ℓ₂ := by simp [add_mul, Finset.sum_add_distrib]

private theorem baseEval_eq_zero_of_abs_lt {d B : ℕ} (hB : 1 ≤ B) {c : Fin d → ℤ}
    (hc : ∀ j, |c j| < (B : ℤ)) (heval : baseEval d B c = 0) : c = 0 := by
  induction d with
  | zero => exact funext fun j ↦ j.elim0
  | succ d ih =>
    have hc0_sum : c 0 + (B : ℤ) * baseEval d B (fun j ↦ c j.succ) = 0 := by
      rw [← heval]
      simp only [baseEval, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.sum_univ_succ, Fin.val_zero,
        pow_zero, mul_one, Fin.val_succ, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ']
      ring
    have hdvd : (B : ℤ) ∣ c 0 :=
      ⟨-baseEval d B (fun j ↦ c j.succ), by linarith⟩
    have hc0 : c 0 = 0 := by
      by_contra hne
      have hdvd_abs : (B : ℤ) ∣ |c 0| := by
        rcases abs_choice (c 0) with h | h <;> simp [h, hdvd]
      have hle : (B : ℤ) ≤ |c 0| := Int.le_of_dvd (abs_pos.mpr hne) hdvd_abs
      exact absurd (hc 0) (not_lt_of_ge hle)
    rw [hc0, zero_add] at hc0_sum
    have hB0 : (B : ℤ) ≠ 0 := by positivity
    have htail : baseEval d B (fun j ↦ c j.succ) = 0 :=
      (mul_eq_zero.mp hc0_sum).resolve_left hB0
    have hrest : (fun j : Fin d ↦ c j.succ) = 0 := ih (fun j ↦ hc j.succ) htail
    exact funext fun j ↦ Fin.cases hc0 (fun j' ↦ congr_fun hrest j') j

private theorem baseEval_injOn {d s M : ℕ} {ℓ₁ ℓ₂ : Fin d → ℤ}
    (h₁ : ∀ j, |ℓ₁ j| ≤ (s * M : ℤ)) (h₂ : ∀ j, |ℓ₂ j| ≤ (s * M : ℤ))
    (heq : baseEval d (2 * s * M + 1) ℓ₁ = baseEval d (2 * s * M + 1) ℓ₂) :
    ℓ₁ = ℓ₂ := by
  let B := 2 * s * M + 1
  have hdiff : baseEval d B (ℓ₁ - ℓ₂) = 0 := by
    rw [map_sub, heq, sub_self]
  have hbd : ∀ j, |(ℓ₁ - ℓ₂) j| < (B : ℤ) := fun j ↦ by
    have ha := abs_le.mp (h₁ j)
    have hb := abs_le.mp (h₂ j)
    change |ℓ₁ j - ℓ₂ j| < ((2 * s * M + 1 : ℕ) : ℤ)
    rw [abs_lt]
    push_cast
    exact ⟨by linarith, by linarith⟩
  exact sub_eq_zero.mp (baseEval_eq_zero_of_abs_lt (by omega) hbd hdiff)

private theorem sum_mem_dilate_and_coord_eq {G : Type*} [AddCommGroup G]
    (Q : _root_.AddCommGroup.CenteredProgression G) {s : ℕ} (hQ : Q.IsKProper s) :
    ∀ w : Multiset G, (∀ x ∈ w, x ∈ Q.toSet) → Multiset.card w ≤ s →
      w.sum ∈ (Q.dilate (Multiset.card w)).toSet ∧ Q.coord s w.sum = (w.map (Q.coord s)).sum := by
  intro w
  induction w using Multiset.induction_on with
  | empty =>
    intro _ _
    simp only [Multiset.sum_zero, Multiset.card_zero, Multiset.map_zero]
    exact ⟨_root_.AddCommGroup.CenteredProgression.zero_mem_toSet _, Q.coord_zero hQ⟩
  | @cons x w ih =>
    intro hwA hwc
    have hxA : x ∈ Q.toSet := hwA x (Multiset.mem_cons_self x w)
    have hwA' : ∀ y ∈ w, y ∈ Q.toSet := fun y hy ↦ hwA y (Multiset.mem_cons_of_mem hy)
    have hwc' : Multiset.card w ≤ s := (Nat.le_succ _).trans (by simpa using hwc)
    obtain ⟨hw_mem, hw_coord⟩ := ih hwA' hwc'
    have hx_dil : x ∈ (Q.dilate 1).toSet := by
      rwa [_root_.AddCommGroup.CenteredProgression.dilate_one]
    have hcard_eq : Multiset.card (x ::ₘ w) = 1 + Multiset.card w := by
      simp [Nat.add_comm]
    refine ⟨?_, ?_⟩
    · rw [Multiset.sum_cons, hcard_eq,
        ← _root_.AddCommGroup.CenteredProgression.dilate_toSet_add_dilate_toSet]
      exact Set.add_mem_add hx_dil hw_mem
    · rw [Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons,
        Q.coord_add hx_dil hw_mem (by omega) hQ, hw_coord]

/-- **Base-`B` integer rectification of an `s`-proper centered progression**: every `s`-proper
centered progression `Q` in an additive abelian group `G` admits an additive Freiman
`s`-isomorphism from `Q.toSet` onto a finite subset `Z : Finset ℤ`. -/
theorem exists_isAddFreimanIso_int_of_isKProper {G : Type*} [AddCommGroup G]
    (Q : _root_.AddCommGroup.CenteredProgression G) {s : ℕ} (hs : 1 ≤ s)
    (hQ : Q.IsKProper s) :
    ∃ (Z : Finset ℤ) (φ : G → ℤ), IsAddFreimanIso s Q.toSet (Z : Set ℤ) φ := by
  let M : ℕ := Finset.univ.sup Q.length
  let B : ℕ := 2 * s * M + 1
  let φ : G → ℤ := fun x ↦ baseEval Q.dim B (Q.coord s x)
  let Z : Finset ℤ := Q.toFinset.image φ
  have hcoord_bd : ∀ x j, |Q.coord s x j| ≤ (s * M : ℤ) := fun x j ↦ by
    have h1 := Q.abs_coord_le s x j
    have h2 : Q.length j ≤ M := Finset.le_sup (Finset.mem_univ j)
    calc
      |Q.coord s x j| ≤ (s : ℤ) * (Q.length j : ℤ) := h1
      _ ≤ (s : ℤ) * (M : ℤ) := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h2) (by positivity)
      _ = (s * M : ℤ) := rfl
  have hφ_inj : Set.InjOn φ Q.toSet := fun x hx y hy hxy ↦ by
    have hx_s : x ∈ (Q.dilate s).toSet :=
      Q.toSet_dilate_mono hs (by simpa using hx)
    have hy_s : y ∈ (Q.dilate s).toSet :=
      Q.toSet_dilate_mono hs (by simpa using hy)
    have hcoord_eq := baseEval_injOn (hcoord_bd x) (hcoord_bd y) hxy
    rw [← Q.eval_coord hx_s, ← Q.eval_coord hy_s, hcoord_eq]
  have hbij : Set.BijOn φ Q.toSet (Z : Set ℤ) := by
    refine ⟨fun x hx ↦ ?_, hφ_inj, fun z hz ↦ ?_⟩
    · rw [Finset.mem_coe]
      exact Finset.mem_image_of_mem φ
        (Finset.mem_coe.mp ((_root_.AddCommGroup.CenteredProgression.coe_toFinset Q).symm ▸ hx))
    · simp only [Z, Finset.coe_image, Set.mem_image,
        _root_.AddCommGroup.CenteredProgression.coe_toFinset] at hz
      simpa using hz
  refine ⟨Z, φ, hbij, fun u v hu hv huc hvc ↦ ?_⟩
  have hu_sum := sum_mem_dilate_and_coord_eq Q hQ u hu huc.le
  have hv_sum := sum_mem_dilate_and_coord_eq Q hQ v hv hvc.le
  have hmap_sum : ∀ w : Multiset G, (∀ x ∈ w, x ∈ Q.toSet) → Multiset.card w ≤ s →
      (w.map φ).sum = baseEval Q.dim B (Q.coord s w.sum) := fun w hw hwc ↦ by
    have h1 := (sum_mem_dilate_and_coord_eq Q hQ w hw hwc).2
    have h2 : (w.map φ).sum = ((w.map (Q.coord s)).map (baseEval Q.dim B)).sum := by
      rw [Multiset.map_map]; rfl
    rw [h2, ← (baseEval Q.dim B).map_multiset_sum, ← h1]
  rw [hmap_sum u hu huc.le, hmap_sum v hv hvc.le]
  refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩
  have hcoord_eq := baseEval_injOn (hcoord_bd u.sum) (hcoord_bd v.sum) heq
  have hu_s : u.sum ∈ (Q.dilate s).toSet := huc ▸ hu_sum.1
  have hv_s : v.sum ∈ (Q.dilate s).toSet := hvc ▸ hv_sum.1
  rw [← Q.eval_coord hu_s, ← Q.eval_coord hv_s, hcoord_eq]

/-- **Base-`B` integer rectification of a subset of an `s`-proper centered progression**: any
finite subset `A ⊆ Q.toFinset` of an `s`-proper centered progression `Q` in `G` admits an additive
Freiman `s`-isomorphism onto a finite subset `Z : Finset ℤ`. -/
theorem exists_isAddFreimanIso_int_of_subset_isKProper {G : Type*} [AddCommGroup G]
    {A : Finset G} (Q : _root_.AddCommGroup.CenteredProgression G) {s : ℕ} (hs : 1 ≤ s)
    (hQ : Q.IsKProper s) (hA : A ⊆ Q.toFinset) :
    ∃ (Z : Finset ℤ) (φ : G → ℤ), IsAddFreimanIso s (A : Set G) (Z : Set ℤ) φ := by
  obtain ⟨Z₀, φ, hIso⟩ := exists_isAddFreimanIso_int_of_isKProper Q hs hQ
  let Z : Finset ℤ := A.image φ
  have hA_set : (A : Set G) ⊆ Q.toSet := by
    rw [← _root_.AddCommGroup.CenteredProgression.coe_toFinset]
    exact Finset.coe_subset.mpr hA
  have hbij : Set.BijOn φ (A : Set G) (Z : Set ℤ) := by
    refine ⟨fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem φ (Finset.mem_coe.mp hx)),
      hIso.bijOn.injOn.mono hA_set, fun z hz ↦ ?_⟩
    simpa [Z] using hz
  exact ⟨Z, φ, hIso.subset hA_set hbij⟩

end CenteredProgression

end PaperLib.AddCommGroup

/-! ### Modular Progression Compression and Rectification in `ZMod p` -/

namespace PaperLib.ZMod

private theorem isKProper_of_dim_zero {G : Type*} [AddCommGroup G]
    {Q : _root_.AddCommGroup.CenteredProgression G} (hdim : Q.dim = 0) (s : ℕ) :
    Q.IsKProper s := by
  rw [_root_.AddCommGroup.CenteredProgression.isKProper_def,
    _root_.AddCommGroup.CenteredProgression.isProper_def]
  intro ℓ₁ _ ℓ₂ _ _
  ext j
  have hd : (Q.dilate s).dim = 0 := by simpa using hdim
  exact absurd j.isLt (by omega)

private theorem drop_length_zero {G : Type*} [AddCommGroup G]
    (Q : _root_.AddCommGroup.CenteredProgression G) (hpos : 0 < Q.dim) (j₀ : Fin Q.dim)
    (hj₀ : Q.length j₀ = 0) :
    ∃ Q' : _root_.AddCommGroup.CenteredProgression G,
      Q.toFinset ⊆ Q'.toFinset ∧ Q'.dim < Q.dim ∧ Q'.volume = Q.volume := by
  cases Q with
  | mk dim step length =>
    dsimp only at hpos hj₀
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    let Q' : _root_.AddCommGroup.CenteredProgression G :=
      ⟨n, fun i ↦ step (j₀.succAbove i), fun i ↦ length (j₀.succAbove i)⟩
    refine ⟨Q', fun x hx ↦ ?_, Nat.lt_succ_self n, ?_⟩
    · obtain ⟨ℓ, hℓ, rfl⟩ := _root_.AddCommGroup.CenteredProgression.mem_toFinset.mp hx
      have hev : Q'.eval (fun i ↦ ℓ (j₀.succAbove i)) =
          (⟨n.succ, step, length⟩ : _root_.AddCommGroup.CenteredProgression G).eval ℓ := by
        rw [_root_.AddCommGroup.CenteredProgression.eval_def,
          _root_.AddCommGroup.CenteredProgression.eval_def, Fin.sum_univ_succAbove _ j₀]
        simp [Q', abs_nonpos_iff.mp ((hℓ j₀).trans (by simp [hj₀]))]
      exact hev ▸ _root_.AddCommGroup.CenteredProgression.eval_mem_toFinset (P := Q')
        fun i ↦ hℓ (j₀.succAbove i)
    · rw [_root_.AddCommGroup.CenteredProgression.volume_def,
        _root_.AddCommGroup.CenteredProgression.volume_def]
      dsimp only [Q']
      rw [Fin.prod_univ_succAbove _ j₀, hj₀, mul_zero, zero_add, one_mul]

private theorem zsmul_eq_zero_of_natAbs_lt_prime {p : ℕ} (hp : p.Prime) {g : ℕ}
    (hg_pos : 0 < g) (hg_lt : g < p) {x : ZMod p} (hx : (g : ℤ) • x = 0) : x = 0 := by
  have hcop : Nat.Coprime g p :=
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr (Nat.not_dvd_of_pos_of_lt hg_pos hg_lt)).symm
  have hunit : IsUnit (g : ZMod p) := (_root_.ZMod.isUnit_iff_coprime g p).mpr hcop
  have hmul : (g : ZMod p) * x = 0 := by
    simpa [natCast_zsmul, nsmul_eq_mul] using hx
  calc
    x = 1 * x := (one_mul x).symm
    _ = ((g : ZMod p)⁻¹ * (g : ZMod p)) * x := by rw [_root_.ZMod.inv_mul_of_unit _ hunit]
    _ = (g : ZMod p)⁻¹ * ((g : ZMod p) * x) := mul_assoc _ _ _
    _ = 0 := by rw [hmul, mul_zero]

/-- **Modular single-step dimension reduction in `ZMod p`**: if a centered progression `Q` in
`ZMod p` (`p` prime) satisfies `s * Q.volume ≤ p` (`1 ≤ s`) and is not `s`-proper, then `Q`
embeds into a centered progression `Q'` of strictly smaller dimension `Q'.dim < Q.dim` and
formal volume `Q'.volume ≤ modSingleStepCompressionBound s Q.dim * Q.volume`. -/
theorem exists_drop_dim_of_not_isKProper {p : ℕ} [Fact p.Prime]
    (Q : _root_.AddCommGroup.CenteredProgression (ZMod p))
    {s : ℕ} (hs : 1 ≤ s) (hvol : s * Q.volume ≤ p) (hnot : ¬ Q.IsKProper s) :
    ∃ Q' : _root_.AddCommGroup.CenteredProgression (ZMod p),
      Q.toFinset ⊆ Q'.toFinset ∧ Q.toSet ⊆ Q'.toSet ∧ Q'.dim < Q.dim ∧
      Q'.volume ≤ PaperLib.AddCommGroup.modSingleStepCompressionBound s Q.dim * Q.volume := by
  have hsub_toSet : ∀ {Q₁ Q₂ : _root_.AddCommGroup.CenteredProgression (ZMod p)},
      Q₁.toFinset ⊆ Q₂.toFinset → Q₁.toSet ⊆ Q₂.toSet := fun h ↦ by
    rw [← _root_.AddCommGroup.CenteredProgression.coe_toFinset,
      ← _root_.AddCommGroup.CenteredProgression.coe_toFinset]
    exact Finset.coe_subset.mpr h
  by_cases h0 : Q.dim = 0
  · exact absurd (isKProper_of_dim_zero h0 s) hnot
  by_cases hlen0 : ∃ j : Fin Q.dim, Q.length j = 0
  · obtain ⟨j₀, hj₀⟩ := hlen0
    obtain ⟨Q', hsub, hdim, hvol'⟩ := drop_length_zero Q (Nat.pos_of_ne_zero h0) j₀ hj₀
    exact ⟨Q', hsub, hsub_toSet hsub, hdim, hvol' ▸ Nat.le_mul_of_pos_left _
      (PaperLib.AddCommGroup.one_le_modSingleStepCompressionBound s Q.dim)⟩
  push Not at hlen0
  have hlen1 : ∀ j : Fin Q.dim, 1 ≤ Q.length j := fun j ↦ Nat.pos_of_ne_zero (hlen0 j)
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero h0
  cases Q with
  | mk dim step length =>
    dsimp only at hm_eq hlen1 hvol hnot ⊢
    subst hm_eq
    let Q₀ : _root_.AddCommGroup.CenteredProgression (ZMod p) := ⟨m + 1, step, length⟩
    rw [_root_.AddCommGroup.CenteredProgression.isKProper_def,
      _root_.AddCommGroup.CenteredProgression.isProper_def] at hnot
    obtain ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, heval, hne⟩ :
        ∃ ℓ₁ ∈ (Q₀.dilate s).box, ∃ ℓ₂ ∈ (Q₀.dilate s).box,
          (Q₀.dilate s).eval ℓ₁ = (Q₀.dilate s).eval ℓ₂ ∧ ℓ₁ ≠ ℓ₂ := by
      by_contra h
      push Not at h
      exact hnot fun ℓ₁ h₁ ℓ₂ h₂ heq ↦ h ℓ₁ h₁ ℓ₂ h₂ heq
    rw [_root_.AddCommGroup.CenteredProgression.mem_box] at hℓ₁ hℓ₂
    let b : Fin (m + 1) → ℤ := fun j ↦ ℓ₁ j - ℓ₂ j
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (m + 1), b j₀ ≠ 0 := by
      by_contra h0b
      push Not at h0b
      exact hne (funext fun j ↦ by have hj := h0b j; dsimp only [b] at hj; omega)
    let g := Finset.univ.gcd fun j ↦ (b j).natAbs
    have hg_ne : g ≠ 0 :=
      Finset.gcd_ne_zero_iff.mpr ⟨j₀, Finset.mem_univ j₀, Int.natAbs_ne_zero.mpr hj₀⟩
    have hg_pos : 0 < g := Nat.pos_of_ne_zero hg_ne
    let b' : Fin (m + 1) → ℤ := fun j ↦ b j / (g : ℤ)
    have hb_eq : ∀ j, b j = (g : ℤ) * b' j := fun j ↦
      (Int.mul_ediv_cancel' (show (g : ℤ) ∣ b j from
        Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ j)))).symm
    have hb'_natAbs : ∀ j, (b' j).natAbs = (b j).natAbs / g := fun j ↦ by
      have hmul : (b j).natAbs = g * (b' j).natAbs := by
        have := congr_arg Int.natAbs (hb_eq j)
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
      rw [hmul, Nat.mul_div_right _ hg_pos]
    have hb'_prim : Finset.univ.gcd (fun j ↦ (b' j).natAbs) = 1 := by
      rw [Finset.gcd_congr rfl fun j _ ↦ hb'_natAbs j]
      exact Finset.gcd_div_eq_one (Finset.mem_univ j₀) (Int.natAbs_ne_zero.mpr hj₀)
    have hb'_ne : b' ≠ 0 := fun h0' ↦ absurd hb'_prim
      (by rw [Finset.gcd_eq_zero_iff.mpr fun j _ ↦ by simp [h0']]; exact zero_ne_one)
    have hb_bd : ∀ j, |b j| ≤ ((2 * s : ℕ) : ℤ) * (length j : ℤ) := fun j ↦ by
      have h1 := abs_le.mp (show |ℓ₁ j| ≤ ((s * length j : ℕ) : ℤ) from by
        simpa [_root_.AddCommGroup.CenteredProgression.dilate_length] using hℓ₁ j)
      have h2 := abs_le.mp (show |ℓ₂ j| ≤ ((s * length j : ℕ) : ℤ) from by
        simpa [_root_.AddCommGroup.CenteredProgression.dilate_length] using hℓ₂ j)
      push_cast at h1 h2
      dsimp only [b]
      rw [abs_le]
      push_cast
      exact ⟨by linarith, by linarith⟩
    have hb'_bd : ∀ j, |b' j| ≤ ((2 * s : ℕ) : ℤ) * (length j : ℤ) := fun j ↦ by
      have hmul : |b j| = (g : ℤ) * |b' j| := by
        rw [hb_eq j, abs_mul, abs_of_nonneg (Nat.cast_nonneg g)]
      nlinarith [hb_bd j, abs_nonneg (b' j), Int.ofNat_le.mpr hg_pos]
    have hg_le_bj₀ : g ≤ (b j₀).natAbs :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hj₀))
        (Finset.gcd_dvd (Finset.mem_univ j₀))
    have hbj₀_le : (b j₀).natAbs ≤ 2 * s * length j₀ := by
      have h := hb_bd j₀
      rw [Int.abs_eq_natAbs] at h
      exact Int.ofNat_le.mp (by simpa [Nat.cast_mul] using h)
    have hlen_le_vol : 2 * length j₀ + 1 ≤ Q₀.volume := by
      rw [_root_.AddCommGroup.CenteredProgression.volume_def,
        ← Finset.mul_prod_erase Finset.univ (fun j ↦ 2 * Q₀.length j + 1) (Finset.mem_univ j₀)]
      exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun _ _ ↦ by omega)
    have hg_lt_p : g < p := by
      have hlt : 2 * s * length j₀ < s * (2 * length j₀ + 1) := by nlinarith
      exact lt_of_le_of_lt (hg_le_bj₀.trans hbj₀_le)
        (hlt.trans_le ((Nat.mul_le_mul_left s hlen_le_vol).trans hvol))
    have hb_sum : ∑ j : Fin (m + 1), b j • step j = 0 := by
      dsimp only [Q₀] at heval
      rw [_root_.AddCommGroup.CenteredProgression.eval_def,
        _root_.AddCommGroup.CenteredProgression.eval_def] at heval
      simp only [_root_.AddCommGroup.CenteredProgression.dilate_step] at heval
      simp only [b, sub_smul, Finset.sum_sub_distrib]
      change ∑ j : Fin (m + 1), ℓ₁ j • step j = ∑ j : Fin (m + 1), ℓ₂ j • step j at heval
      rw [heval, sub_self]
    have hb'_sum : ∑ j : Fin (m + 1), b' j • step j = 0 := by
      refine zsmul_eq_zero_of_natAbs_lt_prime Fact.out hg_pos hg_lt_p ?_
      rw [Finset.smul_sum]
      exact (Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, ← hb_eq j]).trans hb_sum
    exact PaperLib.AddCommGroup.CenteredProgression.exists_drop_dim_of_primitive_relation
      step length hlen1 b' hb'_ne hb'_prim hb'_bd hb'_sum

/-- **Full modular `s`-proper compression in `ZMod p`**: every centered progression `Q` in `ZMod p`
(`p` prime) satisfying `s * modCompressionBound s Q.dim * Q.volume ≤ p` (`1 ≤ s`) embeds into an
`s`-proper centered progression `Q'` with `Q'.dim ≤ Q.dim` (strictly smaller if `¬ Q.IsKProper s`)
and formal volume `Q'.volume ≤ modCompressionBound s Q.dim * Q.volume`. -/
theorem exists_isKProper_subset_le_dim {p : ℕ} [Fact p.Prime]
    (Q : _root_.AddCommGroup.CenteredProgression (ZMod p)) {s : ℕ} (hs : 1 ≤ s)
    (hvol : s * PaperLib.AddCommGroup.modCompressionBound s Q.dim * Q.volume ≤ p) :
    ∃ Q' : _root_.AddCommGroup.CenteredProgression (ZMod p),
      Q.toFinset ⊆ Q'.toFinset ∧ Q.toSet ⊆ Q'.toSet ∧ Q'.IsKProper s ∧
      Q'.dim ≤ Q.dim ∧ (¬ Q.IsKProper s → Q'.dim < Q.dim) ∧
      Q'.volume ≤ PaperLib.AddCommGroup.modCompressionBound s Q.dim * Q.volume := by
  have hstrong : ∀ d : ℕ, ∀ R : _root_.AddCommGroup.CenteredProgression (ZMod p),
      R.dim ≤ d →
      s * PaperLib.AddCommGroup.modCompressionBound s R.dim * R.volume ≤ p →
      ∃ Q' : _root_.AddCommGroup.CenteredProgression (ZMod p),
        R.toFinset ⊆ Q'.toFinset ∧ R.toSet ⊆ Q'.toSet ∧ Q'.IsKProper s ∧
        Q'.dim ≤ R.dim ∧ (¬ R.IsKProper s → Q'.dim < R.dim) ∧
        Q'.volume ≤ PaperLib.AddCommGroup.modCompressionBound s R.dim * R.volume := by
    intro d
    induction d with
    | zero =>
      intro R hRd _
      have hR0 : R.dim = 0 := Nat.eq_zero_of_le_zero hRd
      have hRprop := isKProper_of_dim_zero hR0 s
      refine ⟨R, Subset.rfl, Set.Subset.rfl, hRprop, le_rfl, fun h ↦ absurd hRprop h, ?_⟩
      rw [hR0, PaperLib.AddCommGroup.modCompressionBound_zero, one_mul]
    | succ d ih =>
      intro R hRd hRvol
      by_cases hRprop : R.IsKProper s
      · exact ⟨R, Subset.rfl, Set.Subset.rfl, hRprop, le_rfl, fun h ↦ absurd hRprop h,
          Nat.le_mul_of_pos_left _ (PaperLib.AddCommGroup.one_le_modCompressionBound s R.dim)⟩
      · have hRvol_step : s * R.volume ≤ p := by
          have h1 := PaperLib.AddCommGroup.one_le_modCompressionBound s R.dim
          calc
            s * R.volume = s * 1 * R.volume := by ring
            _ ≤ s * PaperLib.AddCommGroup.modCompressionBound s R.dim * R.volume := by
              gcongr
            _ ≤ p := hRvol
        obtain ⟨Q₁, hsub₁, _, hdim₁, hvol₁⟩ :=
          exists_drop_dim_of_not_isKProper R hs hRvol_step hRprop
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.one_le_of_lt hdim₁))
        rw [Nat.succ_eq_add_one] at hk
        have hQ₁_dim : Q₁.dim ≤ k := by omega
        have hQ₁_vol_bound :
            PaperLib.AddCommGroup.modCompressionBound s Q₁.dim * Q₁.volume ≤
              PaperLib.AddCommGroup.modCompressionBound s R.dim * R.volume := by
          have hmono := PaperLib.AddCommGroup.modCompressionBound_mono (le_refl s) hQ₁_dim
          calc
            PaperLib.AddCommGroup.modCompressionBound s Q₁.dim * Q₁.volume
              ≤ PaperLib.AddCommGroup.modCompressionBound s k *
                  (PaperLib.AddCommGroup.modSingleStepCompressionBound s R.dim * R.volume) :=
                Nat.mul_le_mul hmono hvol₁
            _ = PaperLib.AddCommGroup.modCompressionBound s k *
                  (PaperLib.AddCommGroup.modSingleStepCompressionBound s (k + 1) * R.volume) := by
                rw [hk]
            _ = (PaperLib.AddCommGroup.modSingleStepCompressionBound s (k + 1) *
                  PaperLib.AddCommGroup.modCompressionBound s k) * R.volume := by ring
            _ = PaperLib.AddCommGroup.modCompressionBound s (k + 1) * R.volume := by
                rw [← PaperLib.AddCommGroup.modCompressionBound_succ]
            _ = PaperLib.AddCommGroup.modCompressionBound s R.dim * R.volume := by rw [hk]
        have hQ₁_vol_p :
            s * PaperLib.AddCommGroup.modCompressionBound s Q₁.dim * Q₁.volume ≤ p := by
          calc
            s * PaperLib.AddCommGroup.modCompressionBound s Q₁.dim * Q₁.volume
              = s * (PaperLib.AddCommGroup.modCompressionBound s Q₁.dim * Q₁.volume) := by ring
            _ ≤ s * (PaperLib.AddCommGroup.modCompressionBound s R.dim * R.volume) :=
                Nat.mul_le_mul_left s hQ₁_vol_bound
            _ = s * PaperLib.AddCommGroup.modCompressionBound s R.dim * R.volume := by ring
            _ ≤ p := hRvol
        obtain ⟨Q', hsub', _, hprop', hdim', _, hvol'⟩ := ih Q₁ (by omega) hQ₁_vol_p
        have hsub_fin := hsub₁.trans hsub'
        have hsub_set : R.toSet ⊆ Q'.toSet := by
          rw [← _root_.AddCommGroup.CenteredProgression.coe_toFinset,
            ← _root_.AddCommGroup.CenteredProgression.coe_toFinset]
          exact Finset.coe_subset.mpr hsub_fin
        have hdim_lt := hdim'.trans_lt hdim₁
        exact ⟨Q', hsub_fin, hsub_set, hprop', hdim_lt.le, fun _ ↦ hdim_lt,
          hvol'.trans hQ₁_vol_bound⟩
  exact hstrong Q.dim Q le_rfl hvol

/-- **Modular Freiman rectification into `ℤ`**: if `A ⊆ Q.toFinset` in `ZMod p` (`p` prime) where
`Q` is a centered progression satisfying `s * modCompressionBound s Q.dim * Q.volume ≤ p`
(`1 ≤ s`), then `A` is additively Freiman `s`-isomorphic to a finite subset `Z : Finset ℤ`. -/
theorem exists_isAddFreimanIso_int_of_centeredProgression {p : ℕ} [Fact p.Prime]
    {A : Finset (ZMod p)} (Q : _root_.AddCommGroup.CenteredProgression (ZMod p))
    {s : ℕ} (hs : 1 ≤ s) (hA : A ⊆ Q.toFinset)
    (hvol : s * PaperLib.AddCommGroup.modCompressionBound s Q.dim * Q.volume ≤ p) :
    ∃ (Z : Finset ℤ) (φ : ZMod p → ℤ), IsAddFreimanIso s (A : Set (ZMod p)) (Z : Set ℤ) φ := by
  obtain ⟨Q', hsub, _, hprop, _, _, _⟩ := exists_isKProper_subset_le_dim Q hs hvol
  exact PaperLib.AddCommGroup.CenteredProgression.exists_isAddFreimanIso_int_of_subset_isKProper
    Q' hs hprop (hA.trans hsub)

/-! ### Non-Vacuity Examples in `ZMod p` -/

example :
    ∃ Q' : _root_.AddCommGroup.CenteredProgression (ZMod 19),
      let Q : _root_.AddCommGroup.CenteredProgression (ZMod 19) :=
        ⟨2, ![1, 3], ![1, 1]⟩
      Q.toFinset ⊆ Q'.toFinset ∧ Q.toSet ⊆ Q'.toSet ∧ Q'.dim < Q.dim ∧
      Q'.volume ≤ PaperLib.AddCommGroup.modSingleStepCompressionBound 2 Q.dim * Q.volume := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  let Q : _root_.AddCommGroup.CenteredProgression (ZMod 19) := ⟨2, ![1, 3], ![1, 1]⟩
  have hvol : 2 * Q.volume ≤ 19 := by
    dsimp only [Q]
    rw [_root_.AddCommGroup.CenteredProgression.volume_def]
    decide
  have hnot : ¬ Q.IsKProper 2 := by
    rw [_root_.AddCommGroup.CenteredProgression.isKProper_def,
      _root_.AddCommGroup.CenteredProgression.isProper_def]
    intro hprop
    let ℓ₁ : Fin (Q.dilate 2).dim → ℤ := ![2, 0]
    let ℓ₂ : Fin (Q.dilate 2).dim → ℤ := ![-1, 1]
    have h1 : ℓ₁ ∈ (Q.dilate 2).box := by
      rw [_root_.AddCommGroup.CenteredProgression.mem_box]
      intro j
      dsimp only [Q, _root_.AddCommGroup.CenteredProgression.dilate] at j ⊢
      fin_cases j <;> simp [ℓ₁]
    have h2 : ℓ₂ ∈ (Q.dilate 2).box := by
      rw [_root_.AddCommGroup.CenteredProgression.mem_box]
      intro j
      dsimp only [Q, _root_.AddCommGroup.CenteredProgression.dilate] at j ⊢
      fin_cases j <;> simp [ℓ₂]
    have hev : (Q.dilate 2).eval ℓ₁ = (Q.dilate 2).eval ℓ₂ := by
      rw [_root_.AddCommGroup.CenteredProgression.dilate_eval,
        _root_.AddCommGroup.CenteredProgression.eval_def,
        _root_.AddCommGroup.CenteredProgression.eval_def]
      dsimp only [Q, ℓ₁, ℓ₂]
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      decide
    have heq := congr_fun (hprop h1 h2 hev) ⟨0, by simp [Q]⟩
    change (![2, 0] : Fin 2 → ℤ) 0 = (![-1, 1] : Fin 2 → ℤ) 0 at heq
    simp at heq
  exact exists_drop_dim_of_not_isKProper Q (by omega) hvol hnot

example :
    ∃ (Z : Finset ℤ) (φ : ZMod 53 → ℤ),
      let Q : _root_.AddCommGroup.CenteredProgression (ZMod 53) :=
        ⟨1, ![3], ![2]⟩
      IsAddFreimanIso 2 (Q.toFinset : Set (ZMod 53)) (Z : Set ℤ) φ := by
  have : Fact (Nat.Prime 53) := ⟨by decide⟩
  let Q : _root_.AddCommGroup.CenteredProgression (ZMod 53) := ⟨1, ![3], ![2]⟩
  have hvol : 2 * PaperLib.AddCommGroup.modCompressionBound 2 Q.dim * Q.volume ≤ 53 := by
    dsimp only [Q]
    rw [_root_.AddCommGroup.CenteredProgression.volume_def]
    decide
  exact exists_isAddFreimanIso_int_of_centeredProgression Q (by omega) Finset.Subset.rfl hvol

end PaperLib.ZMod
