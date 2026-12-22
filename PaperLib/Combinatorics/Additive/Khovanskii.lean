module

public import PaperLib.Combinatorics.Additive.SumsetPolynomial
public import PaperLib.Combinatorics.LatticePolytope.NormalizedVolume
public import PaperLib.Combinatorics.LatticePolytope.SimplicialEhrhart

import Mathlib.Algebra.Group.Submonoid.Pointwise
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Khovanskii's Sumset Growth and Volume Theorem in Integer Lattices

This module formalizes Khovanskii's 1992 degree and leading-coefficient volume theorem for
iterated sumsets `h • A` of finite subsets `A : Finset (ι → ℤ)` of an integer lattice, building
on `PaperLib.Combinatorics.Additive.SumsetPolynomial`:

1. **Ehrhart domination and affine-dimension degree bound**: for any finite `A : Finset (ι → ℤ)`
   (`[Fintype ι]`), `h • A` lies in `LatticePolytope.latticeSet (latticePolytope A) h` when
   `A.Nonempty`, yielding `#(h • A) ≤ ehrCount (latticePolytope A) h` and
   `natDegree (khovanskiiPoly A) ≤ affineDim (latticePolytope A) ≤ Fintype.card ι`.
2. **Floor-rounding absorption and Khovanskii's volume theorem**: when
   `AddSubgroup.closure ((A : Set (ι → ℤ)) - (A : Set (ι → ℤ))) = ⊤`, barycentric floor-rounding
   and uniform finite-box remainder absorption yield the sandwich bound
   `ehrCount (latticePolytope B) (h - K) ≤ #(h • A) ≤ ehrCount (latticePolytope B) h`, whence
   `natDegree (khovanskiiPoly A) = Fintype.card ι` and
   `(khovanskiiPoly A).leadingCoeff = volume.real (latticePolytope A)` unconditionally (and
   `#(h • A) / h ^ |ι| → volume.real (latticePolytope A) > 0` and `degree = |ι|` when
   `A.Nonempty`).
3. **Lattice benchmarks and hypothesis sharpness**: explicit evaluations on `{0, 2, 3} ⊆ ℤ^1`
   (threshold `H = 1` strictly required), `{0, 2} ⊆ ℤ^1` (sharpness of full-rank lattice
   generation `closure (A - A) = ⊤`), and the 2D unimodular simplex `{0, e₀, e₁} ⊆ ℤ^2`.

## Main declarations

- `Finset.nsmul_subset_latticeSet`, `Finset.card_nsmul_le_ehrCount`,
  `Finset.khovanskiiPoly_natDegree_le_affineDim`, `Finset.khovanskiiPoly_natDegree_le_card`
- `Finset.nonempty_of_closure_sub_eq_top`, `Finset.tendsto_card_nsmul_div_pow_volume`,
  `Finset.coeff_card_khovanskiiPoly_eq_volume`,
  `Finset.khovanskiiPoly_natDegree_eq_card`,
  `Finset.khovanskiiPoly_natDegree_eq_card_of_closure_sub_eq_top`,
  `Finset.khovanskiiPoly_degree_eq_card`,
  `Finset.leadingCoeff_khovanskiiPoly_eq_volume`,
  `Finset.leadingCoeff_khovanskiiPoly_eq_volume_of_closure_sub_eq_top`,
  `Finset.factorial_mul_leadingCoeff_khovanskiiPoly_eq_normalizedVolume`,
  `Finset.khovanskii_sumset_polynomial_growth`
- `Finset.khovanskiiPoly_zero_two_three`, `Finset.khovanskiiPoly_zero_two`,
  `Finset.khovanskiiPoly_unitSimplex_fin_two`

## References

* Michael J. Curran, Leo Goldmakher, *Khovanskii's theorem and effective results on sumset
  structure*, arXiv:2009.02140 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Pointwise Polynomial

namespace Finset

open LatticePolytope

/-! ### 1. Ehrhart domination and affine-dimension degree bound -/

section EhrhartDomination

private lemma tendsto_poly_eval_div_pow_coeff (p : ℝ[X]) {r : ℕ} (hr : p.natDegree ≤ r) :
    Tendsto (fun h : ℕ ↦ p.eval (h : ℝ) / (h : ℝ) ^ r) atTop (nhds (p.coeff r)) := by
  have hdiv : ∀ᶠ h : ℕ in atTop,
      p.eval (h : ℝ) / (h : ℝ) ^ r =
        ∑ i ∈ Finset.range (r + 1), p.coeff i * ((h : ℝ) ^ (r - i))⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with h hh
    have hh0 : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hr), Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : (h : ℝ) ^ r = (h : ℝ) ^ i * (h : ℝ) ^ (r - i) := by
      rw [← pow_add, Nat.add_sub_of_le hi_le]
    rw [mul_div_assoc, hpow, mul_comm ((h : ℝ) ^ i)]
    field_simp [pow_ne_zero i hh0, pow_ne_zero (r - i) hh0]
  have hlim_sum : Tendsto
      (fun h : ℕ ↦ ∑ i ∈ Finset.range (r + 1), p.coeff i * ((h : ℝ) ^ (r - i))⁻¹) atTop
      (nhds (∑ i ∈ Finset.range (r + 1), if i = r then p.coeff i else 0)) := by
    refine tendsto_finsetSum (Finset.range (r + 1)) fun i hi ↦ ?_
    by_cases hi_eq : i = r
    · subst hi_eq
      simp
    · have hi_lt : i < r := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hi_eq
      have hinv : Tendsto (fun h : ℕ ↦ ((h : ℝ) ^ (r - i))⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_pow_atTop (Nat.sub_pos_of_lt hi_lt).ne').comp tendsto_natCast_atTop_atTop)
      simpa [hi_eq] using hinv.const_mul (p.coeff i)
  have hsum_eq : (∑ i ∈ Finset.range (r + 1), if i = r then p.coeff i else 0) = p.coeff r := by
    rw [Finset.sum_ite_eq', ite_eq_left_iff]
    intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self r)))
  rw [hsum_eq] at hlim_sum
  exact hlim_sum.congr' (Filter.Eventually.mono hdiv fun _ h ↦ h.symm)

private lemma tendsto_poly_eval_div_pow_leadingCoeff (p : ℝ[X]) :
    Tendsto (fun h : ℕ ↦ p.eval (h : ℝ) / (h : ℝ) ^ p.natDegree) atTop (nhds p.leadingCoeff) := by
  simpa only [Polynomial.leadingCoeff] using tendsto_poly_eval_div_pow_coeff p le_rfl

/-- Every iterated sumset `h • A` of a nonempty finite set `A : Finset (ι → ℤ)` is contained in
the lattice points `LatticePolytope.latticeSet (LatticePolytope.latticePolytope A) h`. -/
theorem nsmul_subset_latticeSet {ι : Type*} [DecidableEq (ι → ℤ)] {A : Finset (ι → ℤ)}
    (hA : A.Nonempty) (h : ℕ) :
    ((h • A : Finset (ι → ℤ)) : Set (ι → ℤ)) ⊆ latticeSet (latticePolytope A) h := by
  induction h with
  | zero =>
    intro z hz
    rw [zero_nsmul, Finset.mem_coe, Finset.mem_zero] at hz
    subst hz
    rw [latticeSet_zero_of_nonempty (latticePolytope_nonempty_iff.mpr hA), Set.mem_singleton_iff]
  | succ h ih =>
    intro z hz
    rw [Finset.mem_coe, succ_nsmul, Finset.mem_add] at hz
    rcases hz with ⟨u, hu, a, ha, rfl⟩
    have huL := ih (Finset.mem_coe.mpr hu)
    rw [mem_latticeSet, Set.mem_smul_set] at huL
    rcases huL with ⟨x, hxP, hxu⟩
    have haP : intCast a ∈ latticePolytope A := intCast_mem_latticePolytope ha
    have hconv := convex_latticePolytope A
    rw [mem_latticeSet]
    have hadd_mem : (h : ℝ) • x + intCast a ∈ ((h + 1 : ℕ) : ℝ) • latticePolytope A := by
      have hpos : (0 : ℝ) < (h + 1 : ℕ) := by positivity
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ hpos.ne']
      have hsplit : ((h + 1 : ℕ) : ℝ)⁻¹ • ((h : ℝ) • x + intCast a) =
          ((h : ℝ) / ((h + 1 : ℕ) : ℝ)) • x +
            ((1 : ℝ) / ((h + 1 : ℕ) : ℝ)) • intCast a := by
        simp only [smul_add, smul_smul, div_eq_inv_mul]
        ring_nf
      rw [hsplit]
      refine hconv hxP haP (by positivity) (by positivity) ?_
      have h0 : ((h + 1 : ℕ) : ℝ) ≠ 0 := hpos.ne'
      push_cast
      field_simp [h0]
    have heq_cast : (fun i ↦ ((u + a) i : ℝ)) = (h : ℝ) • x + intCast a := by
      ext i
      have hxi := congrFun hxu i
      simp only [Int.cast_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxi ⊢
      change (u i : ℝ) + (a i : ℝ) = (h : ℝ) * x i + intCast a i
      rw [← hxi, intCast_apply]
    change (fun i ↦ ((u + a) i : ℝ)) ∈ ((h + 1 : ℕ) : ℝ) • latticePolytope A
    rw [heq_cast]
    exact hadd_mem

/-- Ehrhart upper bound on iterated lattice sumsets: for any `A : Finset (ι → ℤ)` (`[Finite ι]`)
and any `h : ℕ` (with `1 ≤ h` or `A.Nonempty`), `#(h • A) ≤ ehrCount (latticePolytope A) h`. -/
theorem card_nsmul_le_ehrCount {ι : Type*} [Finite ι] [DecidableEq (ι → ℤ)]
    (A : Finset (ι → ℤ)) {h : ℕ} (hh : A.Nonempty ∨ 1 ≤ h) :
    #(h • A) ≤ ehrCount (latticePolytope A) h := by
  by_cases hA : A.Nonempty
  · have hfin := finite_latticeSet_of_isBounded (isBounded_latticePolytope A) h
    rw [ehrCount_def, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (nsmul_subset_latticeSet hA h) hfin
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    subst hA
    have hh1 : 1 ≤ h := hh.resolve_left (by simp)
    rw [Finset.nsmul_empty (by omega), Finset.card_empty]
    exact Nat.zero_le _

/-- For any finite `A : Finset (ι → ℤ)` (`[Finite ι]`), the degree of `A.khovanskiiPoly` is at
most `LatticePolytope.affineDim (LatticePolytope.latticePolytope A)`. -/
theorem khovanskiiPoly_natDegree_le_affineDim {ι : Type*} [Finite ι]
    (A : Finset (ι → ℤ)) :
    (A.khovanskiiPoly).natDegree ≤ affineDim (latticePolytope A) := by
  classical
  by_cases hA : A.Nonempty
  · obtain ⟨E, hEdeg, hEeval⟩ := exists_ehrhartPoly_latticePolytope hA
    obtain ⟨H, hH⟩ := exists_eventually_card_nsmul_eq_khovanskiiPoly A
    by_contra! hlt
    have hpos_lc := leadingCoeff_khovanskiiPoly_pos hA
    let r := (A.khovanskiiPoly).natDegree
    let pR : ℝ[X] := (A.khovanskiiPoly).map (Rat.castHom ℝ)
    have hpR_deg : pR.natDegree = r :=
      Polynomial.natDegree_map_eq_of_injective Rat.cast_injective _
    have hpR_lc : pR.leadingCoeff = ((A.khovanskiiPoly).leadingCoeff : ℝ) := by
      rw [Polynomial.leadingCoeff_map_of_injective Rat.cast_injective]
      rfl
    have hlim_E : Tendsto (fun h : ℕ ↦ E.eval (h : ℝ) / (h : ℝ) ^ r) atTop (nhds 0) := by
      have hE_coeff : E.coeff r = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (hEdeg.trans_lt hlt)
      rw [← hE_coeff]
      exact tendsto_poly_eval_div_pow_coeff E (hEdeg.trans hlt.le)
    have hlim_P : Tendsto (fun h : ℕ ↦ pR.eval (h : ℝ) / (h : ℝ) ^ r) atTop
        (nhds ((A.khovanskiiPoly).leadingCoeff : ℝ)) := by
      rw [← hpR_lc, ← hpR_deg]
      exact tendsto_poly_eval_div_pow_leadingCoeff pR
    have hle : ((A.khovanskiiPoly).leadingCoeff : ℝ) ≤ 0 := by
      refine le_of_tendsto_of_tendsto hlim_P hlim_E ?_
      filter_upwards [eventually_ge_atTop (max H 1)] with h hh
      have hhH : H ≤ h := le_trans (le_max_left _ _) hh
      have heval_eq : pR.eval (h : ℝ) = (#(h • A) : ℝ) := by
        have := congrArg (Rat.cast (K := ℝ)) (hH h hhH)
        simpa [pR, Polynomial.eval_map] using this.symm
      rw [heval_eq, ← hEeval h]
      exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (card_nsmul_le_ehrCount A (Or.inl hA))) (by positivity)
    linarith [show (0 : ℝ) < (A.khovanskiiPoly).leadingCoeff by exact_mod_cast hpos_lc]
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    subst hA
    simp

/-- For any finite `A : Finset (ι → ℤ)` (`[Fintype ι]`), the degree of `A.khovanskiiPoly` is at
most `Fintype.card ι`. -/
theorem khovanskiiPoly_natDegree_le_card {ι : Type*} [Fintype ι] (A : Finset (ι → ℤ)) :
    (A.khovanskiiPoly).natDegree ≤ Fintype.card ι :=
  (khovanskiiPoly_natDegree_le_affineDim A).trans (affineDim_le_card _)

end EhrhartDomination

/-! ### 2. Floor-rounding absorption and Khovanskii's volume theorem -/

section LatticeSumset

private lemma exists_conductor_shift_forall_mem_nsmul {ι : Type*} [DecidableEq (ι → ℤ)]
    {B : Finset (ι → ℤ)} (h0 : (0 : ι → ℤ) ∈ B)
    (hspan : AddSubgroup.closure (B : Set (ι → ℤ)) = ⊤) (F : Finset (ι → ℤ)) :
    ∃ (Q : ι → ℤ) (K : ℕ), ∀ r ∈ F, Q + r ∈ K • B := by
  let M : AddSubmonoid (ι → ℤ) := AddSubmonoid.closure (B : Set (ι → ℤ))
  have hmem_M : ∀ x : ι → ℤ, x ∈ M → ∃ k : ℕ, x ∈ k • B := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem y hy => exact ⟨1, by simpa using hy⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ ihx ihy =>
      rcases ihx with ⟨kx, hkx⟩
      rcases ihy with ⟨ky, hky⟩
      exact ⟨kx + ky, by rw [add_nsmul]; exact Finset.add_mem_add hkx hky⟩
  have hdiff : ∀ g : ι → ℤ, ∃ p ∈ M, ∃ q ∈ M, g = p - q := by
    let D : AddSubgroup (ι → ℤ) :=
      { carrier := {g | ∃ p ∈ M, ∃ q ∈ M, g = p - q}
        zero_mem' := ⟨0, zero_mem M, 0, zero_mem M, (sub_zero 0).symm⟩
        add_mem' := by
          rintro _ _ ⟨p₁, hp₁, q₁, hq₁, rfl⟩ ⟨p₂, hp₂, q₂, hq₂, rfl⟩
          exact ⟨p₁ + p₂, add_mem hp₁ hp₂, q₁ + q₂, add_mem hq₁ hq₂, by abel⟩
        neg_mem' := by
          rintro _ ⟨p, hp, q, hq, rfl⟩
          exact ⟨q, hq, p, hp, by abel⟩ }
    have hD_top : D = ⊤ := by
      rw [eq_top_iff, ← hspan, AddSubgroup.closure_le]
      intro b hb
      exact ⟨b, AddSubmonoid.subset_closure hb, 0, zero_mem M, (sub_zero b).symm⟩
    intro g
    exact show g ∈ D by rw [hD_top]; trivial
  choose p hp q hq hg_eq using hdiff
  let Q : ι → ℤ := ∑ s ∈ F, q s
  have hQr_mem : ∀ r ∈ F, Q + r ∈ M := fun r hr ↦ by
    have hsplit : Q = (∑ s ∈ F.erase r, q s) + q r :=
      (Finset.add_sum_erase F q hr).symm.trans (add_comm _ _)
    have hqr : Q + r = (∑ s ∈ F.erase r, q s) + p r := by
      calc
        Q + r = (∑ s ∈ F.erase r, q s) + q r + (p r - q r) := by rw [hsplit, ← hg_eq r]
        _ = (∑ s ∈ F.erase r, q s) + p r := by abel
    rw [hqr]
    exact add_mem (sum_mem fun s _ ↦ hq s) (hp r)
  choose k_fn hk_fn using fun r : F ↦ hmem_M (Q + r.val) (hQr_mem r.val r.property)
  let K : ℕ := F.attach.sup k_fn
  refine ⟨Q, K, fun r hr ↦ ?_⟩
  exact Finset.nsmul_subset_nsmul (Finset.Subset.refl B) h0
    (Finset.le_sup (Finset.mem_attach F ⟨r, hr⟩)) (hk_fn ⟨r, hr⟩)

private lemma exists_shift_ehrCount_le_card_nsmul {ι : Type*} [Finite ι] [DecidableEq (ι → ℤ)]
    {B : Finset (ι → ℤ)} (h0 : (0 : ι → ℤ) ∈ B)
    (hspan : AddSubgroup.closure (B : Set (ι → ℤ)) = ⊤) :
    ∃ K : ℕ, ∀ m : ℕ, ehrCount (latticePolytope B) m ≤ #((m + K) • B) := by
  classical
  cases nonempty_fintype ι
  let R : ι → ℤ := fun i ↦ ∑ b ∈ B, |b i|
  let F : Finset (ι → ℤ) := Fintype.piFinset fun i ↦ Finset.Icc (-R i) (R i)
  have hmem_F : ∀ r : ι → ℤ, (∀ i, |r i| ≤ R i) → r ∈ F := fun r hr ↦
    Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr (abs_le.mp (hr i))
  obtain ⟨Q, K, hQK⟩ := exists_conductor_shift_forall_mem_nsmul h0 hspan F
  refine ⟨K, fun m ↦ ?_⟩
  have hfin := finite_latticeSet_of_isBounded (isBounded_latticePolytope B) m
  rw [ehrCount_def, Set.ncard_eq_toFinset_card _ hfin]
  refine Finset.card_le_card_of_injOn (fun z ↦ Q + z) (fun z hz ↦ ?_) (fun _ _ _ _ h ↦
    add_left_cancel h)
  rw [Finset.mem_coe, hfin.mem_toFinset, mem_latticeSet] at hz
  have hweights : ∃ w : B → ℝ, (∀ v, 0 ≤ w v) ∧ ∑ v : B, w v = (m : ℝ) ∧
      intCast z = ∑ v : B, w v • intCast v.val := by
    rcases m with _ | m
    · have hz0_set : intCast z ∈ (0 : ℝ) • latticePolytope B := by
        change (fun i ↦ (z i : ℝ)) ∈ ((0 : ℕ) : ℝ) • latticePolytope B at hz
        simpa [intCast_def] using hz
      have hset0 : (0 : ℝ) • latticePolytope B = {(0 : ι → ℝ)} :=
        Set.zero_smul_set ⟨intCast 0, intCast_mem_latticePolytope h0⟩
      rw [hset0, Set.mem_singleton_iff] at hz0_set
      have hz0 : z = 0 := intCast_injective (by
        ext i
        have hi := congrFun hz0_set i
        simpa [intCast_apply] using hi)
      subst hz0
      exact ⟨fun _ ↦ 0, fun _ ↦ le_rfl, by simp, by simp⟩
    · have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      rcases Set.mem_smul_set.mp hz with ⟨x, hxP, hmx⟩
      obtain ⟨c, hc0, hcsum, hxeq⟩ := mem_latticePolytope_iff_exists_weights.mp hxP
      refine ⟨fun v ↦ ((m + 1 : ℕ) : ℝ) * c v, fun v ↦ mul_nonneg hm_pos.le (hc0 v), ?_, ?_⟩
      · rw [← Finset.mul_sum, hcsum, mul_one]
      · have hz_eq : intCast z = ((m + 1 : ℕ) : ℝ) • x := by
          ext i
          exact (congrFun hmx i).symm
        rw [hz_eq, hxeq, Finset.smul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ by rw [smul_smul]
  obtain ⟨w, hw0, hwsum, hzw⟩ := hweights
  let n : B → ℕ := fun v ↦ Nat.floor (w v)
  let zfl : ι → ℤ := ∑ v : B, n v • v.val
  have hn_le : ∀ v : B, (n v : ℝ) ≤ w v := fun v ↦ Nat.floor_le (hw0 v)
  have hsum_n_le : ∑ v : B, n v ≤ m := by
    have hR : ((∑ v : B, n v : ℕ) : ℝ) ≤ (m : ℝ) := by
      calc
        ((∑ v : B, n v : ℕ) : ℝ) = ∑ v : B, (n v : ℝ) := by push_cast; rfl
        _ ≤ ∑ v : B, w v := Finset.sum_le_sum fun v _ ↦ hn_le v
        _ = (m : ℝ) := hwsum
    exact_mod_cast hR
  have hzfl_mem_sum : zfl ∈ (∑ v : B, n v) • B := by
    have hsum_mem : ∀ (s : Finset B), (∑ v ∈ s, n v • v.val) ∈ (∑ v ∈ s, n v) • B := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert v s hvs ih =>
        rw [Finset.sum_insert hvs, Finset.sum_insert hvs, add_nsmul]
        exact Finset.add_mem_add (Finset.nsmul_mem_nsmul v.property) ih
    exact hsum_mem Finset.univ
  have hzfl_mem : zfl ∈ m • B :=
    Finset.nsmul_subset_nsmul (Finset.Subset.refl B) h0 hsum_n_le hzfl_mem_sum
  let r : ι → ℤ := z - zfl
  have hr_bound : ∀ i, |r i| ≤ R i := fun i ↦ by
    have hri_real : (r i : ℝ) = ∑ v : B, (w v - (n v : ℝ)) * (v.val i : ℝ) := by
      have hzfl_cast : (intCast zfl) i = ∑ v : B, (n v : ℝ) * (v.val i : ℝ) := by
        simp [zfl, intCast_apply]
      have hzw_i := congrFun hzw i
      simp only [intCast_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hzw_i
      change ((z i - zfl i : ℤ) : ℝ) = _
      rw [Int.cast_sub, show (z i : ℝ) = ∑ v : B, w v * (v.val i : ℝ) from hzw_i,
        show (zfl i : ℝ) = ∑ v : B, (n v : ℝ) * (v.val i : ℝ) from hzfl_cast,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    have hle_real : |(r i : ℝ)| ≤ (R i : ℝ) := by
      calc
        |(r i : ℝ)| = |∑ v : B, (w v - (n v : ℝ)) * (v.val i : ℝ)| := by rw [hri_real]
        _ ≤ ∑ v : B, |(w v - (n v : ℝ)) * (v.val i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ v : B, |(v.val i : ℝ)| := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          rw [abs_mul]
          have hfrac_nonneg : 0 ≤ w v - (n v : ℝ) := sub_nonneg.mpr (hn_le v)
          have hfrac_lt_one : w v - (n v : ℝ) < 1 := by
            have := Nat.lt_succ_floor (w v)
            push_cast at this
            linarith
          rw [abs_of_nonneg hfrac_nonneg]
          exact mul_le_of_le_one_left (abs_nonneg _) hfrac_lt_one.le
        _ = ∑ b ∈ B, |(b i : ℝ)| := by rw [Finset.sum_coe_sort B (fun b ↦ |(b i : ℝ)|)]
        _ = (R i : ℝ) := by simp [R]
    exact_mod_cast hle_real
  have hQr_mem : Q + r ∈ K • B := hQK r (hmem_F r hr_bound)
  have hQz_eq : Q + z = zfl + (Q + r) := by
    simp only [r]
    abel
  change Q + z ∈ (((m + K) • B : Finset (ι → ℤ)) : Set (ι → ℤ))
  rw [Finset.mem_coe, hQz_eq, add_nsmul]
  exact Finset.add_mem_add hzfl_mem hQr_mem

/-- When the coordinate type `ι` is nonempty, full-rank difference-lattice generation
`AddSubgroup.closure ((A : Set (ι → ℤ)) - (A : Set (ι → ℤ))) = ⊤` automatically implies
`A.Nonempty`. -/
theorem nonempty_of_closure_sub_eq_top {ι : Type*} [Nonempty ι] {A : Finset (ι → ℤ)}
    (hspan : AddSubgroup.closure ((A : Set (ι → ℤ)) - (A : Set (ι → ℤ))) = ⊤) :
    A.Nonempty := by
  classical
  by_contra hA
  rw [Finset.not_nonempty_iff_eq_empty] at hA
  subst hA
  simp only [Finset.coe_empty, Set.empty_sub, AddSubgroup.closure_empty] at hspan
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hmem : (Pi.single i₀ (1 : ℤ)) ∈ (⊥ : AddSubgroup (ι → ℤ)) := hspan ▸ trivial
  rw [AddSubgroup.mem_bot] at hmem
  have h0 := congrFun hmem i₀
  simp at h0

/-- **Khovanskii's Asymptotic Volume Limit**: if `A : Finset (ι → ℤ)` (`[Fintype ι]`) is nonempty
and `A - A` generates `ι → ℤ` as an additive subgroup, then `#(h • A) / h ^ |ι|` converges to
`volume.real (latticePolytope A)` as `h → ∞`. -/
theorem tendsto_card_nsmul_div_pow_volume {ι : Type*} [Fintype ι] [DecidableEq (ι → ℤ)]
    {A : Finset (ι → ℤ)} (hA : A.Nonempty)
    (hspan : AddSubgroup.closure ((A : Set (ι → ℤ)) - (A : Set (ι → ℤ))) = ⊤) :
    Tendsto (fun h : ℕ ↦ (#(h • A) : ℝ) / (h : ℝ) ^ Fintype.card ι)
      atTop (nhds (Measure.real volume (latticePolytope A))) := by
  obtain ⟨a₀, ha₀⟩ := hA
  let B : Finset (ι → ℤ) := A.image (· - a₀)
  have h0B : (0 : ι → ℤ) ∈ B := Finset.mem_image.mpr ⟨a₀, ha₀, sub_self a₀⟩
  have hB_eq : B = (-a₀) +ᵥ A := by
    ext x
    simp only [B, Finset.mem_image, Finset.mem_vadd_finset, vadd_eq_add]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, by subst hyx; abel⟩,
      fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, by subst hyx; abel⟩⟩
  have hcard_eq : ∀ h : ℕ, #(h • B) = #(h • A) := fun h ↦ by
    rw [hB_eq, nsmul_vadd_finset, Finset.vadd_finset_def]
    exact Finset.card_image_of_injective _ (add_right_injective _)
  have hpoly_eq : latticePolytope B = intCast (-a₀) +ᵥ latticePolytope A := by
    rw [latticePolytope_def, latticePolytope_def, hB_eq, Finset.coe_vadd_finset]
    have himg : intCast '' ((-a₀ +ᵥ (A : Set (ι → ℤ)))) =
        intCast (-a₀) +ᵥ (intCast '' (A : Set (ι → ℤ))) := by
      ext x
      simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
      constructor
      · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨intCast w, ⟨w, hw, rfl⟩, (intCast_add (-a₀) w).symm⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨-a₀ + w, ⟨w, hw, rfl⟩, intCast_add (-a₀) w⟩
    let T : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ) := AffineEquiv.constVAdd ℝ (ι → ℝ) (intCast (-a₀))
    have hTimg : (T.toAffineMap) '' (intCast '' (A : Set (ι → ℤ))) =
        intCast (-a₀) +ᵥ (intCast '' (A : Set (ι → ℤ))) := by
      ext x
      simp only [T, Set.mem_image, Set.mem_vadd_set, vadd_eq_add, AffineEquiv.coe_toAffineMap]
      rfl
    rw [himg, ← hTimg, ← AffineMap.image_convexHull]
    ext x
    simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add, AffineEquiv.coe_toAffineMap]
    rfl
  have hvol_eq : Measure.real volume (latticePolytope B) =
      Measure.real volume (latticePolytope A) := by
    rw [hpoly_eq, Measure.real, Measure.real, measure_vadd]
  have hspanB : AddSubgroup.closure (B : Set (ι → ℤ)) = ⊤ := by
    rw [eq_top_iff, ← hspan, AddSubgroup.closure_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have hxB : x - a₀ ∈ B := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    have hyB : y - a₀ ∈ B := Finset.mem_image.mpr ⟨y, hy, rfl⟩
    change x - y ∈ AddSubgroup.closure (B : Set (ι → ℤ))
    rw [show x - y = (x - a₀) - (y - a₀) by abel]
    exact sub_mem (AddSubgroup.subset_closure hxB) (AddSubgroup.subset_closure hyB)
  obtain ⟨K, hK⟩ := exists_shift_ehrCount_le_card_nsmul h0B hspanB
  have hlimB : Tendsto
      (fun q : ℕ ↦ (ehrCount (latticePolytope B) q : ℝ) / (q : ℝ) ^ Fintype.card ι)
      atTop (nhds (Measure.real volume (latticePolytope A))) := by
    rw [← hvol_eq]
    exact tendsto_ehrCount_div_pow_volume (isCompact_latticePolytope B) (convex_latticePolytope B)
  have hlim_sub : Tendsto
      (fun h : ℕ ↦ (ehrCount (latticePolytope B) (h - K) : ℝ) /
        ((h - K : ℕ) : ℝ) ^ Fintype.card ι)
      atTop (nhds (Measure.real volume (latticePolytope A))) :=
    hlimB.comp (tendsto_sub_atTop_nat K)
  have hlim_ratio : Tendsto (fun h : ℕ ↦ (((h - K : ℕ) : ℝ) / (h : ℝ)) ^ Fintype.card ι)
      atTop (nhds ((1 : ℝ) ^ Fintype.card ι)) := by
    refine Tendsto.pow ?_ (Fintype.card ι)
    have hsub : Tendsto (fun h : ℕ ↦ (1 : ℝ) - (K : ℝ) / (h : ℝ)) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (max K 1)] with h hh
    have hKh : K ≤ h := le_trans (le_max_left _ _) hh
    have hh0 : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub hKh, sub_div, div_self hh0]
  rw [one_pow] at hlim_ratio
  have hlow : Tendsto (fun h : ℕ ↦ (ehrCount (latticePolytope B) (h - K) : ℝ) /
      (h : ℝ) ^ Fintype.card ι) atTop (nhds (Measure.real volume (latticePolytope A))) := by
    have hprod := hlim_sub.mul hlim_ratio
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (K + 1)] with h hh
    have hKh : (h - K : ℕ) ≠ 0 := by omega
    have hcast0 : ((h - K : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hKh
    rw [div_pow]
    field_simp [pow_ne_zero (Fintype.card ι) hcast0]
  have hupp : Tendsto (fun h : ℕ ↦ (ehrCount (latticePolytope B) h : ℝ) /
      (h : ℝ) ^ Fintype.card ι) atTop (nhds (Measure.real volume (latticePolytope A))) :=
    hlimB
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [eventually_ge_atTop K] with h hh
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← hcard_eq h]
    exact_mod_cast (by simpa [Nat.sub_add_cancel hh] using hK (h - K))
  · filter_upwards [eventually_ge_atTop 1] with h hh
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← hcard_eq h]
    exact_mod_cast card_nsmul_le_ehrCount B (Or.inr hh)

/-- **Khovanskii Degree-`d` Coefficient Theorem (unconditional on `A.Nonempty`)**: if
`AddSubgroup.closure ((A : Set (ι → ℤ)) - (A : Set (ι → ℤ))) = ⊤`, then the `(Fintype.card ι)`-th
coefficient of `A.khovanskiiPoly` equals
`Measure.real volume (LatticePolytope.latticePolytope A)`. -/
theorem coeff_card_khovanskiiPoly_eq_volume {ι : Type*} [Fintype ι] {A : Finset (ι → ℤ)}
    (hspan : AddSubgroup.closure ((A : Set (ι → ℤ)) - (A : Set (ι → ℤ))) = ⊤) :
    ((A.khovanskiiPoly).coeff (Fintype.card ι) : ℝ) =
      Measure.real volume (latticePolytope A) := by
  classical
  by_cases hA : A.Nonempty
  · set d := Fintype.card ι
    let p := A.khovanskiiPoly
    have hdeg : p.natDegree ≤ d := khovanskiiPoly_natDegree_le_card A
    obtain ⟨H, hH⟩ := exists_eventually_card_nsmul_eq_khovanskiiPoly A
    let pR : ℝ[X] := p.map (Rat.castHom ℝ)
    have hlim_P : Tendsto (fun h : ℕ ↦ pR.eval (h : ℝ) / (h : ℝ) ^ d) atTop
        (nhds (p.coeff d : ℝ)) := by
      have hcoeff : pR.coeff d = (p.coeff d : ℝ) := by simp [pR]
      rw [← hcoeff]
      exact tendsto_poly_eval_div_pow_coeff pR ((Polynomial.natDegree_map_le).trans hdeg)
    have hlim_P' : Tendsto (fun h : ℕ ↦ (#(h • A) : ℝ) / (h : ℝ) ^ d) atTop
        (nhds (p.coeff d : ℝ)) := by
      refine hlim_P.congr' ?_
      filter_upwards [eventually_ge_atTop H] with h hh
      have hev : pR.eval (h : ℝ) = (#(h • A) : ℝ) := by
        have := congrArg (Rat.cast (K := ℝ)) (hH h hh)
        simpa [pR, Polynomial.eval_map] using this.symm
      rw [hev]
    exact tendsto_nhds_unique hlim_P' (tendsto_card_nsmul_div_pow_volume hA hspan)
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    subst hA
    simp

private lemma affineDim_latticePolytope_eq_card_of_closure_sub_eq_top {ι : Type*} [Fintype ι]
    {A : Finset (ι → ℤ)}
    (hspan : AddSubgroup.closure ((A : Set (ι → ℤ)) - (A : Set (ι → ℤ))) = ⊤) :
    affineDim (latticePolytope A) = Fintype.card ι := by
  classical
  apply le_antisymm (affineDim_le_card _)
  rw [affineDim_def, vectorSpan_latticePolytope]
  have htop : vectorSpan ℝ (intCast '' (A : Set (ι → ℤ))) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hvec_mem : ∀ z : ι → ℤ, intCast z ∈ vectorSpan ℝ (intCast '' (A : Set (ι → ℤ))) := by
      intro z
      have hz : z ∈ AddSubgroup.closure ((A : Set (ι → ℤ)) - (A : Set (ι → ℤ))) := hspan ▸ trivial
      induction hz using AddSubgroup.closure_induction with
      | mem w hw =>
        rcases hw with ⟨x, hx, y, hy, rfl⟩
        rw [intCast_sub]
        exact vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy)
      | zero => rw [intCast_zero]; exact zero_mem _
      | add w₁ w₂ _ _ ih₁ ih₂ => rw [intCast_add]; exact add_mem ih₁ ih₂
      | neg w _ ih =>
        have hneg : intCast (-w) = -intCast w := by ext i; simp [intCast_apply]
        rw [hneg]
        exact neg_mem ih
    have hv_eq : v = ∑ i : ι, v i • intCast (Pi.single i (1 : ℤ)) := by
      ext j
      simp [intCast_apply, Pi.single_apply]
    rw [hv_eq]
    exact sum_mem fun i _ ↦ Submodule.smul_mem _ (v i) (hvec_mem (Pi.single i 1))
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card]

/-- **Khovanskii's Degree Theorem**: for any nonempty finite `A : Finset (ι → ℤ)` (`[Fintype ι]`)
whose difference set generates `ι → ℤ`, `A.khovanskiiPoly` has exact `natDegree = Fintype.card ι`.
-/
theorem khovanskiiPoly_natDegree_eq_card {ι : Type*} [Fintype ι] {A : Finset (ι → ℤ)}
    (hA : A.Nonempty)
    (hspan : AddSubgroup.closure ((A : Set (ι → ℤ)) - (A : Set (ι → ℤ))) = ⊤) :
    (A.khovanskiiPoly).natDegree = Fintype.card ι := by
  have hdim : affineDim (latticePolytope A) = Fintype.card ι :=
    affineDim_latticePolytope_eq_card_of_closure_sub_eq_top hspan
  have hvol_pos : 0 < normalizedVolume (latticePolytope A) :=
    (normalizedVolume_pos_iff_affineDim_eq_card (latticePolytope_nonempty_iff.mpr hA)
      (isBounded_latticePolytope A) (convex_latticePolytope A)).mpr hdim
  rw [normalizedVolume_def] at hvol_pos
  have hvol_real_pos : 0 < Measure.real volume (latticePolytope A) :=
    pos_of_mul_pos_right hvol_pos (Nat.cast_nonneg _)
  have hcoeff := coeff_card_khovanskiiPoly_eq_volume hspan
  have hcoeff_ne : (A.khovanskiiPoly).coeff (Fintype.card ι) ≠ 0 := by
    intro h0
    rw [h0, Rat.cast_zero] at hcoeff
    exact hvol_real_pos.ne hcoeff
  exact le_antisymm (khovanskiiPoly_natDegree_le_card A)
    (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)

/-- **Khovanskii's Unconditional Natural-Degree Theorem**: whenever `A - A` generates `ι → ℤ`,
`(A.khovanskiiPoly).natDegree = Fintype.card ι` (including `A = ∅` when `IsEmpty ι`). -/
theorem khovanskiiPoly_natDegree_eq_card_of_closure_sub_eq_top {ι : Type*} [Fintype ι]
    {A : Finset (ι → ℤ)}
    (hspan : AddSubgroup.closure ((A : Set (ι → ℤ)) - (A : Set (ι → ℤ))) = ⊤) :
    (A.khovanskiiPoly).natDegree = Fintype.card ι := by
  by_cases hA : A.Nonempty
  · exact khovanskiiPoly_natDegree_eq_card hA hspan
  · have hι : IsEmpty ι := ⟨fun i ↦ hA (@nonempty_of_closure_sub_eq_top ι ⟨i⟩ A hspan)⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp hA, khovanskiiPoly_empty, Polynomial.natDegree_zero,
      Fintype.card_eq_zero]

/-- **Khovanskii's Degree Theorem** (`WithBot ℕ` `Polynomial.degree` form). -/
theorem khovanskiiPoly_degree_eq_card {ι : Type*} [Fintype ι] {A : Finset (ι → ℤ)}
    (hA : A.Nonempty)
    (hspan : AddSubgroup.closure ((A : Set (ι → ℤ)) - (A : Set (ι → ℤ))) = ⊤) :
    (A.khovanskiiPoly).degree = Fintype.card ι := by
  rw [Polynomial.degree_eq_natDegree (khovanskiiPoly_ne_zero_iff.mpr hA),
    khovanskiiPoly_natDegree_eq_card hA hspan]

/-- **Khovanskii's Leading-Coefficient Volume Theorem**: for any nonempty finite
`A : Finset (ι → ℤ)` (`[Fintype ι]`) whose difference set generates `ι → ℤ`, the leading
coefficient of `A.khovanskiiPoly` equals
`Measure.real volume (LatticePolytope.latticePolytope A)`. -/
theorem leadingCoeff_khovanskiiPoly_eq_volume {ι : Type*} [Fintype ι] {A : Finset (ι → ℤ)}
    (hA : A.Nonempty)
    (hspan : AddSubgroup.closure ((A : Set (ι → ℤ)) - (A : Set (ι → ℤ))) = ⊤) :
    ((A.khovanskiiPoly).leadingCoeff : ℝ) = Measure.real volume (latticePolytope A) := by
  rw [Polynomial.leadingCoeff, khovanskiiPoly_natDegree_eq_card hA hspan,
    coeff_card_khovanskiiPoly_eq_volume hspan]

/-- **Khovanskii's Unconditional Leading-Coefficient Volume Theorem**: whenever `A - A` generates
`ι → ℤ`, `((A.khovanskiiPoly).leadingCoeff : ℝ)` equals
`Measure.real volume (LatticePolytope.latticePolytope A)` (including `A = ∅` when `IsEmpty ι`). -/
theorem leadingCoeff_khovanskiiPoly_eq_volume_of_closure_sub_eq_top {ι : Type*} [Fintype ι]
    {A : Finset (ι → ℤ)}
    (hspan : AddSubgroup.closure ((A : Set (ι → ℤ)) - (A : Set (ι → ℤ))) = ⊤) :
    ((A.khovanskiiPoly).leadingCoeff : ℝ) = Measure.real volume (latticePolytope A) := by
  rw [Polynomial.leadingCoeff, khovanskiiPoly_natDegree_eq_card_of_closure_sub_eq_top hspan,
    coeff_card_khovanskiiPoly_eq_volume hspan]

/-- Normalized lattice volume form of Khovanskii's leading-coefficient theorem:
`|ι|! * leadingCoeff (khovanskiiPoly A) = normalizedVolume (latticePolytope A)`. -/
theorem factorial_mul_leadingCoeff_khovanskiiPoly_eq_normalizedVolume {ι : Type*} [Fintype ι]
    {A : Finset (ι → ℤ)} (hA : A.Nonempty)
    (hspan : AddSubgroup.closure ((A : Set (ι → ℤ)) - (A : Set (ι → ℤ))) = ⊤) :
    ((Fintype.card ι).factorial : ℝ) * ((A.khovanskiiPoly).leadingCoeff : ℝ) =
      normalizedVolume (latticePolytope A) := by
  rw [normalizedVolume_def, leadingCoeff_khovanskiiPoly_eq_volume hA hspan]

/-- **Khovanskii's Sumset Polynomial Growth Theorem (`Fin d → ℤ` form)**: for every finite subset
`A : Finset (Fin d → ℤ)`, there exists `p : ℚ[X]` of degree at most `d` agreeing with `#(h • A)`
for all sufficiently large `h : ℕ`; whenever `A.Nonempty` and `A - A` generates `Fin d → ℤ`,
`p.natDegree = d`, `p.degree = d`, and `(p.leadingCoeff : ℝ)` equals the Euclidean Lebesgue volume
of `convexHull ℝ ((fun z i ↦ (z i : ℝ)) '' (A : Set (Fin d → ℤ)))`. -/
theorem khovanskii_sumset_polynomial_growth (d : ℕ) (A : Finset (Fin d → ℤ)) :
    ∃ p : ℚ[X], p.natDegree ≤ d ∧
      (∃ H : ℕ, ∀ h ≥ H, ((#(h • A) : ℕ) : ℚ) = p.eval (h : ℚ)) ∧
      (A.Nonempty → AddSubgroup.closure ((A : Set (Fin d → ℤ)) - (A : Set (Fin d → ℤ))) = ⊤ →
        p.natDegree = d ∧ p.degree = d ∧
          (p.leadingCoeff : ℝ) =
            Measure.real volume
              (convexHull ℝ ((fun z i ↦ (z i : ℝ)) '' (A : Set (Fin d → ℤ))))) := by
  refine ⟨A.khovanskiiPoly, ?_, exists_eventually_card_nsmul_eq_khovanskiiPoly A,
    fun hA hspan ↦ ?_⟩
  · simpa using khovanskiiPoly_natDegree_le_card A
  · refine ⟨?_, ?_, ?_⟩
    · simpa using khovanskiiPoly_natDegree_eq_card hA hspan
    · simpa using khovanskiiPoly_degree_eq_card hA hspan
    · have hvol := leadingCoeff_khovanskiiPoly_eq_volume hA hspan
      rw [latticePolytope_def] at hvol
      have himg : intCast '' (A : Set (Fin d → ℤ)) =
          (fun z : Fin d → ℤ ↦ fun i : Fin d ↦ (z i : ℝ)) '' (A : Set (Fin d → ℤ)) := rfl
      simpa only [himg] using hvol

end LatticeSumset

/-! ### 3. Explicit lattice benchmarks and hypothesis sharpness -/

section LatticeBenchmarks

private lemma nsmul_fin1_zero_two_three (h : ℕ) (hh : 1 ≤ h) :
    h • ({![0], ![2], ![3]} : Finset (Fin 1 → ℤ)) =
      ((Finset.Icc (0 : ℤ) (3 * h)).erase 1).image (fun x _ ↦ x) := by
  let A : Finset (Fin 1 → ℤ) := {![0], ![2], ![3]}
  let S (n : ℕ) : Finset (Fin 1 → ℤ) :=
    ((Finset.Icc (0 : ℤ) (3 * n)).erase 1).image (fun x _ ↦ x)
  change h • A = S h
  induction h, hh using Nat.le_induction with
  | base =>
    ext v
    simp only [one_nsmul, A, S, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_erase, Finset.mem_Icc]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, ⟨by omega, by omega, by omega⟩, by ext i; simp⟩
      · exact ⟨2, ⟨by omega, by omega, by omega⟩, by ext i; simp⟩
      · exact ⟨3, ⟨by omega, by omega, by omega⟩, by ext i; simp⟩
    · rintro ⟨x, ⟨hx1, hx0, hx3⟩, rfl⟩
      rcases show x = 0 ∨ x = 2 ∨ x = 3 by omega with rfl | rfl | rfl
      · left; ext i; simp
      · right; left; ext i; simp
      · right; right; ext i; simp
  | succ k hk ih =>
    rw [succ_nsmul, ih]
    ext v
    simp only [Finset.mem_add, Finset.mem_image, Finset.mem_erase, Finset.mem_Icc, S, A,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, ⟨x, ⟨hx1, hx0, hx3⟩, rfl⟩, _, (rfl | rfl | rfl), rfl⟩
      · exact ⟨x, ⟨hx1, hx0, by omega⟩, by ext i; simp⟩
      · exact ⟨x + 2, ⟨by omega, by omega, by omega⟩, by ext i; simp⟩
      · exact ⟨x + 3, ⟨by omega, by omega, by omega⟩, by ext i; simp⟩
    · rintro ⟨y, ⟨hy1, hy0, hy3⟩, rfl⟩
      by_cases hyk : y ≤ 3 * k
      · exact ⟨fun _ ↦ y, ⟨y, ⟨hy1, hy0, hyk⟩, rfl⟩, ![0], Or.inl rfl, by ext i; simp⟩
      · by_cases hy31 : y = 3 * k + 1
        · exact ⟨fun _ ↦ y - 2, ⟨y - 2, ⟨by omega, by omega, by omega⟩, rfl⟩,
            ![2], Or.inr (Or.inl rfl), by ext i; simp⟩
        · exact ⟨fun _ ↦ y - 3, ⟨y - 3, ⟨by omega, by omega, by omega⟩, rfl⟩,
            ![3], Or.inr (Or.inr rfl), by ext i; simp⟩

/-- Benchmark 1: for `A = {![0], ![2], ![3]} : Finset (Fin 1 → ℤ)`, `A.khovanskiiPoly = 3 * X`
has degree `1` and leading coefficient `3 = volume.real (latticePolytope A)`, and agreement fails
at `h = 0` (`#(0 • A) = 1 ≠ 0`). -/
theorem khovanskiiPoly_zero_two_three :
    let A : Finset (Fin 1 → ℤ) := {![0], ![2], ![3]}
    A.khovanskiiPoly = 3 * Polynomial.X ∧
      (A.khovanskiiPoly).natDegree = 1 ∧
      ((A.khovanskiiPoly).leadingCoeff : ℝ) = 3 ∧
      Measure.real volume (latticePolytope A) = 3 ∧
      ((#(0 • A) : ℕ) : ℚ) ≠ (A.khovanskiiPoly).eval (0 : ℚ) := by
  let A : Finset (Fin 1 → ℤ) := {![0], ![2], ![3]}
  have hpoly : A.khovanskiiPoly = 3 * Polynomial.X := by
    refine (eq_khovanskiiPoly_of_eventually_eval ⟨1, fun h hh ↦ ?_⟩).symm
    rw [nsmul_fin1_zero_two_three h hh]
    have hinj : Function.Injective (fun x : ℤ ↦ (fun _ : Fin 1 ↦ x)) := fun _ _ hxy ↦
      congrFun hxy 0
    rw [Finset.card_image_of_injective _ hinj,
      Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
      Int.card_Icc, sub_zero]
    have hnat : ((3 * (h : ℤ) + 1).toNat - 1 : ℕ) = 3 * h := by omega
    rw [hnat]
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    push_cast
    ring
  have hspan : AddSubgroup.closure ((A : Set (Fin 1 → ℤ)) - (A : Set (Fin 1 → ℤ))) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have h1 : (![1] : Fin 1 → ℤ) ∈
        AddSubgroup.closure ((A : Set (Fin 1 → ℤ)) - (A : Set (Fin 1 → ℤ))) := by
      refine AddSubgroup.subset_closure ⟨![3], by simp [A], ![2], by simp [A], ?_⟩
      ext i; simp
    have hz : z = z 0 • (![1] : Fin 1 → ℤ) := by ext i; rw [Fin.fin_one_eq_zero i]; simp
    rw [hz]
    exact AddSubgroup.zsmul_mem _ h1 (z 0)
  have hlc_vol := leadingCoeff_khovanskiiPoly_eq_volume (by simp [A]) hspan
  have h3_eq : (3 * Polynomial.X : ℚ[X]) = Polynomial.C (3 : ℚ) * Polynomial.X := by ext n; simp
  have hlc_val : (3 * Polynomial.X : ℚ[X]).leadingCoeff = 3 := by
    rw [h3_eq, Polynomial.leadingCoeff_C_mul_X]
  have hdeg_val : (3 * Polynomial.X : ℚ[X]).natDegree = 1 := by
    rw [h3_eq, Polynomial.natDegree_C_mul_X _ (by norm_num)]
  refine ⟨hpoly, ?_, ?_, ?_, ?_⟩
  · rw [hpoly, hdeg_val]
  · rw [hpoly, hlc_val]; norm_num
  · rw [← hlc_vol, hpoly, hlc_val]; norm_num
  · rw [hpoly]; simp

/-- Sharpness witness for `AddSubgroup.closure (A - A) = ⊤`: for `A = {![0], ![2]}` in
`Fin 1 → ℤ`, `A.khovanskiiPoly = X + 1` has leading coefficient `1`, whereas
`Measure.real volume (latticePolytope A) = 2 ≠ 1` because `A - A` generates `2ℤ ≠ ℤ`. -/
theorem khovanskiiPoly_zero_two :
    let A : Finset (Fin 1 → ℤ) := {![0], ![2]}
    AddSubgroup.closure ((A : Set (Fin 1 → ℤ)) - (A : Set (Fin 1 → ℤ))) ≠ ⊤ ∧
      A.khovanskiiPoly = Polynomial.X + 1 ∧
      ((A.khovanskiiPoly).leadingCoeff : ℝ) = 1 ∧
      Measure.real volume (latticePolytope A) = 2 := by
  let A : Finset (Fin 1 → ℤ) := {![0], ![2]}
  have hnot_top : AddSubgroup.closure ((A : Set (Fin 1 → ℤ)) - (A : Set (Fin 1 → ℤ))) ≠ ⊤ := by
    intro htop
    let D : AddSubgroup (Fin 1 → ℤ) :=
      { carrier := {z | Even (z 0)}
        zero_mem' := by simp
        add_mem' := fun ha hb ↦ by simpa using ha.add hb
        neg_mem' := fun ha ↦ by simpa using ha.neg }
    have hsub : AddSubgroup.closure ((A : Set (Fin 1 → ℤ)) - (A : Set (Fin 1 → ℤ))) ≤ D := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      simp only [A, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [D]
    have h1 : (![1] : Fin 1 → ℤ) ∈ D := hsub (htop ▸ trivial)
    simp [D] at h1
  have hpoly : A.khovanskiiPoly = Polynomial.X + 1 := by
    let f : ℕ →+ (Fin 1 → ℤ) :=
      { toFun := fun n _ ↦ 2 * (n : ℤ)
        map_zero' := by ext i; simp
        map_add' := fun a b ↦ by ext i; simp only [Pi.add_apply]; push_cast; ring }
    have hf_inj : Function.Injective f := fun a b h ↦ by
      have h0 := congrFun h 0
      dsimp [f] at h0
      omega
    have hA_img : A = ({0, 1} : Finset ℕ).image f := by
      ext v
      simp only [A, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨0, Or.inl rfl, by ext i; simp [f]⟩
        · exact ⟨1, Or.inr rfl, by ext i; simp [f]⟩
      · rintro ⟨n, rfl | rfl, rfl⟩
        · left; ext i; simp [f]
        · right; ext i; simp [f]
    rw [hA_img, khovanskiiPoly_image_of_injective hf_inj, khovanskiiPoly_zero_one]
  have hvol : Measure.real volume (latticePolytope A) = 2 := by
    have hset : latticePolytope A = Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 2 := by
      ext x
      rw [mem_latticePolytope_iff_exists_weights]
      simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const, Fin.forall_fin_one]
      constructor
      · rintro ⟨c, hc0, hcsum, rfl⟩
        have hx0 : (∑ v : A, c v • intCast v.val) 0 = ∑ v : A, c v * (v.val 0 : ℝ) := by
          simp [intCast_apply]
        rw [hx0]
        constructor
        · refine Finset.sum_nonneg fun v _ ↦ mul_nonneg (hc0 v) ?_
          have hv := v.property
          simp only [A, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with hv | hv <;> simp [hv]
        · calc
            ∑ v : A, c v * (v.val 0 : ℝ) ≤ ∑ v : A, c v * 2 := by
              refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (hc0 v)
              have hv := v.property
              simp only [A, Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with hv | hv <;> simp [hv]
            _ = (∑ v : A, c v) * 2 := (Finset.sum_mul _ _ _).symm
            _ = 2 := by rw [hcsum, one_mul]
      · rintro ⟨hx0, hx2⟩
        let v₀ : A := ⟨![0], by simp [A]⟩
        let v₁ : A := ⟨![2], by simp [A]⟩
        have hv01 : v₀ ≠ v₁ := fun h ↦ by
          have := congrArg (fun u : A ↦ u.val 0) h
          simp [v₀, v₁] at this
        have huniv : (Finset.univ : Finset A) = {v₀, v₁} := by
          ext v
          have hv := v.property
          simp only [A, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with hv | hv <;> simp [v₀, v₁, Subtype.ext_iff, hv]
        refine ⟨fun v ↦ if v = v₁ then x 0 / 2 else 1 - x 0 / 2, fun v ↦ ?_, ?_, ?_⟩
        · by_cases hv : v = v₁ <;> simp only [hv, ↓reduceIte] <;> linarith
        · rw [huniv, Finset.sum_insert (by simp [hv01]), Finset.sum_singleton]
          simp [hv01]
        · rw [huniv, Finset.sum_insert (by simp [hv01]), Finset.sum_singleton]
          ext i
          rw [Fin.fin_one_eq_zero i]
          simp only [↓reduceIte, hv01, v₀, v₁, intCast_apply, Matrix.cons_val_zero, Int.cast_zero,
            Int.cast_ofNat, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
    rw [Measure.real, hset, volume_pi_pi, Fin.prod_univ_one, Real.volume_Icc]
    norm_num
  have hlc : (Polynomial.X + 1 : ℚ[X]).leadingCoeff = 1 :=
    (Polynomial.monic_X_add_C 1).leadingCoeff
  refine ⟨hnot_top, hpoly, ?_, hvol⟩
  rw [hpoly, hlc]
  norm_num

/-- Benchmark 2 (2D unimodular simplex): for
`S = {![0, 0], ![1, 0], ![0, 1]} : Finset (Fin 2 → ℤ)`,
`S.khovanskiiPoly = (1 / 2 : ℚ) • ((Polynomial.X + 1) * (Polynomial.X + 2))` has degree `2`,
leading coefficient `1 / 2 = volume.real (latticePolytope S)`, and normalized volume `1`. -/
theorem khovanskiiPoly_unitSimplex_fin_two :
    let S : Finset (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![0, 1]}
    S.khovanskiiPoly = ((1 / 2 : ℚ) • ((Polynomial.X + 1) * (Polynomial.X + 2))) ∧
      (S.khovanskiiPoly).natDegree = 2 ∧
      ((S.khovanskiiPoly).leadingCoeff : ℝ) = 1 / 2 ∧
      Measure.real volume (latticePolytope S) = 1 / 2 ∧
      normalizedVolume (latticePolytope S) = 1 := by
  let S : Finset (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![0, 1]}
  have hnsmul : ∀ h : ℕ, h • S =
      ((weightSimplex 3 h).image fun u ↦ ![((u 0 : ℤ)), ((u 1 : ℤ))]) := by
    intro h
    ext v
    simp only [Finset.mem_image, mem_weightSimplex]
    constructor
    · intro hv
      induction h generalizing v with
      | zero =>
        rw [zero_nsmul, mem_zero] at hv
        subst hv
        exact ⟨0, by simp, by ext i; fin_cases i <;> simp⟩
      | succ k ih =>
        rw [succ_nsmul, mem_add] at hv
        rcases hv with ⟨y, hy, a, ha, rfl⟩
        obtain ⟨u, husum, rfl⟩ := ih y hy
        have hstep : ∀ j : Fin 3, ∑ i : Fin 3, (u + (Pi.single j 1 : Fin 3 → ℕ)) i = k + 1 :=
          fun j ↦ by
          simp only [Pi.add_apply, Finset.sum_add_distrib, husum]
          have h1 : (∑ i : Fin 3, (Pi.single j (1 : ℕ) : Fin 3 → ℕ) i) = 1 := by simp
          omega
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · exact ⟨u + Pi.single 2 1, hstep 2, by ext i; fin_cases i <;> simp⟩
        · exact ⟨u + Pi.single 0 1, hstep 0, by ext i; fin_cases i <;> simp⟩
        · exact ⟨u + Pi.single 1 1, hstep 1, by ext i; fin_cases i <;> simp⟩
    · rintro ⟨u, husum, rfl⟩
      induction h generalizing u with
      | zero =>
        have hu0 : u = 0 := by
          ext i
          exact Nat.le_zero.mp ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i)).trans_eq husum)
        subst hu0
        rw [zero_nsmul, mem_zero]
        ext i; fin_cases i <;> simp
      | succ k ih =>
        have hpos : 0 < ∑ i, u i := by rw [husum]; exact Nat.succ_pos k
        obtain ⟨j, -, hjpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
        let u' : Fin 3 → ℕ := Function.update u j (u j - 1)
        have hu_eq : u = u' + Pi.single j 1 := by
          ext i
          by_cases hi : i = j
          · subst hi
            simp only [u', Pi.add_apply, Function.update_self, Pi.single_eq_same]
            omega
          · simp [u', hi]
        have hu'sum : ∑ i, u' i = k := by
          have := congrArg (fun f : Fin 3 → ℕ ↦ ∑ i, f i) hu_eq
          rw [husum] at this
          simp only [Pi.add_apply, Finset.sum_add_distrib] at this
          have hdj : (∑ i : Fin 3, (Pi.single j (1 : ℕ) : Fin 3 → ℕ) i) = 1 := by simp
          omega
        have huv : ![((u 0 : ℤ)), ((u 1 : ℤ))] =
            ![((u' 0 : ℤ)), ((u' 1 : ℤ))] + ![(((Pi.single j (1 : ℕ) : Fin 3 → ℕ) 0 : ℤ)),
              (((Pi.single j (1 : ℕ) : Fin 3 → ℕ) 1 : ℤ))] := by
          ext i
          have hc0 := congrFun hu_eq 0
          have hc1 := congrFun hu_eq 1
          fin_cases i <;> simp [hc0, hc1]
        rw [succ_nsmul, huv]
        refine Finset.add_mem_add (ih u' hu'sum) ?_
        fin_cases j <;> simp [S]
  have hpoly : S.khovanskiiPoly = ((1 / 2 : ℚ) • ((Polynomial.X + 1) * (Polynomial.X + 2))) := by
    refine (eq_khovanskiiPoly_of_eventually_eval ⟨0, fun h _ ↦ ?_⟩).symm
    rw [hnsmul h]
    have hinj : ∀ u₁ ∈ weightSimplex 3 h, ∀ u₂ ∈ weightSimplex 3 h,
        ![(u₁ 0 : ℤ), (u₁ 1 : ℤ)] = ![(u₂ 0 : ℤ), (u₂ 1 : ℤ)] → u₁ = u₂ := by
      intro u₁ hu₁ u₂ hu₂ heq
      rw [mem_weightSimplex] at hu₁ hu₂
      have h0 : u₁ 0 = u₂ 0 := Int.ofNat.inj (by simpa using congrFun heq 0)
      have h1 : u₁ 1 = u₂ 1 := Int.ofNat.inj (by simpa using congrFun heq 1)
      have hsum₁ : u₁ 0 + u₁ 1 + u₁ 2 = h := by simpa [Fin.sum_univ_three] using hu₁
      have hsum₂ : u₂ 0 + u₂ 1 + u₂ 2 = h := by simpa [Fin.sum_univ_three] using hu₂
      ext i
      fin_cases i
      · exact h0
      · exact h1
      · change u₁ 2 = u₂ 2; omega
    rw [Finset.card_image_of_injOn (fun u₁ hu₁ u₂ hu₂ heq ↦ hinj u₁ hu₁ u₂ hu₂ heq),
      card_weightSimplex 2 h]
    have hchoose :
        ∀ n : ℕ, ((n + 2).choose 2 : ℚ) = (1 / 2 : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2) :=
      fun n ↦ by
        induction n with
        | zero => norm_num
        | succ m ih =>
          rw [show m + 1 + 2 = (m + 2) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]
          push_cast
          rw [ih]
          ring
    rw [hchoose h, Polynomial.smul_eq_C_mul]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_ofNat]
    ring
  have hspan : AddSubgroup.closure ((S : Set (Fin 2 → ℤ)) - (S : Set (Fin 2 → ℤ))) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hmem :
        ∀ v ∈ S, v ∈ AddSubgroup.closure ((S : Set (Fin 2 → ℤ)) - (S : Set (Fin 2 → ℤ))) :=
      fun v hv ↦ AddSubgroup.subset_closure
        ⟨v, hv, ![0, 0], by simp [S], by ext i; fin_cases i <;> simp⟩
    have hz : z = z 0 • (![1, 0] : Fin 2 → ℤ) + z 1 • (![0, 1] : Fin 2 → ℤ) := by
      ext i; fin_cases i <;> simp
    rw [hz]
    exact add_mem (AddSubgroup.zsmul_mem _ (hmem _ (by simp [S])) (z 0))
      (AddSubgroup.zsmul_mem _ (hmem _ (by simp [S])) (z 1))
  have hdeg2 : (S.khovanskiiPoly).natDegree = 2 :=
    (khovanskiiPoly_natDegree_eq_card (by simp [S]) hspan).trans (Fintype.card_fin 2)
  have hvol := leadingCoeff_khovanskiiPoly_eq_volume (by simp [S]) hspan
  have hnvol := factorial_mul_leadingCoeff_khovanskiiPoly_eq_normalizedVolume (by simp [S]) hspan
  have hlc : (S.khovanskiiPoly).leadingCoeff = 1 / 2 := by
    have hexp : ((Polynomial.X + 1 : ℚ[X]) * (Polynomial.X + 2)) =
        Polynomial.X ^ 2 + Polynomial.X + Polynomial.X + Polynomial.X + 1 + 1 := by ring
    rw [Polynomial.leadingCoeff, hdeg2, hpoly, hexp]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  refine ⟨hpoly, hdeg2, ?_, ?_, ?_⟩
  · rw [hlc]; norm_num
  · rw [← hvol, hlc]; norm_num
  · rw [← hnvol, hlc, Fintype.card_fin]
    norm_num [Nat.factorial]

end LatticeBenchmarks

end Finset
