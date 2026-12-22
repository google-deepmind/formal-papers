module

public import PaperLib.NumberTheory.GeometryOfNumbers.RankinL1
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# $\ell_1$ Minkowski--Hlawka Lower Bound

Minimum attainment for the first $\ell_1$ successive minimum `ZLattice.l1MinNorm`, the
attainment-based Hermite inequality `ZLattice.exists_ne_zero_mem_l1Norm_le_hermite`, and the
Minkowski--Hlawka lower bound `(n!) ^ (1 / n) / 2 ≤ ZLattice.l1HermiteConst n` (for `2 ≤ n`),
proved via an elementary prime-lattice averaging argument over lines in `(ZMod p) ^ n`, together
with its exponential lower bound `n / (2 * Real.exp 1) ≤ ZLattice.l1HermiteConst n` and
asymptotic corollary.

All results are proved under standard Lean axioms.

## Main declarations

- `ZLattice.exists_l1Norm_eq_l1MinNorm`: attainment of `ZLattice.l1MinNorm L` at a nonzero
  lattice vector for any full discrete `ℤ`-lattice `L` in `Fin d → ℝ` (`1 ≤ d`).
- `ZLattice.exists_ne_zero_mem_l1Norm_le_hermite`: existence of a nonzero vector `v ∈ L` with
  `ZLattice.l1Norm v ≤ ZLattice.l1HermiteConst d * (ZLattice.covolume L volume) ^ (1 / d)`.
- `ZLattice.factorial_rpow_div_two_le_l1HermiteConst`: the $\ell_1$ Minkowski--Hlawka lower bound
  `(n!) ^ (1 / n) / 2 ≤ ZLattice.l1HermiteConst n` for `2 ≤ n`.
- `ZLattice.div_two_exp_one_le_l1HermiteConst`: the linear lower bound
  `n / (2 * Real.exp 1) ≤ ZLattice.l1HermiteConst n` for `2 ≤ n`.
- `ZLattice.le_two_mul_exp_one_of_l1HermiteConst_le`: asymptotic optimality of the slope
  `1 / (2 * Real.exp 1)`.

## References

* Curtis Bright, *A New Lower Bound in the $abc$ Conjecture*, arXiv:2301.11056 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Module Set Submodule
open scoped ENNReal Pointwise Topology

namespace ZLattice

/-! ### 1. Minimum Attainment and $\ell_1$ Hermite Constant Bound -/

/-- Every full `ℤ`-lattice in `Fin d → ℝ` (`1 ≤ d`) contains a nonzero vector. -/
private theorem exists_ne_zero_mem_lattice_of_pos {d : ℕ} (hd : 1 ≤ d)
    (L : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ v ∈ L, v ≠ 0 := by
  by_contra! hall
  have hspan : Submodule.span ℝ (L : Set (Fin d → ℝ)) ≤ (⊥ : Submodule ℝ (Fin d → ℝ)) :=
    (Submodule.span_mono fun v hv ↦ Set.mem_singleton_iff.mpr (hall v hv)).trans (by simp)
  rw [IsZLattice.span_top (K := ℝ) (L := L)] at hspan
  exact (fun h0 ↦ by have := congrFun h0 ⟨0, hd⟩; simp at this :
    (Pi.single ⟨0, hd⟩ (1 : ℝ) : Fin d → ℝ) ≠ 0) ((Submodule.mem_bot ℝ).mp (hspan trivial))

/-- A discrete `ℤ`-submodule of `Fin d → ℝ` has only finitely many points in any $\ell_1$-ball. -/
private theorem finite_mem_lattice_l1Norm_le {d : ℕ} (L : Submodule ℤ (Fin d → ℝ))
    [DiscreteTopology L] (B : ℝ) : {v : Fin d → ℝ | v ∈ L ∧ l1Norm v ≤ B}.Finite := by
  refine (L.toAddSubgroup.finite_inter
    (Metric.isBounded_closedBall (x := (0 : Fin d → ℝ)) (r := max B 0))).subset ?_
  intro v ⟨hvL, hvB⟩; refine ⟨?_, hvL⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right B 0)]
  intro i; rw [Real.norm_eq_abs]
  exact ((Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j))
    (Finset.mem_univ i)).trans hvB).trans (le_max_left B 0)

/-- Every full discrete `ℤ`-lattice in `Fin d → ℝ` (`1 ≤ d`) attains `ZLattice.l1MinNorm L` at
some nonzero vector `v ∈ L`. -/
theorem exists_l1Norm_eq_l1MinNorm {d : ℕ} (hd : 1 ≤ d)
    (L : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ v ∈ L, v ≠ 0 ∧ ZLattice.l1Norm v = ZLattice.l1MinNorm L := by
  obtain ⟨v₀, hv₀L, hv₀0⟩ := exists_ne_zero_mem_lattice_of_pos hd L
  have hS_fin : {v | v ∈ L ∧ v ≠ 0 ∧ l1Norm v ≤ l1Norm v₀}.Finite :=
    (finite_mem_lattice_l1Norm_le L (l1Norm v₀)).subset fun _ h ↦ ⟨h.1, h.2.2⟩
  obtain ⟨v, hvS, hvmin⟩ := Finset.exists_min_image hS_fin.toFinset l1Norm
    ⟨v₀, hS_fin.mem_toFinset.mpr ⟨hv₀L, hv₀0, le_rfl⟩⟩
  obtain ⟨hvL, hv0, _⟩ := hS_fin.mem_toFinset.mp hvS
  refine ⟨v, hvL, hv0, le_antisymm ?_ ?_⟩
  · refine le_csInf ⟨l1Norm v₀, ⟨v₀, hv₀L, hv₀0, rfl⟩⟩ ?_
    rintro _ ⟨w, hwL, hw0, rfl⟩
    by_cases hwB : l1Norm w ≤ l1Norm v₀
    · exact hvmin w (hS_fin.mem_toFinset.mpr ⟨hwL, hw0, hwB⟩)
    · push Not at hwB
      exact (hvmin v₀ (hS_fin.mem_toFinset.mpr ⟨hv₀L, hv₀0, le_rfl⟩)).trans hwB.le
  · exact csInf_le ⟨0, by rintro _ ⟨w, _, _, rfl⟩; exact l1Norm_nonneg w⟩ ⟨v, hvL, hv0, rfl⟩

/-- The set of normalized first $\ell_1$ minima defining `l1HermiteConst d` is bounded above. -/
private theorem bddAbove_l1HermiteSet {d : ℕ} (hd : 1 ≤ d) :
    BddAbove {r : ℝ | ∃ (M : Submodule ℤ (Fin d → ℝ)) (_ : DiscreteTopology M)
      (_ : IsZLattice ℝ M),
      l1MinNorm M / (covolume M volume) ^ (1 / (d : ℝ)) = r} := by
  refine ⟨(d.factorial : ℝ) ^ (1 / (d : ℝ)), ?_⟩
  rintro _ ⟨M, hdisc, hlat, rfl⟩
  obtain ⟨w, hwM, hw0, hwB⟩ := exists_ne_zero_mem_l1Norm_le_factorial hd M
  have hminM : l1MinNorm M ≤ l1Norm w :=
    csInf_le ⟨0, by rintro _ ⟨u, _, _, rfl⟩; exact l1Norm_nonneg u⟩ ⟨w, hwM, hw0, rfl⟩
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (covolume_pos M volume) _)).mpr (hminM.trans hwB)

/-- Every full discrete `ℤ`-lattice `L` in `Fin d → ℝ` (`1 ≤ d`) contains a nonzero vector whose
$\ell_1$-norm is bounded by `ZLattice.l1HermiteConst d * (ZLattice.covolume L volume) ^ (1 / d)`. -/
theorem exists_ne_zero_mem_l1Norm_le_hermite {d : ℕ} (hd : 1 ≤ d)
    (L : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ v ∈ L, v ≠ 0 ∧ ZLattice.l1Norm v ≤
      ZLattice.l1HermiteConst d * (ZLattice.covolume L volume) ^ (1 / (d : ℝ)) := by
  obtain ⟨v, hvL, hv0, hveq⟩ := exists_l1Norm_eq_l1MinNorm hd L
  have hle : l1MinNorm L / (covolume L volume) ^ (1 / (d : ℝ)) ≤ l1HermiteConst d :=
    le_csSup (bddAbove_l1HermiteSet hd) ⟨L, ‹_›, ‹_›, rfl⟩
  refine ⟨v, hvL, hv0, ?_⟩
  rw [hveq]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (covolume_pos L volume) _)).mp hle

/-! ### 2. Prime-Lattice Averaging Helpers for the Minkowski--Hlawka Bound -/

private def intCastLin (n : ℕ) : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℝ) where
  toFun x i := (x i : ℝ)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

private theorem intCastLin_injective (n : ℕ) : Function.Injective (intCastLin n) :=
  fun _ _ h ↦ funext fun i ↦ Int.cast_injective (congrFun h i)

private noncomputable def stdLattice (n : ℕ) : Submodule ℤ (Fin n → ℝ) :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))

private theorem range_intCastLin (n : ℕ) : LinearMap.range (intCastLin n) = stdLattice n := by
  ext y
  rw [LinearMap.mem_range, stdLattice, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx ▸ funext fun i ↦ by simp [intCastLin, Pi.single_apply]⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, hx ▸ funext fun i ↦ by simp [intCastLin, Pi.single_apply]⟩⟩

private theorem covolume_stdLattice (n : ℕ) : covolume (stdLattice n) volume = 1 := by
  let b := Pi.basisFun ℝ (Fin n)
  rw [stdLattice,
    covolume_eq_measure_fundamentalDomain _ volume (ZSpan.isAddFundamentalDomain' b volume),
    ZSpan.fundamentalDomain_pi_basisFun, Measure.real, Real.volume_pi_Ico]
  simp

private def modPrimeLin (n p : ℕ) : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ZMod p) where
  toFun x i := (x i : ZMod p)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

private theorem modPrimeLin_surjective (n p : ℕ) :
    Function.Surjective (modPrimeLin n p) := by
  intro y
  choose x hx using fun i ↦ ZMod.intCast_surjective (y i)
  exact ⟨x, funext hx⟩

private def primeSubmodule (n p : ℕ) (v : Fin n → ZMod p) : Submodule ℤ (Fin n → ℤ) :=
  ((Submodule.span (ZMod p) {v}).restrictScalars ℤ).comap (modPrimeLin n p)

private def primeLattice (n p : ℕ) (v : Fin n → ZMod p) : Submodule ℤ (Fin n → ℝ) :=
  (primeSubmodule n p v).map (intCastLin n)

private theorem primeLattice_le_stdLattice (n p : ℕ) (v : Fin n → ZMod p) :
    primeLattice n p v ≤ stdLattice n := by
  rw [← range_intCastLin, ← Submodule.map_top]
  exact Submodule.map_mono le_top

private theorem smul_mem_primeLattice (n p : ℕ) (v : Fin n → ZMod p)
    {y : Fin n → ℝ} (hy : y ∈ stdLattice n) : (p : ℤ) • y ∈ primeLattice n p v := by
  obtain ⟨x, rfl⟩ := (range_intCastLin n ▸ hy : y ∈ LinearMap.range (intCastLin n))
  rw [← map_smul]
  refine Submodule.mem_map_of_mem ?_
  have hzero : modPrimeLin n p ((p : ℤ) • x) = 0 := funext fun i ↦ by simp [modPrimeLin]
  rw [primeSubmodule, Submodule.mem_comap, Submodule.restrictScalars_mem, hzero]
  exact Submodule.zero_mem _

private theorem discreteTopology_primeLattice (n p : ℕ) (v : Fin n → ZMod p) :
    DiscreteTopology (primeLattice n p v) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  have : DiscreteTopology (stdLattice n) := ZSpan.discreteTopology_pi_basisFun
  let y : stdLattice n := ⟨x.val, primeLattice_le_stdLattice n p v x.property⟩
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp (isOpen_discrete ({y} : Set (stdLattice n)))
  refine isOpen_induced_iff.mpr ⟨U, hU_open, ?_⟩
  ext z
  have hz : (z : Fin n → ℝ) ∈ U ↔
      (⟨z.val, primeLattice_le_stdLattice n p v z.property⟩ : stdLattice n) ∈
        ({y} : Set (stdLattice n)) :=
    hU_eq ▸ Iff.rfl
  rw [Set.mem_preimage, hz, Set.mem_singleton_iff, Set.mem_singleton_iff,
    Subtype.ext_iff, Subtype.ext_iff]

private theorem isZLattice_primeLattice (n p : ℕ) (hp : 0 < p) (v : Fin n → ZMod p) :
    have : DiscreteTopology (primeLattice n p v) := discreteTopology_primeLattice n p v
    IsZLattice ℝ (primeLattice n p v) := by
  have : DiscreteTopology (primeLattice n p v) := discreteTopology_primeLattice n p v
  refine ⟨eq_top_iff.mpr ?_⟩
  rw [← (Pi.basisFun ℝ (Fin n)).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have hspan : ((p : ℤ) • Pi.basisFun ℝ (Fin n) i : Fin n → ℝ) ∈
      Submodule.span ℝ (primeLattice n p v : Set (Fin n → ℝ)) :=
    Submodule.subset_span (smul_mem_primeLattice n p v
      (Submodule.subset_span (Set.mem_range_self i)))
  rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul ℝ p] at hspan
  have hsmul := Submodule.smul_mem (Submodule.span ℝ (primeLattice n p v : Set (Fin n → ℝ)))
    (p : ℝ)⁻¹ hspan
  rwa [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne'), one_smul] at hsmul

private theorem relIndex_primeLattice {n p : ℕ} (hn : 1 ≤ n) [Fact p.Prime]
    {v : Fin n → ZMod p} (hv : v ≠ 0) :
    (primeLattice n p v).toAddSubgroup.relIndex (stdLattice n).toAddSubgroup = p ^ (n - 1) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  let S : Submodule ℤ (Fin n → ZMod p) := (Submodule.span (ZMod p) {v}).restrictScalars ℤ
  let φ : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ZMod p) ⧸ S := S.mkQ.comp (modPrimeLin n p)
  have hφ_surj : Function.Surjective φ :=
    (Submodule.mkQ_surjective S).comp (modPrimeLin_surjective n p)
  have hker : LinearMap.ker φ = primeSubmodule n p v := by
    ext x; simp [φ, primeSubmodule, S, Submodule.mkQ_apply]
  have heq_quot : ((Fin n → ℤ) ⧸ primeSubmodule n p v) ≃ₗ[ℤ] ((Fin n → ZMod p) ⧸ S) :=
    hker ▸ LinearMap.quotKerEquivOfSurjective φ hφ_surj
  have hcard_S : Nat.card S = p := by
    have hinj : Function.Injective (LinearMap.toSpanSingleton (ZMod p) (Fin n → ZMod p) v) :=
      fun a b hab ↦ smul_left_injective (ZMod p) hv (by simpa using hab)
    let eS : ZMod p ≃ₗ[ZMod p] Submodule.span (ZMod p) {v} :=
      (LinearEquiv.ofInjective _ hinj).trans
        (LinearEquiv.ofEq _ _ (LinearMap.range_toSpanSingleton v))
    change Nat.card (Submodule.span (ZMod p) {v}) = p
    rw [← Nat.card_congr eS.toEquiv, Nat.card_zmod]
  have hcard_quot : Nat.card ((Fin n → ℤ) ⧸ primeSubmodule n p v) = p ^ (n - 1) := by
    have hlag := S.toAddSubgroup.index_mul_card
    rw [AddSubgroup.index_eq_card, Nat.card_fun, Nat.card_zmod, Nat.card_fin] at hlag
    have hcard_eq : Nat.card ((Fin n → ℤ) ⧸ primeSubmodule n p v) =
        Nat.card ((Fin n → ZMod p) ⧸ S.toAddSubgroup) :=
      Nat.card_congr heq_quot.toEquiv
    have hcard_S' : Nat.card S.toAddSubgroup = p := hcard_S
    rw [← hcard_eq, hcard_S'] at hlag
    have hpow : p ^ n = p ^ (n - 1) * p := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    exact Nat.eq_of_mul_eq_mul_right hp_pos (hpow ▸ hlag)
  have hmap1 : (primeLattice n p v).toAddSubgroup =
      (primeSubmodule n p v).toAddSubgroup.map (intCastLin n).toAddMonoidHom := by
    ext x; simp [primeLattice]
  have hmap2 : (stdLattice n).toAddSubgroup =
      (⊤ : Submodule ℤ (Fin n → ℤ)).toAddSubgroup.map (intCastLin n).toAddMonoidHom := by
    rw [← range_intCastLin]; ext x; simp
  have hker_int : (intCastLin n).toAddMonoidHom.ker = ⊥ :=
    (AddMonoidHom.ker_eq_bot_iff _).mpr (intCastLin_injective n)
  rw [hmap1, hmap2, AddSubgroup.relIndex_map_map, hker_int, sup_bot_eq, sup_bot_eq,
    Submodule.top_toAddSubgroup, AddSubgroup.relIndex_top_right, AddSubgroup.index_eq_card]
  exact hcard_quot

private theorem covolume_primeLattice {n p : ℕ} (hn : 1 ≤ n) [Fact p.Prime]
    {v : Fin n → ZMod p} (hv : v ≠ 0) :
    have : DiscreteTopology (primeLattice n p v) := discreteTopology_primeLattice n p v
    have : IsZLattice ℝ (primeLattice n p v) :=
      isZLattice_primeLattice n p (Fact.out : p.Prime).pos v
    covolume (primeLattice n p v) volume = (p : ℝ) ^ (n - 1) := by
  have : DiscreteTopology (primeLattice n p v) := discreteTopology_primeLattice n p v
  have : IsZLattice ℝ (primeLattice n p v) :=
    isZLattice_primeLattice n p (Fact.out : p.Prime).pos v
  have : DiscreteTopology (stdLattice n) := ZSpan.discreteTopology_pi_basisFun
  have : IsZLattice ℝ (stdLattice n) := instIsZLatticeRealSpan (Pi.basisFun ℝ (Fin n))
  have hrel := covolume_div_covolume_eq_relIndex (primeLattice n p v) (stdLattice n)
    (primeLattice_le_stdLattice n p v)
  rwa [covolume_stdLattice, div_one, relIndex_primeLattice hn hv, Nat.cast_pow] at hrel

private noncomputable def unitCube (n : ℕ) (x : Fin n → ℤ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun i ↦ Set.Ioo ((x i : ℝ) - 1 / 2) ((x i : ℝ) + 1 / 2)

private theorem disjoint_unitCube {n : ℕ} {x y : Fin n → ℤ} (hxy : x ≠ y) :
    Disjoint (unitCube n x) (unitCube n y) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
  have h1 := hz1 i (Set.mem_univ i)
  have h2 := hz2 i (Set.mem_univ i)
  rcases Int.lt_or_lt_of_ne hi with hlt | hlt
  · have : (x i : ℝ) + 1 ≤ (y i : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
    linarith [h1.2, h2.1]
  · have : (y i : ℝ) + 1 ≤ (x i : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
    linarith [h1.1, h2.2]

private theorem unitCube_subset_lpBall {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    {x : Fin n → ℤ} (hx : l1Norm (fun i ↦ (x i : ℝ)) ≤ R) :
    unitCube n x ⊆ lpBall n 1 (R + (n : ℝ) / 2) := by
  intro y hy
  rw [mem_lpBall_iff, Real.rpow_one]
  have hlt : ∀ i : Fin n, |y i| < |(x i : ℝ)| + 1 / 2 := fun i ↦ by
    have hi := hy i (Set.mem_univ i)
    have habs : |y i - (x i : ℝ)| < 1 / 2 :=
      abs_sub_lt_iff.mpr ⟨by linarith [hi.2], by linarith [hi.1]⟩
    calc |y i| = |(x i : ℝ) + (y i - (x i : ℝ))| := by ring_nf
      _ ≤ |(x i : ℝ)| + |y i - (x i : ℝ)| := abs_add_le _ _
      _ < |(x i : ℝ)| + 1 / 2 := by linarith
  calc
    ∑ i : Fin n, |y i| ^ (1 : ℝ) = ∑ i : Fin n, |y i| := by simp
    _ < ∑ i : Fin n, (|(x i : ℝ)| + 1 / 2) :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i _ ↦ hlt i
    _ = l1Norm (fun i ↦ (x i : ℝ)) + (n : ℝ) / 2 := by
        rw [Finset.sum_add_distrib, l1Norm_def]; simp; ring
    _ ≤ R + (n : ℝ) / 2 := by linarith

private noncomputable def intBall (n : ℕ) (R : ℝ)
    [DecidablePred fun x : Fin n → ℤ ↦ x ≠ 0 ∧ l1Norm (fun i ↦ (x i : ℝ)) ≤ R] :
    Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(⌊R⌋₊ : ℤ)) (⌊R⌋₊ : ℤ)).filter
    fun x ↦ x ≠ 0 ∧ l1Norm (fun i ↦ (x i : ℝ)) ≤ R

private theorem mem_intBall_of_l1Norm_le {n : ℕ} {R : ℝ}
    [DecidablePred fun x : Fin n → ℤ ↦ x ≠ 0 ∧ l1Norm (fun i ↦ (x i : ℝ)) ≤ R]
    (hR : 0 ≤ R) {x : Fin n → ℤ} (hx0 : x ≠ 0) (hxR : l1Norm (fun i ↦ (x i : ℝ)) ≤ R) :
    x ∈ intBall n R := by
  rw [intBall, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun i ↦ Finset.mem_Icc.mpr ?_, hx0, hxR⟩
  have hi : |(x i : ℝ)| ≤ R :=
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg ((x j : ℝ))) (Finset.mem_univ i)).trans hxR
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hi
  have hint : |x i| ≤ (⌊R⌋₊ : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (Nat.le_floor_iff hR).mpr hi
  exact abs_le.mp hint

private theorem card_intBall_lt_prime_pow {n p : ℕ} (hn : 1 ≤ n) (hp : 0 < p)
    {R M ε : ℝ} [DecidablePred fun x : Fin n → ℤ ↦ x ≠ 0 ∧ l1Norm (fun i ↦ (x i : ℝ)) ≤ R]
    (hR : 0 ≤ R)
    (hR_bound : R + (n : ℝ) / 2 ≤ (M + ε) * (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)))
    (hMeps : (2 * (M + ε)) ^ n < (n.factorial : ℝ)) :
    (intBall n R).card < p ^ (n - 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hrad_pos : 0 < R + (n : ℝ) / 2 := by positivity
  have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hvol_pos : 0 < volume.real (lpBall n 1 (R + (n : ℝ) / 2)) := by
    rw [volume_real_l1Ball hrad_pos]; positivity
  have hvol_ne_top : volume (lpBall n 1 (R + (n : ℝ) / 2)) ≠ ∞ := fun htop ↦ by
    rw [Measure.real, htop, ENNReal.toReal_top] at hvol_pos
    exact lt_irrefl 0 hvol_pos
  have hsub : (⋃ x ∈ intBall n R, unitCube n x) ⊆ lpBall n 1 (R + (n : ℝ) / 2) :=
    Set.iUnion₂_subset fun x hx ↦
      unitCube_subset_lpBall hn (Finset.mem_filter.mp hx).2.2
  have hmeas_union : volume (⋃ x ∈ intBall n R, unitCube n x) = ((intBall n R).card : ℝ≥0∞) := by
    rw [measure_biUnion_finset (fun x _ y _ hxy ↦ disjoint_unitCube hxy)
      (fun x _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)]
    simp [unitCube, Real.volume_pi_Ioo]
    norm_num
  have hle_real : ((intBall n R).card : ℝ) ≤ volume.real (lpBall n 1 (R + (n : ℝ) / 2)) := by
    have hmono := measure_mono (μ := volume) hsub
    rw [hmeas_union] at hmono
    simpa [Measure.real] using ENNReal.toReal_mono hvol_ne_top hmono
  have hrpow_n : ((p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) ^ n = (p : ℝ) ^ (n - 1) := by
    rw [← Real.rpow_natCast ((p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) n,
      ← Real.rpow_mul hp_pos.le, div_mul_cancel₀ _ hn0.ne',
      ← Real.rpow_natCast (p : ℝ) (n - 1), Nat.cast_sub hn]
    norm_num
  have hvol_lt : volume.real (lpBall n 1 (R + (n : ℝ) / 2)) < (p : ℝ) ^ (n - 1) := by
    rw [volume_real_l1Ball hrad_pos]
    have hmul : (2 * ((M + ε) * (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)))) ^ n =
        (2 * (M + ε)) ^ n * ((p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) ^ n := by
      rw [← mul_assoc, mul_pow]
    calc
      (2 * (R + (n : ℝ) / 2)) ^ n / (n.factorial : ℝ) ≤
          (2 * ((M + ε) * (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)))) ^ n / (n.factorial : ℝ) := by
        gcongr
      _ = ((2 * (M + ε)) ^ n / (n.factorial : ℝ)) * (p : ℝ) ^ (n - 1) := by
        rw [hmul, mul_div_right_comm, hrpow_n]
      _ < 1 * (p : ℝ) ^ (n - 1) :=
        mul_lt_mul_of_pos_right ((div_lt_one hfac_pos).mpr hMeps) (pow_pos hp_pos _)
      _ = (p : ℝ) ^ (n - 1) := one_mul _
  exact_mod_cast hle_real.trans_lt hvol_lt

private theorem modPrimeLin_ne_zero_of_mem_intBall {n p : ℕ} [Fact p.Prime] {R : ℝ}
    [DecidablePred fun x : Fin n → ℤ ↦ x ≠ 0 ∧ l1Norm (fun i ↦ (x i : ℝ)) ≤ R]
    (hRp : R < p) {x : Fin n → ℤ} (hx : x ∈ intBall n R) : modPrimeLin n p x ≠ 0 := by
  obtain ⟨_, hx0, hxR⟩ := Finset.mem_filter.mp hx
  intro hzero
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  have hzi : (x i : ZMod p) = 0 := congrFun hzero i
  rw [CharP.intCast_eq_zero_iff (ZMod p) p (x i)] at hzi
  have hle_real : (p : ℝ) ≤ |(x i : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hi) (Int.natCast_dvd.mp hzi)
  have hle_R : |(x i : ℝ)| ≤ R :=
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg ((x j : ℝ))) (Finset.mem_univ i)).trans hxR
  linarith

private theorem card_filter_primeSubmodule_eq {n p : ℕ} [Fact p.Prime]
    {x : Fin n → ℤ} [DecidablePred (fun v : Fin n → ZMod p ↦ x ∈ primeSubmodule n p v)]
    (hx : modPrimeLin n p x ≠ 0) :
    ((Finset.univ.erase (0 : Fin n → ZMod p)).filter
      fun v ↦ x ∈ primeSubmodule n p v).card = p - 1 := by
  classical
  let V₀ : Finset (Fin n → ZMod p) := Finset.univ.erase 0
  let C₀ : Finset (ZMod p) := Finset.univ.erase 0
  let w := modPrimeLin n p x
  have hfilter : V₀.filter (fun v ↦ x ∈ primeSubmodule n p v) =
      C₀.image (fun c : ZMod p ↦ c • w) := by
    ext v
    rw [Finset.mem_filter, Finset.mem_image]
    simp only [V₀, Finset.mem_erase, Finset.mem_univ, and_true, primeSubmodule,
      Submodule.mem_comap, Submodule.restrictScalars_mem, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨_, a, ha_eq⟩
      have ha : a ≠ 0 := by rintro rfl; simp [ha_eq.symm] at hx
      refine ⟨a⁻¹, Finset.mem_erase.mpr ⟨inv_ne_zero ha, Finset.mem_univ _⟩, ?_⟩
      dsimp [w]
      rw [← ha_eq, smul_smul, inv_mul_cancel₀ ha, one_smul]
    · rintro ⟨c, hc, rfl⟩
      have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
      exact ⟨smul_ne_zero hc0 hx, c⁻¹, by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩
  rw [Finset.filter_congr_decidable, hfilter,
    Finset.card_image_of_injective C₀ (smul_left_injective (ZMod p) hx)]
  simp [C₀, ZMod.card]

private theorem exists_modPrime_disjoint_intBall {n p : ℕ} (hn : 2 ≤ n) [Fact p.Prime]
    {R : ℝ} [DecidablePred fun x : Fin n → ℤ ↦ x ≠ 0 ∧ l1Norm (fun i ↦ (x i : ℝ)) ≤ R]
    (hRp : R < p) (hcard : (intBall n R).card < p ^ (n - 1)) :
    ∃ v : Fin n → ZMod p, v ≠ 0 ∧ ∀ x ∈ intBall n R, x ∉ primeSubmodule n p v := by
  classical
  have hp_prime : p.Prime := Fact.out
  let V₀ : Finset (Fin n → ZMod p) := Finset.univ.erase 0
  have hsum : ∑ v ∈ V₀, ((intBall n R).filter fun x ↦ x ∈ primeSubmodule n p v).card =
      (intBall n R).card * (p - 1) := by
    calc
      ∑ v ∈ V₀, ((intBall n R).filter fun x ↦ x ∈ primeSubmodule n p v).card =
          ∑ v ∈ V₀, ∑ x ∈ intBall n R, if x ∈ primeSubmodule n p v then (1 : ℕ) else 0 :=
        Finset.sum_congr rfl fun v _ ↦ Finset.card_filter _ _
      _ = ∑ x ∈ intBall n R, ∑ v ∈ V₀, if x ∈ primeSubmodule n p v then (1 : ℕ) else 0 :=
        Finset.sum_comm
      _ = ∑ x ∈ intBall n R, (V₀.filter fun v ↦ x ∈ primeSubmodule n p v).card :=
        Finset.sum_congr rfl fun x _ ↦ (Finset.card_filter _ _).symm
      _ = ∑ _ ∈ intBall n R, (p - 1) :=
        Finset.sum_congr rfl fun x hx ↦
          card_filter_primeSubmodule_eq (modPrimeLin_ne_zero_of_mem_intBall hRp hx)
      _ = (intBall n R).card * (p - 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hlt_V₀ : ∑ v ∈ V₀, ((intBall n R).filter fun x ↦ x ∈ primeSubmodule n p v).card <
      ∑ _ ∈ V₀, 1 := by
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_one,
      show V₀.card = p ^ n - 1 by simp [V₀, ZMod.card]]
    calc
      (intBall n R).card * (p - 1) < p ^ (n - 1) * (p - 1) :=
        Nat.mul_lt_mul_of_pos_right hcard (Nat.sub_pos_of_lt hp_prime.two_le)
      _ = p ^ n - p ^ (n - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one]
        congr 1
        conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ]
      _ ≤ p ^ n - 1 := Nat.sub_le_sub_left (Nat.one_le_pow _ _ hp_prime.pos) (p ^ n)
  obtain ⟨v, hvV₀, hv_lt⟩ := Finset.exists_lt_of_sum_lt hlt_V₀
  refine ⟨v, (Finset.mem_erase.mp hvV₀).1, fun x hxB hxM ↦ ?_⟩
  have hpos : 0 < ((intBall n R).filter fun y ↦ y ∈ primeSubmodule n p v).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxB, hxM⟩⟩
  omega

/-! ### 3. Minkowski--Hlawka Lower Bound and Asymptotic Corollary -/

/-- **$\ell_1$ Minkowski--Hlawka lower bound**: for every dimension `n ≥ 2`,
`(n!) ^ (1 / n) / 2 ≤ ZLattice.l1HermiteConst n`. -/
theorem factorial_rpow_div_two_le_l1HermiteConst {n : ℕ} (hn : 2 ≤ n) :
    (n.factorial : ℝ) ^ (1 / (n : ℝ)) / 2 ≤ ZLattice.l1HermiteConst n := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine le_of_forall_lt fun M₀ hM₀ ↦ ?_
  set L_bound : ℝ := (n.factorial : ℝ) ^ (1 / (n : ℝ)) / 2
  set M : ℝ := (M₀ + L_bound) / 2
  have hM₀M : M₀ < M := by dsimp [M]; linarith
  have hM : M < L_bound := by dsimp [M]; linarith
  suffices hle : M ≤ ZLattice.l1HermiteConst n from hM₀M.trans_le hle
  by_cases hM0 : M ≤ 0
  · linarith [one_le_l1HermiteConst hn1]
  push Not at hM0
  set M₁ : ℝ := (M + L_bound) / 2
  set ε : ℝ := M₁ - M
  have hε_pos : 0 < ε := by dsimp [ε, M₁]; linarith
  have hMeps_pow : (2 * (M + ε)) ^ n < (n.factorial : ℝ) := by
    have h2M₁ : 2 * (M + ε) < (n.factorial : ℝ) ^ (1 / (n : ℝ)) := by
      dsimp [ε, M₁, L_bound] at *; linarith
    have hpow := pow_lt_pow_left₀ h2M₁ (by positivity) (by omega : n ≠ 0)
    rwa [← Real.rpow_natCast ((n.factorial : ℝ) ^ (1 / (n : ℝ))) n,
      ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hn0.ne', Real.rpow_one] at hpow
  obtain ⟨p, hpN, hp_prime⟩ :=
    Nat.exists_infinite_primes (max (⌈M ^ n⌉₊ + 1) (⌈((n : ℝ) / (2 * ε)) ^ 2⌉₊ + 1))
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
  have hp_ge_one : (1 : ℝ) ≤ p := by exact_mod_cast hp_prime.one_lt.le
  have hMp : M ^ n < (p : ℝ) := by
    have h1 : (⌈M ^ n⌉₊ : ℝ) + 1 ≤ p := by exact_mod_cast (le_max_left _ _).trans hpN
    linarith [Nat.le_ceil (M ^ n)]
  set q : ℝ := (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos hp_pos _
  have hsqrt_le : (n : ℝ) / (2 * ε) ≤ q := by
    have h1 : (⌈((n : ℝ) / (2 * ε)) ^ 2⌉₊ : ℝ) ≤ p := by
      exact_mod_cast (Nat.le_succ _).trans ((le_max_right _ _).trans hpN)
    have hsqrt : (n : ℝ) / (2 * ε) ≤ Real.sqrt p :=
      Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans h1)
    have hexp : (1 / 2 : ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ) := by
      rw [div_le_div_iff₀ zero_lt_two hn0]
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [Real.sqrt_eq_rpow] at hsqrt
    exact hsqrt.trans (Real.rpow_le_rpow_of_exponent_le hp_ge_one hexp)
  set R : ℝ := M * q
  have hR_pos : 0 < R := mul_pos hM0 hq_pos
  have hR_bound : R + (n : ℝ) / 2 ≤ (M + ε) * q := by
    have hdiv_eps : (n : ℝ) / (2 * q) ≤ ε := by
      rw [div_le_iff₀ (by positivity)] at hsqrt_le ⊢; linarith
    have h1 : (n : ℝ) / 2 ≤ ε * q := by
      have h2 := mul_le_mul_of_nonneg_right hdiv_eps hq_pos.le
      rwa [show (n : ℝ) / (2 * q) * q = (n : ℝ) / 2 by field_simp [hq_pos.ne']] at h2
    dsimp [R]; linarith
  have hRp : R < (p : ℝ) := by
    have hqn : q ^ n = (p : ℝ) ^ ((n : ℝ) - 1) := by
      dsimp [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, div_mul_cancel₀ _ hn0.ne']
    have hRn : R ^ n < (p : ℝ) ^ n := by
      calc R ^ n = M ^ n * (p : ℝ) ^ ((n : ℝ) - 1) := by rw [mul_pow, hqn]
        _ < (p : ℝ) * (p : ℝ) ^ ((n : ℝ) - 1) :=
          mul_lt_mul_of_pos_right hMp (Real.rpow_pos_of_pos hp_pos _)
        _ = (p : ℝ) ^ (1 + ((n : ℝ) - 1)) := by rw [Real.rpow_add hp_pos, Real.rpow_one]
        _ = (p : ℝ) ^ n := by rw [show (1 : ℝ) + ((n : ℝ) - 1) = n by ring, Real.rpow_natCast]
    exact lt_of_pow_lt_pow_left₀ n hp_pos.le hRn
  obtain ⟨v, hv0, hv_disj⟩ := exists_modPrime_disjoint_intBall hn hRp
    (card_intBall_lt_prime_pow hn1 hp_prime.pos hR_pos.le hR_bound hMeps_pow)
  let L := primeLattice n p v
  have : DiscreteTopology L := discreteTopology_primeLattice n p v
  have : IsZLattice ℝ L := isZLattice_primeLattice n p hp_prime.pos v
  have hcov_rpow : (covolume L volume) ^ (1 / (n : ℝ)) = q := by
    rw [covolume_primeLattice hn1 hv0]
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, Nat.cast_sub hn1, mul_one_div]
    norm_num
  have hmin : R ≤ l1MinNorm L := by
    obtain ⟨y₀, hy₀L, hy₀0⟩ := exists_ne_zero_mem_lattice_of_pos hn1 L
    refine le_csInf ⟨l1Norm y₀, y₀, hy₀L, hy₀0, rfl⟩ ?_
    rintro _ ⟨y, hyL, hy0, rfl⟩
    by_contra! hlt
    obtain ⟨x, hxM, rfl⟩ := hyL
    exact hv_disj x (mem_intBall_of_l1Norm_le hR_pos.le (fun h0 ↦ hy0 (h0 ▸ map_zero _))
      (by simpa [intCastLin] using hlt.le)) hxM
  have hM_le : M ≤ l1MinNorm L / (covolume L volume) ^ (1 / (n : ℝ)) := by
    rw [hcov_rpow, le_div_iff₀ hq_pos]; simpa [R] using hmin
  exact hM_le.trans (le_csSup (bddAbove_l1HermiteSet hn1) ⟨L, ‹_›, ‹_›, rfl⟩)

/-- **Linear lower bound on the $\ell_1$ Hermite constant**: for every dimension `n ≥ 2`,
`n / (2 * Real.exp 1) ≤ ZLattice.l1HermiteConst n`. -/
theorem div_two_exp_one_le_l1HermiteConst {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) / (2 * Real.exp 1) ≤ ZLattice.l1HermiteConst n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsum : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp n :=
    (Finset.single_le_sum (fun i _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans
      (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) (n + 1))
  have hpow_le : ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
    rw [show Real.exp (n : ℝ) =
      (Real.exp 1) ^ n by rw [← mul_one (n : ℝ), Real.exp_natCast_mul]] at hsum
    have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) n)]
    rw [div_le_iff₀ hfac_pos] at hsum
    linarith
  have hrpow_le : (n : ℝ) / Real.exp 1 ≤ (n.factorial : ℝ) ^ (1 / (n : ℝ)) := by
    have h1 := Real.rpow_le_rpow (by positivity) hpow_le (by positivity : 0 ≤ 1 / (n : ℝ))
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hn0.ne', Real.rpow_one] at h1
  calc
    (n : ℝ) / (2 * Real.exp 1) = ((n : ℝ) / Real.exp 1) / 2 := by ring
    _ ≤ (n.factorial : ℝ) ^ (1 / (n : ℝ)) / 2 := div_le_div_of_nonneg_right hrpow_le zero_le_two
    _ ≤ ZLattice.l1HermiteConst n := factorial_rpow_div_two_le_l1HermiteConst hn

/-- **Asymptotic optimality of the $\ell_1$ Minkowski--Hlawka slope**: if
`ZLattice.l1HermiteConst n ≤ n / δ + C * Real.log n` eventually as `n → ∞` for some `δ > 0`
and `C : ℝ`, then `δ ≤ 2 * Real.exp 1`. -/
theorem le_two_mul_exp_one_of_l1HermiteConst_le {δ : ℝ} (hδ : 0 < δ)
    (hbound : ∃ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      ZLattice.l1HermiteConst n ≤ (n : ℝ) / δ + C * Real.log n) :
    δ ≤ 2 * Real.exp 1 := by
  obtain ⟨C, hC⟩ := hbound
  have h_ev : ∀ᶠ n : ℕ in Filter.atTop,
      1 / (2 * Real.exp 1) ≤ 1 / δ + C * (Real.log (n : ℝ) / (n : ℝ)) := by
    filter_upwards [hC, eventually_ge_atTop 2] with n hn_le hn2
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hdiv := div_le_div_of_nonneg_right
      ((div_two_exp_one_le_l1HermiteConst hn2).trans hn_le) hn_pos.le
    rwa [show ((n : ℝ) / (2 * Real.exp 1)) / (n : ℝ) = 1 / (2 * Real.exp 1) by field_simp,
      show ((n : ℝ) / δ + C * Real.log (n : ℝ)) / (n : ℝ) =
        1 / δ + C * (Real.log (n : ℝ) / (n : ℝ)) by field_simp] at hdiv
  have htend : Tendsto (fun n : ℕ ↦ 1 / δ + C * (Real.log (n : ℝ) / (n : ℝ)))
      Filter.atTop (𝓝 (1 / δ)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop))
  exact (one_div_le_one_div (by positivity) hδ).mp (ge_of_tendsto htend h_ev)

end ZLattice
