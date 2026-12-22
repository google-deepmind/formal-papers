module

public import PaperLib.Algebra.Order.ArchimedeanLatticeGroup
public import PaperLib.Algebra.VectorLattice.OrderBounded
public import PaperLib.Analysis.Normed.BanachLattice.OrderContinuity
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Coordinatewise Banach-Lattice Structure on `ℓᵖ` and Krengel's Compact Operator

This module equips Mathlib's real sequence spaces `lp (fun _ : ι ↦ ℝ) p` with their canonical
coordinatewise Dedekind-complete Riesz-space and Banach-lattice structures, proves order
continuity of the `ℓᵖ` norm for finite exponents `1 ≤ p < ∞`, and constructs U. Krengel's
classical example of a norm-compact continuous linear endomorphism on the separable
Dedekind-complete order-continuous Banach lattice
`PaperLib.KrengelSpace = ℓ²(Σ n : ℕ, (Fin (2 * n) → Bool), ℝ)` that is not order-bounded and
admits no modulus operator.

## Main definitions

- `PaperLib.lp.instRealPartialOrder`, `PaperLib.lp.instRealLattice`,
  `PaperLib.lp.instRealIsOrderedAddMonoid`, `PaperLib.lp.instRealPosSMulMono`,
  `PaperLib.lp.instRealIsArchimedeanLatticeGroup`, `PaperLib.lp.instRealHasSolidNorm`:
  coordinatewise Riesz-space and Banach-lattice instances on `lp (fun _ : ι ↦ ℝ) p`.
- `PaperLib.KrengelIndex`, `PaperLib.KrengelSpace`: dyadic block index type and `ℓ²` Banach lattice
  for Krengel's construction.
- `PaperLib.walshSign`: the Walsh–Hadamard sign kernel `(-1)^{⟨u, v⟩}` on `Fin m → Bool`.
- `PaperLib.krengelOperator`, `PaperLib.krengelTrunc`: Krengel's block-Hadamard operator on
  `PaperLib.KrengelSpace` and its finite-block truncations.

## Main results

- `PaperLib.Memℓp.abs`, `PaperLib.Memℓp.sup`, `PaperLib.Memℓp.inf`: closure of `Memℓp · p` under
  coordinatewise absolute values, joins, and meets for all `p : ℝ≥0∞`.
- `PaperLib.lp.exists_isLUB_of_nonempty_bddAbove`,
  `PaperLib.lp.exists_isGLB_of_nonempty_bddBelow`: Dedekind completeness of `lp (fun _ : ι ↦ ℝ) p`
  for all `p : ℝ≥0∞`.
- `PaperLib.lp.hasOrderContinuousNorm`, `PaperLib.lp.isKBSpace`,
  `PaperLib.lp.isMonotonicallyComplete`: order-continuous norm, KB-space, and monotone completeness
  on `lp (fun _ : ι ↦ ℝ) p` for `1 ≤ p < ∞`.
- `PaperLib.sum_walshSign_mul_walshSign`, `PaperLib.sum_sq_sum_walshSign_mul`,
  `PaperLib.sum_sq_sum_walshSign_mul_two_mul`: Walsh–Hadamard orthogonality and Parseval identity.
- `PaperLib.norm_krengelOperator`, `PaperLib.isCompactOperator_krengelOperator`,
  `PaperLib.not_isOrderBounded_krengelOperator`, `PaperLib.not_isRegular_krengelOperator`,
  `PaperLib.not_exists_modulus_krengelOperator`: Krengel's operator has operator norm `1`, is
  norm-compact, yet is neither order-bounded nor regular and admits no modulus.

## References

- C. D. Aliprantis and O. Burkinshaw, *Positive Operators*, Springer, 2006, Example 5.6, p. 277.
- U. Krengel, *Remark on the modulus of compact operators*, Bull. Amer. Math. Soc. 72 (1966),
  132–133, DOI `10.1090/S0002-9904-1966-11452-0`.
- H. H. Schaefer, *Banach Lattices and Positive Operators*, Springer, 1974.
* Youssef Azouzi, Mohamed Amine Ben Amor, *On compact operators between lattice normed spaces*,
  arXiv:1903.00370 (2019) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Metric Set Topology
open scoped ENNReal NNReal

namespace PaperLib

/-! ### 1. Coordinatewise Riesz-Space and Banach-Lattice Structure on `lp (fun _ : ι ↦ ℝ) p` -/

namespace Memℓp

/-- Coordinatewise absolute value preserves `Memℓp · p` for all `p : ℝ≥0∞`. -/
theorem abs {ι : Type*} {p : ℝ≥0∞} {f : ι → ℝ} (hf : Memℓp f p) :
    Memℓp (fun i ↦ |f i|) p :=
  hf.mono' fun i ↦ by simp

/-- Coordinatewise binary supremum preserves `Memℓp · p` for all `p : ℝ≥0∞`. -/
theorem sup {ι : Type*} {p : ℝ≥0∞} {f g : ι → ℝ} (hf : Memℓp f p) (hg : Memℓp g p) :
    Memℓp (fun i ↦ f i ⊔ g i) p :=
  (hf.norm.add hg.norm).mono fun i ↦ by
    simp only [Real.norm_eq_abs, Pi.add_apply]
    rw [abs_le]
    refine ⟨?_, sup_le ?_ ?_⟩
    · exact (by linarith [neg_abs_le (f i), abs_nonneg (g i)] : -(|f i| + |g i|) ≤ f i).trans
        le_sup_left
    · linarith [le_abs_self (f i), abs_nonneg (g i)]
    · linarith [le_abs_self (g i), abs_nonneg (f i)]

/-- Coordinatewise binary infimum preserves `Memℓp · p` for all `p : ℝ≥0∞`. -/
theorem inf {ι : Type*} {p : ℝ≥0∞} {f g : ι → ℝ} (hf : Memℓp f p) (hg : Memℓp g p) :
    Memℓp (fun i ↦ f i ⊓ g i) p :=
  (hf.norm.add hg.norm).mono fun i ↦ by
    simp only [Real.norm_eq_abs, Pi.add_apply]
    rw [abs_le]
    refine ⟨le_inf ?_ ?_, inf_le_left.trans ?_⟩
    · linarith [neg_abs_le (f i), abs_nonneg (g i)]
    · linarith [neg_abs_le (g i), abs_nonneg (f i)]
    · linarith [le_abs_self (f i), abs_nonneg (g i)]

end Memℓp

namespace lp

section CoordinatewiseOrder

variable {ι : Type*} {p : ℝ≥0∞}

/-- Coordinatewise partial order on `lp (fun _ : ι ↦ ℝ) p`. -/
scoped instance instRealPartialOrder : PartialOrder (lp (fun _ : ι ↦ ℝ) p) :=
  PartialOrder.lift (⇑) DFunLike.coe_injective

/-- Coordinatewise characterization of `≤` on `lp (fun _ : ι ↦ ℝ) p`. -/
theorem le_def {f g : lp (fun _ : ι ↦ ℝ) p} : f ≤ g ↔ ∀ i, f i ≤ g i :=
  Iff.rfl

/-- Coordinatewise characterization of `0 ≤ f` on `lp (fun _ : ι ↦ ℝ) p`. -/
theorem nonneg_def {f : lp (fun _ : ι ↦ ℝ) p} : 0 ≤ f ↔ ∀ i, 0 ≤ f i :=
  Iff.rfl

/-- Coordinatewise binary join on `lp (fun _ : ι ↦ ℝ) p`. -/
scoped instance instRealSup : Max (lp (fun _ : ι ↦ ℝ) p) where
  max f g := ⟨fun i ↦ f i ⊔ g i, Memℓp.sup (lp.memℓp f) (lp.memℓp g)⟩

/-- Coordinatewise binary meet on `lp (fun _ : ι ↦ ℝ) p`. -/
scoped instance instRealInf : Min (lp (fun _ : ι ↦ ℝ) p) where
  min f g := ⟨fun i ↦ f i ⊓ g i, Memℓp.inf (lp.memℓp f) (lp.memℓp g)⟩

/-- Coordinatewise lattice structure on `lp (fun _ : ι ↦ ℝ) p`. -/
scoped instance instRealLattice : Lattice (lp (fun _ : ι ↦ ℝ) p) :=
  DFunLike.coe_injective.lattice (⇑) .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp, grind =]
theorem sup_apply (f g : lp (fun _ : ι ↦ ℝ) p) (i : ι) : (f ⊔ g) i = f i ⊔ g i := by
  rfl

@[simp, grind =]
theorem inf_apply (f g : lp (fun _ : ι ↦ ℝ) p) (i : ι) : (f ⊓ g) i = f i ⊓ g i := by
  rfl

/-- Translation-invariant ordered additive monoid structure on `lp (fun _ : ι ↦ ℝ) p`. -/
scoped instance instRealIsOrderedAddMonoid : IsOrderedAddMonoid (lp (fun _ : ι ↦ ℝ) p) where
  add_le_add_left _ _ hfg c i := add_le_add_left (hfg i) (c i)

/-- Nonnegative real scalar monotonicity on `lp (fun _ : ι ↦ ℝ) p`. -/
scoped instance instRealPosSMulMono : PosSMulMono ℝ (lp (fun _ : ι ↦ ℝ) p) where
  smul_le_smul_of_nonneg_left _ hc _ _ hfg i := mul_le_mul_of_nonneg_left (hfg i) hc

/-- Archimedean lattice-ordered group structure on `lp (fun _ : ι ↦ ℝ) p`. -/
scoped instance instRealIsArchimedeanLatticeGroup :
    IsArchimedeanLatticeGroup (lp (fun _ : ι ↦ ℝ) p) where
  eq_zero_of_forall_nsmul_le _ _ hf hg hbound :=
    lp.ext <| funext fun i ↦
      IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le (hf i) (hg i) fun n ↦ hbound n i

@[simp, grind =]
theorem abs_apply (f : lp (fun _ : ι ↦ ℝ) p) (i : ι) : |f| i = |f i| := by
  change (f ⊔ -f) i = |f i|
  rw [sup_apply, FunLike.coe_neg, Pi.neg_apply, abs_eq_max_neg]

@[simp, grind =]
theorem posPart_apply (f : lp (fun _ : ι ↦ ℝ) p) (i : ι) : f⁺ i = (f i)⁺ := by
  simp [posPart_def]

@[simp, grind =]
theorem negPart_apply (f : lp (fun _ : ι ↦ ℝ) p) (i : ι) : f⁻ i = (f i)⁻ := by
  simp [negPart_def]

/-- Solid norm structure on `lp (fun _ : ι ↦ ℝ) p` for `1 ≤ p`. -/
scoped instance instRealHasSolidNorm [Fact (1 ≤ p)] : HasSolidNorm (lp (fun _ : ι ↦ ℝ) p) where
  solid x y hxy :=
    lp.norm_mono (zero_lt_one.trans_le Fact.out).ne' fun i ↦ by
      simpa only [Real.norm_eq_abs, ← abs_apply] using le_def.mp hxy i

end CoordinatewiseOrder

/-! ### 2. Dedekind Completeness and Order-Continuous Norm on `lp (fun _ : ι ↦ ℝ) p` -/

section DedekindAndOrderContinuity

variable {ι : Type*}

/-- **Dedekind completeness of `ℓᵖ(ι, ℝ)`**: every nonempty bounded-above subset of
`lp (fun _ : ι ↦ ℝ) p` admits a least upper bound in `lp (fun _ : ι ↦ ℝ) p` (realized by
coordinatewise suprema). -/
theorem exists_isLUB_of_nonempty_bddAbove {p : ℝ≥0∞} ⦃S : Set (lp (fun _ : ι ↦ ℝ) p)⦄
    (hne : S.Nonempty) (hbdd : BddAbove S) :
    ∃ u : lp (fun _ : ι ↦ ℝ) p, IsLUB S u := by
  obtain ⟨f₀, hf₀S⟩ := hne
  obtain ⟨b, hb⟩ := hbdd
  have hbdd_i : ∀ i : ι, BddAbove ((fun f : lp (fun _ : ι ↦ ℝ) p ↦ f i) '' S) := fun i ↦
    ⟨b i, by rintro _ ⟨f, hfS, rfl⟩; exact le_def.mp (hb hfS) i⟩
  have hne_i : ∀ i : ι, ((fun f : lp (fun _ : ι ↦ ℝ) p ↦ f i) '' S).Nonempty := fun i ↦
    ⟨f₀ i, f₀, hf₀S, rfl⟩
  let u_fun : ι → ℝ := fun i ↦ sSup ((fun f : lp (fun _ : ι ↦ ℝ) p ↦ f i) '' S)
  have hu_lo : ∀ i : ι, f₀ i ≤ u_fun i := fun i ↦ le_csSup (hbdd_i i) ⟨f₀, hf₀S, rfl⟩
  have hu_hi : ∀ i : ι, u_fun i ≤ b i := fun i ↦
    csSup_le (hne_i i) (by rintro _ ⟨f, hfS, rfl⟩; exact le_def.mp (hb hfS) i)
  have hu_mem : Memℓp u_fun p :=
    ((lp.memℓp f₀).norm.add (lp.memℓp b).norm).mono fun i ↦ by
      simp only [Real.norm_eq_abs, Pi.add_apply]
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (f₀ i), abs_nonneg (b i), hu_lo i],
        by linarith [le_abs_self (b i), abs_nonneg (f₀ i), hu_hi i]⟩
  refine ⟨⟨u_fun, hu_mem⟩, fun f hfS i ↦ le_csSup (hbdd_i i) ⟨f, hfS, rfl⟩,
    fun w hw i ↦ csSup_le (hne_i i) ?_⟩
  rintro _ ⟨f, hfS, rfl⟩
  exact le_def.mp (hw hfS) i

/-- Dual Dedekind completeness of `ℓᵖ(ι, ℝ)`: every nonempty bounded-below subset of
`lp (fun _ : ι ↦ ℝ) p` admits a greatest lower bound in `lp (fun _ : ι ↦ ℝ) p`. -/
theorem exists_isGLB_of_nonempty_bddBelow {p : ℝ≥0∞} ⦃S : Set (lp (fun _ : ι ↦ ℝ) p)⦄
    (hne : S.Nonempty) (hbdd : BddBelow S) :
    ∃ l : lp (fun _ : ι ↦ ℝ) p, IsGLB S l := by
  have hneg_ne : ((fun x ↦ -x) '' S).Nonempty := hne.image _
  have hneg_bdd : BddAbove ((fun x ↦ -x) '' S) := by
    obtain ⟨b, hb⟩ := hbdd
    exact ⟨-b, by rintro _ ⟨x, hxS, rfl⟩; exact neg_le_neg (hb hxS)⟩
  obtain ⟨u, hu⟩ := exists_isLUB_of_nonempty_bddAbove hneg_ne hneg_bdd
  refine ⟨-u, fun x hxS ↦ neg_le.mp (hu.1 ⟨x, hxS, rfl⟩), fun w hw ↦ ?_⟩
  refine le_neg.mp (hu.2 ?_)
  rintro _ ⟨x, hxS, rfl⟩
  exact neg_le_neg (hw hxS)

/-- Finite sums of sequences tending to `0` in a topological additive commutative group tend to
`0`. -/
private lemma tendsto_finset_sum_zero {α G : Type*} [AddCommMonoid G] [TopologicalSpace G]
    [ContinuousAdd G] (s : Finset α) {f : α → ℕ → G}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s has ih =>
    have ha := hf a (Finset.mem_insert_self a s)
    have hs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert has, add_zero] using ha.add hs

/-- For every finite exponent `1 ≤ p < ∞`, `lp (fun _ : ι ↦ ℝ) p` has order-continuous norm. -/
theorem hasOrderContinuousNorm {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    HasOrderContinuousNorm (lp (fun _ : ι ↦ ℝ) p) := by
  classical
  refine hasOrderContinuousNorm_of_forall_monotone_bddAbove fun x hx_mono hx0 hbdd ↦ ?_
  obtain ⟨b, hb⟩ := hbdd
  have hbdd_i : ∀ i : ι, BddAbove (range fun n : ℕ ↦ x n i) := fun i ↦
    ⟨b i, by rintro _ ⟨n, rfl⟩; exact le_def.mp (hb ⟨n, rfl⟩) i⟩
  let u_fun : ι → ℝ := fun i ↦ ⨆ n : ℕ, x n i
  have hu_lo : ∀ i : ι, x 0 i ≤ u_fun i := fun i ↦ le_ciSup (hbdd_i i) 0
  have hu_hi : ∀ i : ι, u_fun i ≤ b i := fun i ↦ ciSup_le fun n ↦ le_def.mp (hb ⟨n, rfl⟩) i
  have hu_mem : Memℓp u_fun p :=
    ((lp.memℓp (x 0)).norm.add (lp.memℓp b).norm).mono fun i ↦ by
      simp only [Real.norm_eq_abs, Pi.add_apply]
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (x 0 i), abs_nonneg (b i), hu_lo i],
        by linarith [le_abs_self (b i), abs_nonneg (x 0 i), hu_hi i]⟩
  let u : lp (fun _ : ι ↦ ℝ) p := ⟨u_fun, hu_mem⟩
  have hx_le_u : ∀ n : ℕ, x n ≤ u := fun n i ↦ le_ciSup (hbdd_i i) n
  have hcoord : ∀ i : ι, Tendsto (fun n : ℕ ↦ x n i) atTop (𝓝 (u i)) := fun i ↦
    tendsto_atTop_ciSup (fun _ _ hmn ↦ le_def.mp (hx_mono hmn) i) (hbdd_i i)
  refine ⟨u, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have hex_s : ∃ s : Finset ι, ‖u - ∑ i ∈ s, lp.single p i (u i)‖ < ε / 2 := by
    have hsum := Metric.tendsto_nhds.mp (lp.hasSum_single hp u) (ε / 2) (half_pos hε)
    obtain ⟨s, hs⟩ := hsum.exists
    exact ⟨s, by rwa [dist_comm, dist_eq_norm] at hs⟩
  obtain ⟨s, hs⟩ := hex_s
  let head : ℕ → lp (fun _ : ι ↦ ℝ) p := fun n ↦
    ∑ i ∈ s, lp.singleContinuousLinearMap ℝ (fun _ : ι ↦ ℝ) p i (u i - x n i)
  have hhead_lim : Tendsto head atTop (𝓝 0) :=
    tendsto_finset_sum_zero s fun i _ ↦ by
      have hsub : Tendsto (fun n : ℕ ↦ u i - x n i) atTop (𝓝 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := u i)).sub (hcoord i)
      simpa only [map_zero, Function.comp_def] using
        ((lp.singleContinuousLinearMap ℝ (fun _ : ι ↦ ℝ) p i).continuous.tendsto 0).comp hsub
  have hhead_ev : ∀ᶠ n in atTop, ‖head n‖ < ε / 2 := by
    have h1 := Metric.tendsto_nhds.mp hhead_lim (ε / 2) (half_pos hε)
    exact h1.mono fun n hn ↦ by simpa only [dist_zero_right] using hn
  refine hhead_ev.mono fun n hn ↦ ?_
  rw [dist_comm, dist_eq_norm]
  let tail : lp (fun _ : ι ↦ ℝ) p := u - x n - head n
  have htail_nonneg : 0 ≤ tail := nonneg_def.mpr fun i ↦ by
    change 0 ≤ u i - x n i - (∑ j ∈ s, lp.single p j (u j - x n j)) i
    rw [FunLike.coe_sum, Finset.sum_apply]
    simp only [lp.single_apply, Finset.sum_pi_single]
    split_ifs
    · simp
    · simp only [sub_zero]
      exact sub_nonneg.mpr (le_def.mp (hx_le_u n) i)
  have htail_le : tail ≤ u - ∑ j ∈ s, lp.single p j (u j) := le_def.mpr fun i ↦ by
    change u i - x n i - (∑ j ∈ s, lp.single p j (u j - x n j)) i ≤
      u i - (∑ j ∈ s, lp.single p j (u j)) i
    rw [FunLike.coe_sum, FunLike.coe_sum, Finset.sum_apply, Finset.sum_apply]
    simp only [lp.single_apply, Finset.sum_pi_single]
    split_ifs
    · simp
    · simp only [sub_zero]
      exact sub_le_self (u i) (nonneg_def.mp (hx0 n) i)
  have htail_norm : ‖tail‖ ≤ ‖u - ∑ j ∈ s, lp.single p j (u j)‖ :=
    norm_le_norm_of_nonneg_of_le htail_nonneg htail_le
  have hdecomp : u - x n = head n + tail := by simp [tail]
  rw [hdecomp]
  exact (norm_add_le (head n) tail).trans_lt (by linarith)

/-- Order-continuous norm instance on `ℓ²(ι, ℝ)`. -/
scoped instance instTwoHasOrderContinuousNorm : HasOrderContinuousNorm (lp (fun _ : ι ↦ ℝ) 2) :=
  hasOrderContinuousNorm ENNReal.ofNat_ne_top

/-- Order-continuous norm instance on `ℓ¹(ι, ℝ)`. -/
scoped instance instOneHasOrderContinuousNorm : HasOrderContinuousNorm (lp (fun _ : ι ↦ ℝ) 1) :=
  hasOrderContinuousNorm ENNReal.one_ne_top

/-- For every finite exponent `1 ≤ p < ∞`, `lp (fun _ : ι ↦ ℝ) p` is a Kantorovich–Banach
(`KB`-) space. -/
theorem isKBSpace {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    IsKBSpace (lp (fun _ : ι ↦ ℝ) p) := by
  have : HasOrderContinuousNorm (lp (fun _ : ι ↦ ℝ) p) := hasOrderContinuousNorm hp
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  refine isKBSpace_of_forall_monotone_norm_bdd fun x hx_mono _ hbdd ↦ ?_
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hbdd_i : ∀ i : ι, BddAbove (range fun n : ℕ ↦ x n i) := fun i ↦
    ⟨C, by
      rintro _ ⟨n, rfl⟩
      exact (le_abs_self _).trans
        ((Real.norm_eq_abs _).symm.trans_le
          ((lp.norm_apply_le_norm hp0 (x n) i).trans (hC (x n) ⟨n, rfl⟩)))⟩
  let u_fun : ι → ℝ := fun i ↦ ⨆ n : ℕ, x n i
  have hpi : Tendsto (fun n : ℕ ↦ (x n : ι → ℝ)) atTop (𝓝 u_fun) :=
    tendsto_pi_nhds.mpr fun i ↦
      tendsto_atTop_ciSup (fun _ _ hmn ↦ le_def.mp (hx_mono hmn) i) (hbdd_i i)
  have hu_mem : Memℓp u_fun p := lp.memℓp_of_tendsto hbdd hpi
  have hbdd_lp : BddAbove (range x) :=
    ⟨⟨u_fun, hu_mem⟩, by rintro _ ⟨n, rfl⟩; exact le_def.mpr fun i ↦ le_ciSup (hbdd_i i) n⟩
  exact tendsto_of_monotone_bddAbove_of_hasOrderContinuousNorm hx_mono hbdd_lp

/-- Kantorovich–Banach (`KB`-) space instance on `ℓ²(ι, ℝ)`. -/
scoped instance instTwoIsKBSpace : IsKBSpace (lp (fun _ : ι ↦ ℝ) 2) :=
  isKBSpace ENNReal.ofNat_ne_top

/-- For every finite exponent `1 ≤ p < ∞`, `lp (fun _ : ι ↦ ℝ) p` is monotonically complete. -/
theorem isMonotonicallyComplete {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    IsMonotonicallyComplete (lp (fun _ : ι ↦ ℝ) p) :=
  have : IsKBSpace (lp (fun _ : ι ↦ ℝ) p) := isKBSpace hp
  IsKBSpace.isMonotonicallyComplete

end DedekindAndOrderContinuity

end lp

open scoped PaperLib.lp

/-! ### 3. Walsh–Hadamard Sign Kernel and Block Parseval Identity -/

/-- Index type `Σ n : ℕ, (Fin (2 * n) → Bool)` for Krengel's block-Hadamard space, decomposing
coordinates into dyadic blocks of size `2 ^ (2 * n) = 4 ^ n`. -/
abbrev KrengelIndex : Type := Σ n : ℕ, (Fin (2 * n) → Bool)

/-- Krengel's separable Dedekind-complete order-continuous Banach lattice `ℓ²(KrengelIndex, ℝ)`. -/
abbrev KrengelSpace : Type := lp (fun _ : KrengelIndex ↦ ℝ) 2

/-- The Walsh–Hadamard sign kernel `(-1)^{⟨u, v⟩}` on boolean hypercubes `Fin m → Bool`. -/
def walshSign {m : ℕ} (u v : Fin m → Bool) : ℝ :=
  ∏ r : Fin m, if u r && v r then -1 else 1

/-- Definitional unfolding of `walshSign`. -/
theorem walshSign_def {m : ℕ} (u v : Fin m → Bool) :
    walshSign u v = ∏ r : Fin m, if u r && v r then -1 else 1 := by
  rfl

/-- Every entry of the Walsh–Hadamard sign kernel has absolute value `1`. -/
@[simp, grind =]
theorem abs_walshSign {m : ℕ} (u v : Fin m → Bool) : |walshSign u v| = 1 := by
  rw [walshSign_def, Finset.abs_prod]
  refine Finset.prod_eq_one fun r _ ↦ ?_
  split_ifs <;> norm_num

/-- Every entry of the Walsh–Hadamard sign kernel squares to `1`. -/
@[simp, grind =]
theorem walshSign_mul_self {m : ℕ} (u v : Fin m → Bool) : walshSign u v * walshSign u v = 1 := by
  rw [walshSign_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun r _ ↦ ?_
  split_ifs <;> norm_num

/-- Symmetry of the Walsh–Hadamard sign kernel: `walshSign u v = walshSign v u`. -/
theorem walshSign_symm {m : ℕ} (u v : Fin m → Bool) : walshSign u v = walshSign v u := by
  simp only [walshSign_def, Bool.and_comm]

/-- **Orthogonality of Walsh–Hadamard rows**: on `Fin m → Bool`, distinct Walsh characters are
orthogonal and identical characters sum to `2 ^ m`. -/
theorem sum_walshSign_mul_walshSign {m : ℕ} (u₁ u₂ : Fin m → Bool) :
    (∑ v : Fin m → Bool, walshSign u₁ v * walshSign u₂ v) =
      if u₁ = u₂ then (2 : ℝ) ^ m else 0 := by
  have hprod : ∀ v : Fin m → Bool,
      walshSign u₁ v * walshSign u₂ v =
        ∏ r : Fin m, ((if u₁ r && v r then (-1 : ℝ) else 1) *
          (if u₂ r && v r then (-1 : ℝ) else 1)) := fun v ↦ by
    rw [walshSign_def, walshSign_def, Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (r : Fin m) (b : Bool) ↦
    (if u₁ r && b then (-1 : ℝ) else 1) * (if u₂ r && b then (-1 : ℝ) else 1))]
  have hcoord : ∀ r : Fin m,
      (∑ b : Bool, (if u₁ r && b then (-1 : ℝ) else 1) *
        (if u₂ r && b then (-1 : ℝ) else 1)) = if u₁ r = u₂ r then (2 : ℝ) else 0 := fun r ↦ by
    rw [Fintype.sum_bool]
    cases u₁ r <;> cases u₂ r <;> norm_num
  simp_rw [hcoord]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨r, hr⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

/-- **Parseval identity for the Walsh–Hadamard transform** on `Fin m → Bool`. -/
theorem sum_sq_sum_walshSign_mul {m : ℕ} (x : (Fin m → Bool) → ℝ) :
    (∑ u : Fin m → Bool, (∑ v : Fin m → Bool, walshSign u v * x v) ^ 2) =
      (2 : ℝ) ^ m * ∑ v : Fin m → Bool, (x v) ^ 2 := by
  have hexpand : ∀ u : Fin m → Bool,
      (∑ v : Fin m → Bool, walshSign u v * x v) ^ 2 =
        ∑ v₁ : Fin m → Bool, ∑ v₂ : Fin m → Bool,
          (walshSign v₁ u * walshSign v₂ u) * (x v₁ * x v₂) := fun u ↦ by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
    rw [walshSign_symm u v₁, walshSign_symm u v₂]
    ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext v₁
    rw [Finset.sum_comm]
  have hinner : ∀ v₁ v₂ : Fin m → Bool,
      (∑ u : Fin m → Bool, (walshSign v₁ u * walshSign v₂ u) * (x v₁ * x v₂)) =
        (if v₁ = v₂ then (2 : ℝ) ^ m else 0) * (x v₁ * x v₂) := fun v₁ v₂ ↦ by
    rw [← Finset.sum_mul, sum_walshSign_mul_walshSign]
  simp_rw [hinner, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← sq,
    ← Finset.mul_sum]

/-- **Block Parseval identity on block `n`**: on `Fin (2 * n) → Bool`, the Walsh–Hadamard transform
scales squared `ℓ²` norms by `4 ^ n`. -/
theorem sum_sq_sum_walshSign_mul_two_mul {n : ℕ} (x : (Fin (2 * n) → Bool) → ℝ) :
    (∑ u : Fin (2 * n) → Bool, (∑ v : Fin (2 * n) → Bool, walshSign u v * x v) ^ 2) =
      (4 : ℝ) ^ n * ∑ v : Fin (2 * n) → Bool, (x v) ^ 2 := by
  rw [sum_sq_sum_walshSign_mul, pow_mul]
  norm_num

/-! ### 4. Krengel's Compact Non-Order-Bounded Operator -/

section KrengelOperator

/-- Underlying coordinate action of Krengel's block-Hadamard operator on `KrengelIndex → ℝ`. -/
private noncomputable def krengelFun (x : KrengelIndex → ℝ) : KrengelIndex → ℝ :=
  fun idx ↦ ((idx.1 + 1 : ℝ) * (2 : ℝ) ^ idx.1)⁻¹ *
    ∑ v : Fin (2 * idx.1) → Bool, walshSign idx.2 v * x ⟨idx.1, v⟩

/-- Exact squared `ℓ²` norm of `krengelFun x` on block `n`: scales by `(n + 1)⁻²`. -/
private lemma sum_sq_krengelFun_block (x : KrengelIndex → ℝ) (n : ℕ) :
    ∑ u : Fin (2 * n) → Bool, (krengelFun x ⟨n, u⟩) ^ 2 =
      ((n + 1 : ℝ)⁻¹) ^ 2 * ∑ v : Fin (2 * n) → Bool, (x ⟨n, v⟩) ^ 2 := by
  simp only [krengelFun, mul_pow, ← Finset.mul_sum]
  rw [sum_sq_sum_walshSign_mul_two_mul (fun v ↦ x ⟨n, v⟩)]
  have h4 : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h2ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  rw [mul_inv, mul_pow, h4]
  calc
    ((n + 1 : ℝ)⁻¹ ^ 2 * ((2 : ℝ) ^ n)⁻¹ ^ 2) * (((2 : ℝ) ^ n) ^ 2 *
        ∑ v : Fin (2 * n) → Bool, x ⟨n, v⟩ ^ 2) =
      ((n + 1 : ℝ)⁻¹) ^ 2 * ((((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ n) ^ 2 *
        ∑ v : Fin (2 * n) → Bool, x ⟨n, v⟩ ^ 2) := by ring
    _ = ((n + 1 : ℝ)⁻¹) ^ 2 * ∑ v : Fin (2 * n) → Bool, (x ⟨n, v⟩) ^ 2 := by
      rw [inv_mul_cancel₀ h2ne, one_pow, one_mul]

/-- Uniform finite-subset `ℓ²` bound from blockwise squared-norm domination against `x`. -/
private lemma sum_rpow_two_le_of_block_bound {f : KrengelIndex → ℝ} {x : KrengelSpace} {c : ℝ}
    (hblock : ∀ n : ℕ, ∑ u : Fin (2 * n) → Bool, (f ⟨n, u⟩) ^ 2 ≤
      c ^ 2 * ∑ v : Fin (2 * n) → Bool, (x ⟨n, v⟩) ^ 2)
    (s : Finset KrengelIndex) :
    ∑ idx ∈ s, ‖f idx‖ ^ (2 : ℝ≥0∞).toReal ≤ (c * ‖x‖) ^ (2 : ℝ≥0∞).toReal := by
  have hrpow_f : ∀ t : Finset KrengelIndex,
      ∑ idx ∈ t, ‖f idx‖ ^ (2 : ℝ≥0∞).toReal = ∑ idx ∈ t, (f idx) ^ 2 := fun t ↦
    Finset.sum_congr rfl fun idx _ ↦ by
      rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hrpow_x : ∀ t : Finset KrengelIndex,
      ∑ idx ∈ t, (x idx) ^ 2 = ∑ idx ∈ t, ‖x idx‖ ^ (2 : ℝ≥0∞).toReal := fun t ↦
    Finset.sum_congr rfl fun idx _ ↦ by
      rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  let B : Finset ℕ := s.image Sigma.fst
  let S_B : Finset KrengelIndex := B.sigma fun _ ↦ Finset.univ
  have hsub : s ⊆ S_B := fun idx hidx ↦
    Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem Sigma.fst hidx, Finset.mem_univ _⟩
  rw [hrpow_f s, ENNReal.toReal_ofNat, Real.rpow_two, mul_pow]
  calc
    ∑ idx ∈ s, (f idx) ^ 2 ≤ ∑ idx ∈ S_B, (f idx) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    _ = ∑ n ∈ B, ∑ u : Fin (2 * n) → Bool, (f ⟨n, u⟩) ^ 2 := Finset.sum_sigma _ _ _
    _ ≤ ∑ n ∈ B, c ^ 2 * ∑ v : Fin (2 * n) → Bool, (x ⟨n, v⟩) ^ 2 :=
      Finset.sum_le_sum fun n _ ↦ hblock n
    _ = c ^ 2 * ∑ idx ∈ S_B, (x idx) ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_sigma]
    _ = c ^ 2 * ∑ idx ∈ S_B, ‖x idx‖ ^ (2 : ℝ≥0∞).toReal := by rw [hrpow_x S_B]
    _ ≤ c ^ 2 * ‖x‖ ^ (2 : ℝ≥0∞).toReal := by
      have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      exact mul_le_mul_of_nonneg_left (lp.sum_rpow_le_norm_rpow hpos x S_B) (sq_nonneg c)
    _ = c ^ 2 * ‖x‖ ^ 2 := by rw [ENNReal.toReal_ofNat, Real.rpow_two]

private lemma inv_nat_add_one_sq_le_one (n : ℕ) : ((n + 1 : ℝ)⁻¹) ^ 2 ≤ 1 ^ 2 := by
  have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
  have hinv : (n + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  exact pow_le_pow_left₀ (by positivity) hinv 2

private lemma krengelFun_block_le_one (x : KrengelSpace) (n : ℕ) :
    ∑ u : Fin (2 * n) → Bool, (krengelFun x ⟨n, u⟩) ^ 2 ≤
      (1 : ℝ) ^ 2 * ∑ v : Fin (2 * n) → Bool, (x ⟨n, v⟩) ^ 2 := by
  rw [sum_sq_krengelFun_block]
  exact mul_le_mul_of_nonneg_right (inv_nat_add_one_sq_le_one n)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private noncomputable def krengelLinearMap : KrengelSpace →ₗ[ℝ] KrengelSpace where
  toFun x := ⟨krengelFun x, memℓp_gen' fun s ↦
    sum_rpow_two_le_of_block_bound (krengelFun_block_le_one x) s⟩
  map_add' x y := lp.ext <| funext fun idx ↦ by
    simp only [lp.coe_mk, krengelFun, FunLike.coe_add, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
  map_smul' r x := lp.ext <| funext fun idx ↦ by
    simp only [lp.coe_mk, krengelFun, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    have hsum : (∑ v : Fin (2 * idx.1) → Bool, walshSign idx.2 v * (r * x ⟨idx.1, v⟩)) =
        r * ∑ v : Fin (2 * idx.1) → Bool, walshSign idx.2 v * x ⟨idx.1, v⟩ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]
    ring

/-- **Krengel's block-Hadamard continuous linear operator** on `KrengelSpace`
(Aliprantis–Burkinshaw, *Positive Operators*, Example 5.6, p. 277), acting on block `n` by
`(n + 1)⁻¹ 2⁻ⁿ` times the `2n`-fold Walsh–Hadamard matrix. -/
noncomputable def krengelOperator : KrengelSpace →L[ℝ] KrengelSpace :=
  krengelLinearMap.mkContinuous 1 fun x ↦
    lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) fun s ↦
      sum_rpow_two_le_of_block_bound (krengelFun_block_le_one x) s

/-- Definitional coordinate characterization of `krengelOperator`. -/
theorem krengelOperator_def (x : KrengelSpace) (idx : KrengelIndex) :
    krengelOperator x idx =
      ((idx.1 + 1 : ℝ) * (2 : ℝ) ^ idx.1)⁻¹ *
        ∑ v : Fin (2 * idx.1) → Bool, walshSign idx.2 v * x ⟨idx.1, v⟩ := by
  rfl

/-- Coordinate evaluation of `krengelOperator` at `⟨n, u⟩`. -/
@[simp, grind =]
theorem krengelOperator_apply (x : KrengelSpace) (n : ℕ) (u : Fin (2 * n) → Bool) :
    krengelOperator x ⟨n, u⟩ =
      ((n + 1 : ℝ) * (2 : ℝ) ^ n)⁻¹ * ∑ v : Fin (2 * n) → Bool, walshSign u v * x ⟨n, v⟩ := by
  rfl

/-- `krengelOperator` is contractive (`‖krengelOperator‖ ≤ 1`). -/
theorem norm_krengelOperator_le : ‖krengelOperator‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private noncomputable def krengelTruncFun (N : ℕ) (x : KrengelSpace) : KrengelIndex → ℝ :=
  fun idx ↦ if idx.1 < N then krengelOperator x idx else 0

private lemma krengelTruncFun_block_le_one (N : ℕ) (x : KrengelSpace) (n : ℕ) :
    ∑ u : Fin (2 * n) → Bool, (krengelTruncFun N x ⟨n, u⟩) ^ 2 ≤
      (1 : ℝ) ^ 2 * ∑ v : Fin (2 * n) → Bool, (x ⟨n, v⟩) ^ 2 := by
  dsimp only [krengelTruncFun]
  by_cases hn : n < N
  · simp_rw [ite_eq_left hn]
    exact krengelFun_block_le_one x n
  · simp_rw [ite_eq_right hn, zero_pow two_ne_zero]
    rw [Finset.sum_const_zero]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private noncomputable def krengelTruncLinearMap (N : ℕ) : KrengelSpace →ₗ[ℝ] KrengelSpace where
  toFun x := ⟨krengelTruncFun N x, memℓp_gen' fun s ↦
    sum_rpow_two_le_of_block_bound (krengelTruncFun_block_le_one N x) s⟩
  map_add' x y := lp.ext <| funext fun idx ↦ by
    simp only [lp.coe_mk, krengelTruncFun, FunLike.coe_add, Pi.add_apply, map_add]
    split_ifs <;> simp
  map_smul' r x := lp.ext <| funext fun idx ↦ by
    simp only [lp.coe_mk, krengelTruncFun, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, map_smul,
      RingHom.id_apply]
    split_ifs <;> simp [mul_zero]

/-- Finite-block truncation `krengelTrunc N : KrengelSpace →L[ℝ] KrengelSpace` retaining only blocks
`n < N` of `krengelOperator`. -/
noncomputable def krengelTrunc (N : ℕ) : KrengelSpace →L[ℝ] KrengelSpace :=
  (krengelTruncLinearMap N).mkContinuous 1 fun x ↦
    lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) fun s ↦
      sum_rpow_two_le_of_block_bound (krengelTruncFun_block_le_one N x) s

/-- Definitional coordinate characterization of `krengelTrunc N`. -/
theorem krengelTrunc_def (N : ℕ) (x : KrengelSpace) (idx : KrengelIndex) :
    krengelTrunc N x idx = if idx.1 < N then krengelOperator x idx else 0 := by
  rfl

/-- Coordinate evaluation of `krengelTrunc N` at `⟨n, u⟩`. -/
@[simp, grind =]
theorem krengelTrunc_apply (N : ℕ) (x : KrengelSpace) (n : ℕ) (u : Fin (2 * n) → Bool) :
    krengelTrunc N x ⟨n, u⟩ = if n < N then krengelOperator x ⟨n, u⟩ else 0 := by
  rfl

/-- Each finite-block truncation `krengelTrunc N` has finite rank (supported on the finite index
type `Σ n : Fin N, (Fin (2 * n.val) → Bool)`) and is therefore a compact operator. -/
theorem isCompactOperator_krengelTrunc (N : ℕ) : IsCompactOperator (krengelTrunc N) := by
  classical
  let TruncIdx := Σ n : Fin N, (Fin (2 * n.val) → Bool)
  let F : TruncIdx → (KrengelSpace →L[ℝ] KrengelSpace) := fun j ↦
    (lp.singleContinuousLinearMap ℝ (fun _ : KrengelIndex ↦ ℝ) 2 ⟨j.1.val, j.2⟩).comp
      ((lp.evalCLM ℝ (fun _ : KrengelIndex ↦ ℝ) 2 ⟨j.1.val, j.2⟩).comp krengelOperator)
  have heq : krengelTrunc N = ∑ j : TruncIdx, F j := by
    ext x ⟨n, u⟩
    have hF : ∀ j : TruncIdx, (F j x) ⟨n, u⟩ =
        Pi.single (M := fun _ : KrengelIndex ↦ ℝ) (⟨j.1.val, j.2⟩ : KrengelIndex)
          (krengelOperator x ⟨j.1.val, j.2⟩) ⟨n, u⟩ := fun _ ↦ rfl
    rw [krengelTrunc_apply, sum_apply, FunLike.coe_sum, Finset.sum_apply]
    simp_rw [hF]
    by_cases hn : n < N
    · rw [ite_eq_left hn, Finset.sum_eq_single (⟨⟨n, hn⟩, u⟩ : TruncIdx)]
      · simp
      · intro j _ hj
        refine Pi.single_eq_of_ne' (fun h ↦ hj ?_) _
        cases j with
        | mk m w =>
          cases h
          rfl
      · intro habs
        exact absurd (Finset.mem_univ _) habs
    · rw [ite_eq_right hn]
      refine (Finset.sum_eq_zero fun j _ ↦ Pi.single_eq_of_ne' (fun h ↦ hn ?_) _).symm
      have h1 : j.1.val = n := congrArg Sigma.fst h
      exact h1 ▸ j.1.isLt
  rw [heq]
  change (∑ j : TruncIdx, F j) ∈ compactOperator (RingHom.id ℝ) KrengelSpace KrengelSpace
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  exact (isCompactOperator_of_locallyCompactSpace_dom
    ((lp.evalCLM ℝ (fun _ : KrengelIndex ↦ ℝ) 2 ⟨j.1.val, j.2⟩).comp krengelOperator)).clm_comp
      (lp.singleContinuousLinearMap ℝ (fun _ : KrengelIndex ↦ ℝ) 2 ⟨j.1.val, j.2⟩)

/-- Quantitative operator-norm rate of finite-block approximation:
`‖krengelOperator - krengelTrunc N‖ ≤ (N + 1)⁻¹`. -/
theorem norm_krengelOperator_sub_krengelTrunc_le (N : ℕ) :
    ‖krengelOperator - krengelTrunc N‖ ≤ (N + 1 : ℝ)⁻¹ := by
  have hpos : (0 : ℝ) ≤ (N + 1 : ℝ)⁻¹ := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hpos fun x ↦ ?_
  refine lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) fun s ↦ ?_
  refine sum_rpow_two_le_of_block_bound (fun n ↦ ?_) s
  have hcoord : ∀ u : Fin (2 * n) → Bool,
      ((krengelOperator - krengelTrunc N) x) ⟨n, u⟩ =
        if n < N then 0 else krengelFun x ⟨n, u⟩ := fun u ↦ by
    rw [sub_apply, FunLike.coe_sub, Pi.sub_apply, krengelTrunc_apply]
    by_cases hn : n < N
    · rw [ite_eq_left hn, ite_eq_left hn, sub_self]
    · rw [ite_eq_right hn, ite_eq_right hn, sub_zero]
      rfl
  simp_rw [hcoord]
  by_cases hn : n < N
  · simp_rw [ite_eq_left hn, zero_pow two_ne_zero]
    rw [Finset.sum_const_zero]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · simp_rw [ite_eq_right hn]
    rw [sum_sq_krengelFun_block]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hle : (N + 1 : ℝ) ≤ (n + 1 : ℝ) := by
      have : N ≤ n := Nat.not_lt.mp hn
      exact_mod_cast Nat.add_le_add_right this 1
    have hinv : (n + 1 : ℝ)⁻¹ ≤ (N + 1 : ℝ)⁻¹ := inv_anti₀ (by positivity) hle
    exact pow_le_pow_left₀ (by positivity) hinv 2

/-- The finite-rank truncations `krengelTrunc N` converge in operator norm to `krengelOperator`. -/
theorem tendsto_krengelTrunc : Tendsto krengelTrunc atTop (𝓝 krengelOperator) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun N : ℕ ↦ (N + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine squeeze_zero (fun N ↦ norm_nonneg _) (fun N ↦ ?_) h0
  rw [norm_sub_rev]
  exact norm_krengelOperator_sub_krengelTrunc_le N

/-- **Krengel's operator is compact**: `krengelOperator` is an operator-norm limit of finite-rank
compact operators and is therefore norm-compact. -/
theorem isCompactOperator_krengelOperator : IsCompactOperator krengelOperator :=
  isCompactOperator_of_tendsto tendsto_krengelTrunc
    (Filter.Eventually.of_forall isCompactOperator_krengelTrunc)

/-! ### 5. Non-Order-Boundedness and Non-Existence of Modulus for Krengel's Operator -/

/-- Positive `ℓ²` test vector `a ⟨n, v⟩ = (4 / 9) ^ n` whose symmetric order interval `[-a, a]` has
unbounded image under `krengelOperator`. -/
private noncomputable def krengelWitnessBound : KrengelSpace :=
  ⟨fun idx ↦ (4 / 9 : ℝ) ^ idx.1, by
    have hgeom : Summable fun n : ℕ ↦ (64 / 81 : ℝ) ^ n :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine memℓp_gen' (C := ∑' n : ℕ, (64 / 81 : ℝ) ^ n) fun s ↦ ?_
    let B : Finset ℕ := s.image Sigma.fst
    let S_B : Finset KrengelIndex := B.sigma fun _ ↦ Finset.univ
    have hsub : s ⊆ S_B := fun idx hidx ↦
      Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem Sigma.fst hidx, Finset.mem_univ _⟩
    have hrpow : ∀ idx : KrengelIndex,
        ‖(4 / 9 : ℝ) ^ idx.1‖ ^ (2 : ℝ≥0∞).toReal = (16 / 81 : ℝ) ^ idx.1 := fun idx ↦ by
      rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, ← pow_mul, mul_comm,
        pow_mul]
      norm_num
    simp_rw [hrpow]
    calc
      ∑ idx ∈ s, (16 / 81 : ℝ) ^ idx.1 ≤ ∑ idx ∈ S_B, (16 / 81 : ℝ) ^ idx.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = ∑ n ∈ B, ∑ _u : Fin (2 * n) → Bool, (16 / 81 : ℝ) ^ n := Finset.sum_sigma _ _ _
      _ = ∑ n ∈ B, (64 / 81 : ℝ) ^ n := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
        norm_num
        rw [← mul_pow]
        norm_num
      _ ≤ ∑' n : ℕ, (64 / 81 : ℝ) ^ n :=
        hgeom.sum_le_tsum B fun _ _ ↦ by positivity⟩

private lemma krengelWitnessBound_nonneg : 0 ≤ krengelWitnessBound :=
  lp.nonneg_def.mpr fun idx ↦ by
    change (0 : ℝ) ≤ (4 / 9 : ℝ) ^ idx.1
    positivity

/-- Signed Walsh probe vector in `[-krengelWitnessBound, krengelWitnessBound]` supported on block
`n` and aligned with row `u₀`. -/
private noncomputable def krengelProbe (n : ℕ) (u₀ : Fin (2 * n) → Bool) : KrengelSpace :=
  ⟨fun idx ↦ if h : idx.1 = n then walshSign u₀ (h ▸ idx.2) * (4 / 9 : ℝ) ^ n else 0,
    (lp.memℓp krengelWitnessBound).mono' fun idx ↦ by
      change ‖if h : idx.1 = n then walshSign u₀ (h ▸ idx.2) * (4 / 9 : ℝ) ^ n else 0‖ ≤
        ‖(4 / 9 : ℝ) ^ idx.1‖
      split_ifs with h
      · subst h
        simp
      · rw [norm_zero]
        exact norm_nonneg _⟩

private lemma krengelProbe_mem_Icc (n : ℕ) (u₀ : Fin (2 * n) → Bool) :
    krengelProbe n u₀ ∈ Set.Icc (-krengelWitnessBound) krengelWitnessBound := by
  refine ⟨lp.le_def.mpr fun idx ↦ ?_, lp.le_def.mpr fun idx ↦ ?_⟩
  · change -((4 / 9 : ℝ) ^ idx.1) ≤
      if h : idx.1 = n then walshSign u₀ (h ▸ idx.2) * (4 / 9 : ℝ) ^ n else 0
    split_ifs with h
    · subst h
      have habs : |walshSign u₀ idx.2 * (4 / 9 : ℝ) ^ idx.1| = (4 / 9 : ℝ) ^ idx.1 := by
        rw [abs_mul, abs_walshSign, one_mul, abs_of_nonneg (by positivity)]
      linarith [neg_abs_le (walshSign u₀ idx.2 * (4 / 9 : ℝ) ^ idx.1)]
    · have : (0 : ℝ) ≤ (4 / 9 : ℝ) ^ idx.1 := by positivity
      linarith
  · change (if h : idx.1 = n then walshSign u₀ (h ▸ idx.2) * (4 / 9 : ℝ) ^ n else 0) ≤
      (4 / 9 : ℝ) ^ idx.1
    split_ifs with h
    · subst h
      have habs : |walshSign u₀ idx.2 * (4 / 9 : ℝ) ^ idx.1| = (4 / 9 : ℝ) ^ idx.1 := by
        rw [abs_mul, abs_walshSign, one_mul, abs_of_nonneg (by positivity)]
      linarith [le_abs_self (walshSign u₀ idx.2 * (4 / 9 : ℝ) ^ idx.1)]
    · positivity

private lemma krengelOperator_krengelProbe_self (n : ℕ) (u₀ : Fin (2 * n) → Bool) :
    krengelOperator (krengelProbe n u₀) ⟨n, u₀⟩ = (n + 1 : ℝ)⁻¹ * (8 / 9 : ℝ) ^ n := by
  rw [krengelOperator_apply]
  have hsum : (∑ v : Fin (2 * n) → Bool, walshSign u₀ v * krengelProbe n u₀ ⟨n, v⟩) =
      (4 : ℝ) ^ n * (4 / 9 : ℝ) ^ n := by
    have hterm : ∀ v : Fin (2 * n) → Bool,
        walshSign u₀ v * krengelProbe n u₀ ⟨n, v⟩ = (4 / 9 : ℝ) ^ n := fun v ↦ by
      change walshSign u₀ v * (if h : n = n then walshSign u₀ (h ▸ v) * (4 / 9 : ℝ) ^ n else 0) = _
      rw [dite_eq_left rfl, ← mul_assoc, walshSign_mul_self, one_mul]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
    norm_num
  rw [hsum, mul_inv]
  have h2ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hpow : ((2 : ℝ) ^ n)⁻¹ * ((4 : ℝ) ^ n * (4 / 9 : ℝ) ^ n) = (8 / 9 : ℝ) ^ n := by
    have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
      rw [← mul_pow]
      norm_num
    have h89 : (2 : ℝ) ^ n * (4 / 9 : ℝ) ^ n = (8 / 9 : ℝ) ^ n := by
      rw [← mul_pow]
      norm_num
    calc
      ((2 : ℝ) ^ n)⁻¹ * ((4 : ℝ) ^ n * (4 / 9 : ℝ) ^ n) =
          (((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ n) * ((2 : ℝ) ^ n * (4 / 9 : ℝ) ^ n) := by
        rw [h4]
        ring
      _ = (8 / 9 : ℝ) ^ n := by rw [inv_mul_cancel₀ h2ne, one_mul, h89]
  rw [mul_assoc, hpow]

private lemma nat_add_one_le_four_thirds_pow (n : ℕ) :
    (n + 1 : ℝ) ≤ (4 / 3 : ℝ) ^ (n + 4) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · norm_num
    · rcases eq_or_ne n 1 with rfl | hn1
      · norm_num
      · have hn2 : (2 : ℝ) ≤ n := by
          have : 2 ≤ n := by omega
          exact_mod_cast this
        calc
          ((n + 1 : ℕ) + 1 : ℝ) = (n : ℝ) + 2 := by push_cast; ring
          _ ≤ (4 / 3 : ℝ) * (n + 1 : ℝ) := by linarith
          _ ≤ (4 / 3 : ℝ) * (4 / 3 : ℝ) ^ (n + 4) := by gcongr
          _ = (4 / 3 : ℝ) ^ (n + 1 + 4) := by rw [← pow_succ']

private lemma one_add_div_three_le_four_thirds_pow (n : ℕ) :
    1 + (n : ℝ) / 3 ≤ (4 / 3 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    nlinarith

/-- **Krengel's operator is not order-bounded**: the image of the order interval
`[-krengelWitnessBound, krengelWitnessBound]` under `krengelOperator` has no upper bound in
`KrengelSpace`. -/
theorem not_isOrderBounded_krengelOperator :
    ¬ PaperLib.LinearMap.IsOrderBounded krengelOperator.toLinearMap := by
  intro hOB
  have hle : -krengelWitnessBound ≤ krengelWitnessBound :=
    neg_le_self krengelWitnessBound_nonneg
  obtain ⟨w, hw⟩ := hOB.bddAbove_image_Icc hle
  have hw_bound : ∀ n : ℕ, (16 / 9 : ℝ) ^ n / (n + 1 : ℝ) ≤ ‖w‖ := fun n ↦ by
    let s_n : Finset KrengelIndex := ({n} : Finset ℕ).sigma fun _ ↦ Finset.univ
    have hpos2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have hsum_le := lp.sum_rpow_le_norm_rpow hpos2 w s_n
    rw [ENNReal.toReal_ofNat, Real.rpow_two] at hsum_le
    have hblock_le : ∑ u₀ : Fin (2 * n) → Bool, (w ⟨n, u₀⟩) ^ 2 ≤ ‖w‖ ^ 2 := by
      calc
        ∑ u₀ : Fin (2 * n) → Bool, (w ⟨n, u₀⟩) ^ 2 =
            ∑ idx ∈ s_n, ‖w idx‖ ^ (2 : ℝ≥0∞).toReal := by
          rw [Finset.sum_sigma, Finset.sum_singleton]
          refine Finset.sum_congr rfl fun u₀ _ ↦ ?_
          rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
        _ ≤ ‖w‖ ^ 2 := hsum_le
    have hcoord_ge : ∀ u₀ : Fin (2 * n) → Bool,
        (n + 1 : ℝ)⁻¹ * (8 / 9 : ℝ) ^ n ≤ w ⟨n, u₀⟩ := fun u₀ ↦ by
      have hmem : krengelOperator (krengelProbe n u₀) ∈
          krengelOperator.toLinearMap '' Set.Icc (-krengelWitnessBound) krengelWitnessBound :=
        ⟨krengelProbe n u₀, krengelProbe_mem_Icc n u₀, rfl⟩
      have h1 : krengelOperator (krengelProbe n u₀) ⟨n, u₀⟩ ≤ w ⟨n, u₀⟩ :=
        lp.le_def.mp (hw hmem) ⟨n, u₀⟩
      rwa [krengelOperator_krengelProbe_self] at h1
    have hsq_ge : ((16 / 9 : ℝ) ^ n / (n + 1 : ℝ)) ^ 2 ≤
        ∑ u₀ : Fin (2 * n) → Bool, (w ⟨n, u₀⟩) ^ 2 := by
      calc
        ((16 / 9 : ℝ) ^ n / (n + 1 : ℝ)) ^ 2 =
            (4 : ℝ) ^ n * ((n + 1 : ℝ)⁻¹ * (8 / 9 : ℝ) ^ n) ^ 2 := by
          rw [div_eq_mul_inv, mul_pow, mul_pow]
          have h16 : ((16 / 9 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n * ((8 / 9 : ℝ) ^ n) ^ 2 := by
            rw [← pow_mul, mul_comm n 2, pow_mul, ← pow_mul (8 / 9 : ℝ), mul_comm n 2, pow_mul,
              ← mul_pow]
            norm_num
          rw [h16]
          ring
        _ = ∑ _u₀ : Fin (2 * n) → Bool, ((n + 1 : ℝ)⁻¹ * (8 / 9 : ℝ) ^ n) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
          norm_num
        _ ≤ ∑ u₀ : Fin (2 * n) → Bool, (w ⟨n, u₀⟩) ^ 2 :=
          Finset.sum_le_sum fun u₀ _ ↦
            pow_le_pow_left₀ (by positivity) (hcoord_ge u₀) 2
    have hle_sq : ((16 / 9 : ℝ) ^ n / (n + 1 : ℝ)) ^ 2 ≤ ‖w‖ ^ 2 := hsq_ge.trans hblock_le
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg w) (by rw [← sq, ← sq]; exact hle_sq)
  obtain ⟨N, hN⟩ := exists_nat_gt (3 * ((256 / 81 : ℝ) * ‖w‖))
  have h1 := hw_bound N
  have hNpos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  rw [div_le_iff₀ hNpos] at h1
  have h2 : (N + 1 : ℝ) * (4 / 3 : ℝ) ^ N ≤ (256 / 81 : ℝ) * (16 / 9 : ℝ) ^ N := by
    calc
      (N + 1 : ℝ) * (4 / 3 : ℝ) ^ N ≤ (4 / 3 : ℝ) ^ (N + 4) * (4 / 3 : ℝ) ^ N :=
        mul_le_mul_of_nonneg_right (nat_add_one_le_four_thirds_pow N) (by positivity)
      _ = (4 / 3 : ℝ) ^ 4 * ((4 / 3 : ℝ) ^ N * (4 / 3 : ℝ) ^ N) := by
        rw [pow_add]
        ring
      _ = (256 / 81 : ℝ) * (16 / 9 : ℝ) ^ N := by
        rw [← mul_pow]
        norm_num
  have h3 : (4 / 3 : ℝ) ^ N ≤ (256 / 81 : ℝ) * ‖w‖ := by
    have hmul : (N + 1 : ℝ) * (4 / 3 : ℝ) ^ N ≤ (N + 1 : ℝ) * ((256 / 81 : ℝ) * ‖w‖) :=
      h2.trans (by linarith)
    exact le_of_mul_le_mul_left hmul hNpos
  have h4 := one_add_div_three_le_four_thirds_pow N
  linarith

/-- Krengel's compact operator is not regular (`krengelOperator` cannot be written as a difference
of two positive linear operators on `KrengelSpace`). -/
theorem not_isRegular_krengelOperator :
    ¬ PaperLib.LinearMap.IsRegular krengelOperator.toLinearMap :=
  fun hReg ↦ not_isOrderBounded_krengelOperator hReg.isOrderBounded

/-- **Krengel's compact operator admits no modulus**: there is no linear operator
`M : KrengelSpace →ₗ[ℝ] KrengelSpace` realizing `sup {|krengelOperator x| : x ∈ [-u, u]}` for all
`0 ≤ u` in `KrengelSpace`. -/
theorem not_exists_modulus_krengelOperator :
    ¬ ∃ M : KrengelSpace →ₗ[ℝ] KrengelSpace, ∀ u : KrengelSpace, 0 ≤ u →
      IsLUB {y : KrengelSpace | ∃ x ∈ Set.Icc (-u) u, y = |krengelOperator x|} (M u) := by
  rintro ⟨M, hM⟩
  refine not_isOrderBounded_krengelOperator ?_
  rw [PaperLib.LinearMap.isOrderBounded_iff_bddAbove_Icc_zero]
  intro u hu
  refine ⟨M u, ?_⟩
  rintro _ ⟨x, ⟨hx0, hxu⟩, rfl⟩
  have hx_mem : x ∈ Set.Icc (-u) u := ⟨(neg_nonpos.mpr hu).trans hx0, hxu⟩
  have habs_le : |krengelOperator x| ≤ M u := (hM u hu).1 ⟨x, hx_mem, rfl⟩
  exact (le_abs_self (krengelOperator x)).trans habs_le

/-- Krengel's operator is nonzero. -/
theorem krengelOperator_ne_zero : krengelOperator ≠ 0 := by
  intro h
  exact not_isOrderBounded_krengelOperator
    (by rw [h]; exact PaperLib.LinearMap.isOrderBounded_zero)

/-- Krengel's operator has exact operator norm `1` (attained on block `0`). -/
theorem norm_krengelOperator : ‖krengelOperator‖ = 1 := by
  classical
  refine le_antisymm norm_krengelOperator_le ?_
  let idx₀ : KrengelIndex := ⟨0, Fin.elim0⟩
  let e₀ : KrengelSpace := lp.single 2 idx₀ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]
    rw [lp.norm_single (E := fun _ : KrengelIndex ↦ ℝ) (p := 2) (by norm_num) idx₀ (1 : ℝ),
      norm_one]
  have heval : krengelOperator e₀ idx₀ = 1 := by
    change krengelOperator e₀ ⟨0, Fin.elim0⟩ = 1
    rw [krengelOperator_apply, pow_zero, Nat.cast_zero, zero_add, one_mul, inv_one, one_mul,
      Finset.sum_eq_single Fin.elim0]
    · have hw : walshSign (m := 2 * 0) Fin.elim0 Fin.elim0 = 1 := by
        rw [walshSign_def]
        exact Finset.prod_eq_one fun r _ ↦ r.elim0
      have he₀_self : e₀ ⟨0, Fin.elim0⟩ = 1 :=
        lp.single_apply_self (E := fun _ : KrengelIndex ↦ ℝ) 2 idx₀ (1 : ℝ)
      rw [hw, he₀_self, one_mul]
    · intro v _ hv
      exact absurd (funext fun r ↦ r.elim0) hv
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  have h1 : (1 : ℝ) ≤ ‖krengelOperator e₀‖ := by
    have hle := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (krengelOperator e₀) idx₀
    rwa [heval, norm_one] at hle
  have h2 : ‖krengelOperator e₀‖ ≤ ‖krengelOperator‖ := by
    simpa only [he₀_norm, mul_one] using krengelOperator.le_opNorm e₀
  exact h1.trans h2

end KrengelOperator

end PaperLib

end
