module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Probability.UniformOn

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# $p$-Adic Additive Haar Measures and Fixed-Lattice Column-Span Probabilities

For a prime $p$, equipping $\mathbb{Z}_p$ with its Borel $\sigma$-algebra and normalized additive
Haar probability measure induces an i.i.d. Haar measure on $n \times n$ matrices over
$\mathbb{Z}_p$ and on $k$-tuples of such matrices. Reducing modulo $p^m$ pushes Haar measure
forward to the uniform distribution on $\mathbb{Z}/p^m\mathbb{Z}$, $M_n(\mathbb{Z}/p^m\mathbb{Z})$,
and $M_n(\mathbb{Z}/p^m\mathbb{Z})^k$. Following Friedman and Washington (1989) and Huang (2025,
*Forum Mathematicum*), Smith normal form over the local PID $\mathbb{Z}_p$ and mod-$p^{m+1}$
coset counting yield:

1. **Modulo-$p^m$ pushforward uniformity**: reducing Haar random $p$-adic integers, matrices, and
   matrix tuples modulo $p^m$ yields the uniform distribution on the corresponding finite quotient.
2. **Column spans, cokernels, partial products, and cokernel flags**: canonical submodule chains
   $\mathrm{colSpan}(M_0 \cdots M_{j-1})$ and ascending quotient flag steps.
3. **Fixed-lattice column-span probability**: every submodule $L \le \mathbb{Z}_p^n$ of finite
   index $p^m$ is free of rank $n$ over $\mathbb{Z}_p$, and a Haar random $B \in M_n(\mathbb{Z}_p)$
   has column span $L$ with probability $p^{-mn} \prod_{j=0}^{n-1} (1 - p^{-(j+1)})$.

## Main declarations

* `PaperLib.NumberTheory.CohenLenstra.padicIntHaarProb`,
  `PaperLib.NumberTheory.CohenLenstra.padicMatrixHaarProb`,
  `PaperLib.NumberTheory.CohenLenstra.map_toZModPow_padicIntHaarProb`,
  `PaperLib.NumberTheory.CohenLenstra.map_toZModPow_padicMatrixHaarProb`,
  `PaperLib.NumberTheory.CohenLenstra.map_toZModPow_pi_padicMatrixHaarProb`:
  Haar & mod-$p^m$ uniformity.
* `PaperLib.NumberTheory.CohenLenstra.padicMatrixColSpan`,
  `PaperLib.NumberTheory.CohenLenstra.padicMatrixCokernel`,
  `PaperLib.NumberTheory.CohenLenstra.padicPartialProd`,
  `PaperLib.NumberTheory.CohenLenstra.padicCokernelFlagStep`:
  column spans, cokernels, partial products, and flag steps.
* `PaperLib.NumberTheory.CohenLenstra.finrank_submodule_padicInt_eq_of_index_pos`,
  `PaperLib.NumberTheory.CohenLenstra.nonempty_linearEquiv_of_index_eq_pow`,
  `PaperLib.NumberTheory.CohenLenstra.isUnit_padicInt_iff_toZMod_ne_zero`,
  `PaperLib.NumberTheory.CohenLenstra.padicMatrixColSpan_eq_top_iff_isUnit_toZMod_det`,
  `PaperLib.NumberTheory.CohenLenstra.exists_basis_matrix_of_index_eq_pow`,
  `PaperLib.NumberTheory.CohenLenstra.exists_modPow_set_colSpan_eq`,
  `PaperLib.NumberTheory.CohenLenstra.padicMatrixHaarProb_real_colSpan_eq`:
  fixed-lattice probability.

## References

* E. Friedman and L. C. Washington, *On the distribution of divisor class groups of curves over a
  finite field*, Théorie des Nombres (Quebec, PQ, 1987), de Gruyter, 1989, pp. 227--239.
* Y. Huang, *Cokernels of products of random $p$-adic matrices*, Forum Math. (2025).
* Yifeng Huang, Hoi H. Nguyen, Roger Van Peski, *Cohen-Lenstra flag universality for random
  matrix products*, arXiv:2508.10127 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NumberTheory.CohenLenstra

open AddCommGroup MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

private abbrev MatP (p n : ℕ) [Fact p.Prime] := Matrix (Fin n) (Fin n) ℤ_[p]

private abbrev MatZ (a n : ℕ) := Matrix (Fin n) (Fin n) (ZMod a)

private abbrev VecP (p n : ℕ) [Fact p.Prime] := Fin n → ℤ_[p]

private noncomputable def etaProd (p n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (1 - ((p : ℝ) ^ (j + 1))⁻¹)

private noncomputable abbrev redMat {p n : ℕ} [Fact p.Prime] (m : ℕ) (A : MatP p n) :
    MatZ (p ^ m) n := A.map (PadicInt.toZModPow m)

private lemma redMat_mul {p n : ℕ} [Fact p.Prime] (m : ℕ) (A B : MatP p n) :
    redMat m (A * B) = redMat m A * redMat m B := by ext; simp [redMat, Matrix.mul_apply]

private lemma card_eq_codomain_mul_ker {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Surjective f) : Nat.card A = Nat.card B * Nat.card f.ker := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf).toEquiv]

/-! ### 1. Additive Haar probability measure on $\mathbb{Z}_p$ and $M_n(\mathbb{Z}_p)$ -/

section HaarMeasure

/-- Normalized additive Haar probability measure on the compact additive group $\mathbb{Z}_p$
equipped with its Borel $\sigma$-algebra. -/
noncomputable def padicIntHaarProb (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] : Measure ℤ_[p] :=
  Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts ℤ_[p])

/-- Definitional unfolding of `padicIntHaarProb`. -/
theorem padicIntHaarProb_def (p : ℕ) [Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] :
    padicIntHaarProb p = Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts ℤ_[p]) :=
  by rfl

/-- `padicIntHaarProb p` is a probability measure on $\mathbb{Z}_p$. -/
instance instIsProbabilityMeasurePadicIntHaarProb (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] : IsProbabilityMeasure (padicIntHaarProb p) :=
  ⟨by rw [padicIntHaarProb_def, ← TopologicalSpace.PositiveCompacts.coe_top]
      exact Measure.addHaarMeasure_self⟩

/-- `padicIntHaarProb p` is invariant under left addition on $\mathbb{Z}_p$. -/
instance instIsAddLeftInvariantPadicIntHaarProb (p : ℕ) [Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] : Measure.IsAddLeftInvariant (padicIntHaarProb p) := by
  rw [padicIntHaarProb_def]; infer_instance

/-- `padicIntHaarProb p` is an additive Haar measure on $\mathbb{Z}_p$. -/
instance instIsAddHaarMeasurePadicIntHaarProb (p : ℕ) [Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] : Measure.IsAddHaarMeasure (padicIntHaarProb p) := by
  rw [padicIntHaarProb_def]; infer_instance

/-- Reduction modulo $p^m$ on $\mathbb{Z}_p$ is measurable with respect to any Borel-compatible
measurable structure on $\mathbb{Z}_p$ and the discrete measurable structure on
$\mathbb{Z}/p^m\mathbb{Z}$. -/
theorem measurable_toZModPow (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [OpensMeasurableSpace ℤ_[p]] (m : ℕ) :
    Measurable (PadicInt.toZModPow (p := p) m) := fun s _ ↦
  (isOpen_discrete s |>.preimage (PadicInt.continuous_toZModPow m)).measurableSet

/-- Reduction modulo $p^m$ from $\mathbb{Z}_p$ onto $\mathbb{Z}/p^m\mathbb{Z}$ is surjective. -/
theorem surjective_toZModPow (p : ℕ) [Fact p.Prime] (m : ℕ) :
    Function.Surjective (PadicInt.toZModPow (p := p) m) := fun x ↦
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (Fact.out : p.Prime).ne_zero⟩
  ⟨(x.val : ℤ_[p]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩

/-- Pushing `padicIntHaarProb p` forward along `PadicInt.toZModPow m` assigns measure $p^{-m}$ to
every singleton in $\mathbb{Z}/p^m\mathbb{Z}$. -/
theorem map_toZModPow_padicIntHaarProb_singleton (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (m : ℕ) (x : ZMod (p ^ m)) :
    (padicIntHaarProb p).map (PadicInt.toZModPow m) {x} = ((p : ℝ≥0∞) ^ m)⁻¹ := by
  have hp : p.Prime := Fact.out; have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  let ν := (padicIntHaarProb p).map (PadicInt.toZModPow m); have hm := measurable_toZModPow p m
  have hconst (y : ZMod (p ^ m)) : ν {y} = ν {0} := by
    obtain ⟨z, rfl⟩ := surjective_toZModPow p m y
    rw [Measure.map_apply hm (.singleton _), Measure.map_apply hm (.singleton _),
      show PadicInt.toZModPow m ⁻¹' {PadicInt.toZModPow m z} =
          (fun w : ℤ_[p] ↦ -z + w) ⁻¹' (PadicInt.toZModPow m ⁻¹' {0}) by
        ext w; simp only [Set.mem_preimage, Set.mem_singleton_iff, map_add, map_neg]
        exact ⟨fun h ↦ by rw [h, neg_add_cancel],
          fun h ↦ eq_of_sub_eq_zero (by rwa [sub_eq_add_neg, add_comm])⟩, measure_preimage_add]
  have hsum : (∑ y : ZMod (p ^ m), ν {y}) = 1 := by
    rw [← measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
        fun _ _ ↦ .singleton _,
      show (⋃ y ∈ (Finset.univ : Finset (ZMod (p ^ m))), ({y} : Set _)) = Set.univ by ext; simp,
      Measure.map_apply hm .univ, Set.preimage_univ, measure_univ]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    Nat.cast_pow p m] at hsum
  rw [hconst x, ← one_mul (ν {0}), ← ENNReal.inv_mul_cancel (pow_ne_zero m
    (Nat.cast_ne_zero.mpr hp.ne_zero)) (ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)),
    mul_assoc, hsum, mul_one]

private lemma eq_uniformOn_univ_of_forall_singleton {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (ν : Measure Ω)
    (h : ∀ x : Ω, ν {x} = (Fintype.card Ω : ℝ≥0∞)⁻¹) : ν = uniformOn Set.univ := by
  classical
  ext s _
  let sFin := s.toFinite.toFinset
  have h1 : ν s = (sFin.card : ℝ≥0∞) * (Fintype.card Ω : ℝ≥0∞)⁻¹ := by
    rw [show s = ⋃ x ∈ sFin, ({x} : Set Ω) by ext x; simp [sFin],
      measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
        fun _ _ ↦ .singleton _]
    simp_rw [h, Finset.sum_const, nsmul_eq_mul]
  rw [h1, uniformOn_univ, Measure.count_apply_finite s s.toFinite, div_eq_mul_inv]

/-- Pushing `padicIntHaarProb p` forward along `PadicInt.toZModPow m` yields the uniform
probability measure on $\mathbb{Z}/p^m\mathbb{Z}$. -/
theorem map_toZModPow_padicIntHaarProb (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (m : ℕ) :
    (padicIntHaarProb p).map (PadicInt.toZModPow m) = uniformOn Set.univ :=
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (Fact.out : p.Prime).ne_zero⟩
  eq_uniformOn_univ_of_forall_singleton _ fun x ↦ by
    rw [map_toZModPow_padicIntHaarProb_singleton, ZMod.card, Nat.cast_pow]

/-- Normalized additive Haar probability measure on $n \times n$ matrices over $\mathbb{Z}_p$,
defined as the product of $n^2$ independent copies of `padicIntHaarProb p` transported along
`Matrix.ofMeasurableEquiv`. -/
noncomputable def padicMatrixHaarProb (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (n : ℕ) :
    Measure (Matrix (Fin n) (Fin n) ℤ_[p]) :=
  (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ padicIntHaarProb p).map
    (Matrix.ofMeasurableEquiv (Fin n) (Fin n) ℤ_[p])

/-- Definitional unfolding of `padicMatrixHaarProb`. -/
theorem padicMatrixHaarProb_def (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (n : ℕ) :
    padicMatrixHaarProb p n =
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ padicIntHaarProb p).map
        (Matrix.ofMeasurableEquiv (Fin n) (Fin n) ℤ_[p]) := by rfl

/-- `padicMatrixHaarProb p n` is a probability measure on $M_n(\mathbb{Z}_p)$. -/
instance instIsProbabilityMeasurePadicMatrixHaarProb (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (n : ℕ) :
    IsProbabilityMeasure (padicMatrixHaarProb p n) :=
  ⟨by rw [padicMatrixHaarProb_def, Measure.map_apply (Matrix.ofMeasurableEquiv _ _ _).measurable
        .univ, Set.preimage_univ, measure_univ]⟩

/-- Entrywise reduction modulo $p^m$ on $M_n(\mathbb{Z}_p)$ is measurable. -/
theorem measurable_matrix_map_toZModPow (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [OpensMeasurableSpace ℤ_[p]] (n m : ℕ) :
    Measurable (fun A : Matrix (Fin n) (Fin n) ℤ_[p] ↦ A.map (PadicInt.toZModPow m)) :=
  Matrix.measurable_iff.mpr fun _ _ ↦ (measurable_toZModPow p m).comp Matrix.measurable_apply

/-- Tuplewise entrywise reduction modulo $p^m$ on $\mathrm{Fin}\,k \to M_n(\mathbb{Z}_p)$ is
measurable. -/
theorem measurable_pi_matrix_map_toZModPow (p k n m : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [OpensMeasurableSpace ℤ_[p]] :
    Measurable (fun (M : Fin k → Matrix (Fin n) (Fin n) ℤ_[p]) i ↦
      (M i).map (PadicInt.toZModPow m)) :=
  Measurable.of_eval fun i ↦ (measurable_matrix_map_toZModPow p n m).comp (measurable_pi_apply i)

private instance instMeasurableSingletonClassMatrix {m n α : Type*} [Countable m] [Countable n]
    [MeasurableSpace α] [MeasurableSingletonClass α] : MeasurableSingletonClass (Matrix m n α) :=
  ⟨fun A ↦ (show ({A} : Set (Matrix m n α)) = (Matrix.ofMeasurableEquiv m n α).symm ⁻¹'
        (Set.univ.pi fun i ↦ Set.univ.pi fun j ↦ {A i j}) by ext B; simp [Matrix.ext_iff]) ▸
      (Matrix.ofMeasurableEquiv m n α).symm.measurable
        (MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦ .singleton _)⟩

/-- Pushing `padicMatrixHaarProb p n` forward along entrywise reduction modulo $p^m$ assigns
measure $(p^m)^{-n^2}$ to every singleton matrix in $M_n(\mathbb{Z}/p^m\mathbb{Z})$. -/
theorem map_toZModPow_padicMatrixHaarProb_singleton (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (n m : ℕ)
    (A₀ : Matrix (Fin n) (Fin n) (ZMod (p ^ m))) :
    (padicMatrixHaarProb p n).map (fun A ↦ A.map (PadicInt.toZModPow m)) {A₀} =
      (((p : ℝ≥0∞) ^ m) ^ (n * n))⁻¹ := by
  have hm := measurable_matrix_map_toZModPow p n m
  have he := (Matrix.ofMeasurableEquiv (Fin n) (Fin n) ℤ_[p]).measurable
  rw [padicMatrixHaarProb_def, Measure.map_map hm he,
    Measure.map_apply (hm.comp he) (.singleton A₀),
    show ((fun A : MatP p n ↦ A.map (PadicInt.toZModPow m)) ∘
          ⇑(Matrix.ofMeasurableEquiv (Fin n) (Fin n) ℤ_[p])) ⁻¹' {A₀} =
        Set.univ.pi fun i : Fin n ↦ Set.univ.pi fun j : Fin n ↦
          (PadicInt.toZModPow m) ⁻¹' {A₀ i j} by
      ext g; simp only [Set.mem_preimage, Function.comp_apply, Matrix.coe_ofMeasurableEquiv,
        Set.mem_singleton_iff, Set.mem_univ_pi]
      exact ⟨fun h i j ↦ by rw [← h]; rfl, fun h ↦ Matrix.ext fun i j ↦ h i j⟩, Measure.pi_pi]
  have hcol (i j : Fin n) : padicIntHaarProb p (PadicInt.toZModPow m ⁻¹' {A₀ i j}) =
      ((p : ℝ≥0∞) ^ m)⁻¹ := by
    rw [← Measure.map_apply (measurable_toZModPow p m) (.singleton _)]
    exact map_toZModPow_padicIntHaarProb_singleton p m (A₀ i j)
  simp_rw [Measure.pi_pi, hcol, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_mul, ← ENNReal.inv_pow]

/-- Pushing `padicMatrixHaarProb p n` forward along entrywise reduction modulo $p^m$ yields the
uniform probability measure on $M_n(\mathbb{Z}/p^m\mathbb{Z})$. -/
theorem map_toZModPow_padicMatrixHaarProb (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (n m : ℕ) :
    (padicMatrixHaarProb p n).map (fun A ↦ A.map (PadicInt.toZModPow m)) =
      uniformOn Set.univ := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (Fact.out : p.Prime).ne_zero⟩
  refine eq_uniformOn_univ_of_forall_singleton _ fun A₀ ↦ ?_
  rw [map_toZModPow_padicMatrixHaarProb_singleton, show Fintype.card (MatZ (p ^ m) n) =
      (p ^ m) ^ (n * n) by rw [← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_zmod,
        Nat.card_fin], Nat.cast_pow, Nat.cast_pow]

/-- Pushing the $k$-fold product measure of `padicMatrixHaarProb p n` forward along tuplewise
entrywise reduction modulo $p^m$ yields the uniform probability measure on
$\mathrm{Fin}\,k \to M_n(\mathbb{Z}/p^m\mathbb{Z})$. -/
theorem map_toZModPow_pi_padicMatrixHaarProb (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (k n m : ℕ) :
    (Measure.pi fun _ : Fin k ↦ padicMatrixHaarProb p n).map
        (fun M i ↦ (M i).map (PadicInt.toZModPow m)) =
      uniformOn Set.univ := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (Fact.out : p.Prime).ne_zero⟩
  refine eq_uniformOn_univ_of_forall_singleton _ fun M₀ ↦ ?_
  rw [Measure.map_apply (measurable_pi_matrix_map_toZModPow p k n m) (.singleton M₀),
    show (fun M : Fin k → MatP p n ↦ fun i ↦ (M i).map (PadicInt.toZModPow m)) ⁻¹' {M₀} =
        Set.univ.pi fun i : Fin k ↦ (fun A : MatP p n ↦ redMat m A) ⁻¹' {M₀ i} by
      ext M; simp [funext_iff], Measure.pi_pi]
  have hterm (i : Fin k) : padicMatrixHaarProb p n ((fun A ↦ redMat m A) ⁻¹' {M₀ i}) =
      (((p : ℝ≥0∞) ^ m) ^ (n * n))⁻¹ := by
    rw [← Measure.map_apply (measurable_matrix_map_toZModPow p n m) (.singleton _)]
    exact map_toZModPow_padicMatrixHaarProb_singleton p n m (M₀ i)
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.inv_pow]
  rw [show Fintype.card (Fin k → MatZ (p ^ m) n) = ((p ^ m) ^ (n * n)) ^ k by
    rw [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card, Matrix.card_matrix,
      Nat.card_zmod, Nat.card_fin], Nat.cast_pow, Nat.cast_pow, Nat.cast_pow]

end HaarMeasure

/-! ### 2. Matrix column spans, cokernels, partial products, and fixed-lattice probability -/

section FixedLattice

/-- The column span $\mathrm{im}(A) \le \mathbb{Z}_p^n$ of an $n \times n$ matrix $A$ over
$\mathbb{Z}_p$. -/
noncomputable def padicMatrixColSpan {p : ℕ} [Fact p.Prime] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ_[p]) : Submodule ℤ_[p] (Fin n → ℤ_[p]) :=
  LinearMap.range (Matrix.mulVecLin A)

/-- Definitional unfolding of `padicMatrixColSpan`. -/
theorem padicMatrixColSpan_def {p : ℕ} [Fact p.Prime] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ_[p]) :
    padicMatrixColSpan A = LinearMap.range (Matrix.mulVecLin A) := by rfl

theorem mem_padicMatrixColSpan_iff {p : ℕ} [Fact p.Prime] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℤ_[p]} {v : Fin n → ℤ_[p]} :
    v ∈ padicMatrixColSpan A ↔ ∃ x : Fin n → ℤ_[p], A.mulVec x = v := by
  exact LinearMap.mem_range

@[simp] theorem padicMatrixColSpan_one {p : ℕ} [Fact p.Prime] {n : ℕ} :
    padicMatrixColSpan (1 : Matrix (Fin n) (Fin n) ℤ_[p]) = ⊤ := by
  rw [padicMatrixColSpan_def, Matrix.mulVecLin_one, LinearMap.range_id]

/-- Column span of a matrix product $A B$ as the image of `padicMatrixColSpan B` under $A$. -/
theorem padicMatrixColSpan_mul {p : ℕ} [Fact p.Prime] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℤ_[p]) :
    padicMatrixColSpan (A * B) = (padicMatrixColSpan B).map (Matrix.mulVecLin A) := by
  rw [padicMatrixColSpan_def, padicMatrixColSpan_def, Matrix.mulVecLin_mul, LinearMap.range_comp]

/-- Right multiplication shrinks column spans: $\mathrm{colSpan}(A B) \le \mathrm{colSpan}(A)$. -/
theorem padicMatrixColSpan_mul_le {p : ℕ} [Fact p.Prime] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℤ_[p]) : padicMatrixColSpan (A * B) ≤ padicMatrixColSpan A := by
  rw [padicMatrixColSpan_mul, padicMatrixColSpan_def]; rintro v ⟨w, _, rfl⟩; exact ⟨w, rfl⟩

/-- The cokernel $\mathbb{Z}_p^n / \mathrm{colSpan}(A)$ of an $n \times n$ matrix $A$ over
$\mathbb{Z}_p$. -/
abbrev padicMatrixCokernel {p : ℕ} [Fact p.Prime] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ_[p]) : Type := (Fin n → ℤ_[p]) ⧸ padicMatrixColSpan A

private lemma prod_ofFn_succ {α : Type*} [Monoid α] {k : ℕ} (M : Fin k → α) (i : Fin k) :
    (List.ofFn (fun t : Fin (i.val + 1) ↦ M ⟨t.val, by omega⟩)).prod =
      (List.ofFn (fun t : Fin i.val ↦ M ⟨t.val, by omega⟩)).prod * M i := by
  rw [← List.prod_singleton (x := M i), ← List.prod_append]
  congr 1; refine List.ext_getElem (by simp) fun r hr₁ _ ↦ ?_; rw [List.getElem_ofFn]
  by_cases hlt : r < i.val
  · rw [List.getElem_append_left (by simpa using hlt), List.getElem_ofFn]
  · obtain rfl : r = i.val := by simp at hr₁; omega
    simp [List.getElem_append_right]

/-- The $j$-th partial product $M_0 M_1 \cdots M_{j-1}$ of a $k$-tuple of $n \times n$ matrices
over $\mathbb{Z}_p$, equal to the identity matrix at $j = 0$ and the full product at
$j = \mathrm{Fin.last}\,k$. -/
noncomputable def padicPartialProd {p : ℕ} [Fact p.Prime] {k n : ℕ}
    (M : Fin k → Matrix (Fin n) (Fin n) ℤ_[p]) (j : Fin (k + 1)) :
    Matrix (Fin n) (Fin n) ℤ_[p] := (List.ofFn (fun i : Fin j.val ↦ M ⟨i.val, by omega⟩)).prod

/-- Definitional unfolding of `padicPartialProd`. -/
theorem padicPartialProd_def {p : ℕ} [Fact p.Prime] {k n : ℕ}
    (M : Fin k → Matrix (Fin n) (Fin n) ℤ_[p]) (j : Fin (k + 1)) :
    padicPartialProd M j = (List.ofFn (fun i : Fin j.val ↦ M ⟨i.val, by omega⟩)).prod := by rfl

@[simp] theorem padicPartialProd_zero {p : ℕ} [Fact p.Prime] {k n : ℕ}
    (M : Fin k → Matrix (Fin n) (Fin n) ℤ_[p]) : padicPartialProd M 0 = 1 := by
  simp [padicPartialProd_def]

@[simp] theorem padicPartialProd_succ {p : ℕ} [Fact p.Prime] {k n : ℕ}
    (M : Fin k → Matrix (Fin n) (Fin n) ℤ_[p]) (i : Fin k) :
    padicPartialProd M i.succ = padicPartialProd M i.castSucc * M i := by exact prod_ofFn_succ M i

/-- Column spans of partial products form a descending chain of $\mathbb{Z}_p$-submodules. -/
theorem padicMatrixColSpan_padicPartialProd_antitone {p : ℕ} [Fact p.Prime] {k n : ℕ}
    (M : Fin k → Matrix (Fin n) (Fin n) ℤ_[p]) :
    Antitone (fun j : Fin (k + 1) ↦ padicMatrixColSpan (padicPartialProd M j)) := by
  have hnat : Antitone (fun m : ℕ ↦
      if hm : m < k + 1 then padicMatrixColSpan (padicPartialProd M ⟨m, hm⟩) else ⊥) :=
    antitone_nat_of_succ_le fun m ↦ by
      by_cases hm : m + 1 < k + 1
      · simp only [hm, (by omega : m < k + 1), ↓reduceDIte]
        rw [show (⟨m + 1, hm⟩ : Fin (k + 1)) = (⟨m, by omega⟩ : Fin k).succ from rfl,
          padicPartialProd_succ]; exact padicMatrixColSpan_mul_le _ _
      · simp [hm]
  intro a b hab; simpa only [a.isLt, b.isLt, ↓reduceDIte] using hnat hab

/-- The $j$-th subgroup in the ascending cokernel flag inside
$\mathrm{cok}(M_0 \cdots M_{k-1})$, given by the image of
$\mathrm{colSpan}(M_0 \cdots M_{k - 1 - j})$. -/
noncomputable def padicCokernelFlagStep {p : ℕ} [Fact p.Prime] {k n : ℕ}
    (M : Fin k → Matrix (Fin n) (Fin n) ℤ_[p]) (j : Fin (k + 1)) :
    AddSubgroup (padicMatrixCokernel (padicPartialProd M (Fin.last k))) :=
  ((padicMatrixColSpan (padicPartialProd M (Fin.rev j))).map
    (padicMatrixColSpan (padicPartialProd M (Fin.last k))).mkQ).toAddSubgroup

/-- Definitional unfolding of `padicCokernelFlagStep`. -/
theorem padicCokernelFlagStep_def {p : ℕ} [Fact p.Prime] {k n : ℕ}
    (M : Fin k → Matrix (Fin n) (Fin n) ℤ_[p]) (j : Fin (k + 1)) :
    padicCokernelFlagStep M j =
      ((padicMatrixColSpan (padicPartialProd M (Fin.rev j))).map
        (padicMatrixColSpan (padicPartialProd M (Fin.last k))).mkQ).toAddSubgroup := by rfl

@[simp] theorem padicCokernelFlagStep_zero {p : ℕ} [Fact p.Prime] {k n : ℕ}
    (M : Fin k → Matrix (Fin n) (Fin n) ℤ_[p]) : padicCokernelFlagStep M 0 = ⊥ := by
  rw [padicCokernelFlagStep_def, Fin.rev_zero, Submodule.mkQ_map_self]
  exact Submodule.bot_toAddSubgroup

@[simp] theorem padicCokernelFlagStep_last {p : ℕ} [Fact p.Prime] {k n : ℕ}
    (M : Fin k → Matrix (Fin n) (Fin n) ℤ_[p]) :
    padicCokernelFlagStep M (Fin.last k) = ⊤ := by
  rw [padicCokernelFlagStep_def, Fin.rev_last, padicPartialProd_zero, padicMatrixColSpan_one,
    Submodule.map_top, Submodule.range_mkQ, Submodule.top_toAddSubgroup]

/-- The cokernel flag subgroups `padicCokernelFlagStep M` form an ascending chain. -/
theorem padicCokernelFlagStep_mono {p : ℕ} [Fact p.Prime] {k n : ℕ}
    (M : Fin k → Matrix (Fin n) (Fin n) ℤ_[p]) : Monotone (padicCokernelFlagStep M) := fun _ _ h ↦
  Submodule.map_mono (padicMatrixColSpan_padicPartialProd_antitone M (Fin.rev_le_rev.mpr h))

private noncomputable def zmodPowVecHom (p n N : ℕ) [Fact p.Prime] :
    VecP p n →+ (Fin n → ZMod (p ^ N)) :=
  AddMonoidHom.mk' (fun v i ↦ PadicInt.toZModPow N (v i)) fun _ _ ↦ by funext i; simp

private lemma surjective_zmodPowVecHom (p n N : ℕ) [Fact p.Prime] [NeZero (p ^ N)] :
    Function.Surjective (zmodPowVecHom p n N) :=
  fun w ↦ ⟨fun i ↦ ((w i).val : ℤ_[p]), funext fun i ↦ by simp [zmodPowVecHom]⟩

private lemma exists_nsmul_eq_of_zmodPowVecHom_eq_zero {p n N : ℕ} [Fact p.Prime]
    {v : VecP p n} (hv : zmodPowVecHom p n N v = 0) : ∃ u : VecP p n, v = (p ^ N) • u := by
  choose u hu using fun i ↦ (PadicInt.toZModPow_eq_zero_iff_dvd N (v i)).mp (congr_fun hv i)
  exact ⟨u, funext fun i ↦ by rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow]; exact hu i⟩

private noncomputable def liftZModPowMat {p n M : ℕ} [Fact p.Prime] (C₀ : MatZ (p ^ M) n) :
    MatP p n := Matrix.of fun i j ↦ ((C₀ i j).val : ℤ_[p])

private lemma map_liftZModPowMat {p n M : ℕ} [Fact p.Prime] [NeZero (p ^ M)]
    (C₀ : MatZ (p ^ M) n) : redMat M (liftZModPowMat (p := p) C₀) = C₀ := by
  ext i j; simp [redMat, liftZModPowMat]

private lemma mul_ofCols_mulVec {R : Type*} [CommRing R] {n : ℕ}
    (E : Matrix (Fin n) (Fin n) R) (c : Fin n → Fin n → R) (i j : Fin n) :
    (E * Matrix.of fun a b ↦ c b a) i j = E.mulVec (c j) i := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

private lemma exists_matrix_smul_of_map_toZModPow_eq {p n M : ℕ} [Fact p.Prime] {A B : MatP p n}
    (h : redMat M A = redMat M B) : ∃ Δ : MatP p n, A - B = ((p : ℤ_[p]) ^ M) • Δ := by
  choose Δ hΔ using fun i j : Fin n ↦ (PadicInt.toZModPow_eq_zero_iff_dvd M ((A - B) i j)).mp
    (by rw [Matrix.sub_apply, map_sub]; exact sub_eq_zero.mpr (congr_fun (congr_fun h i) j))
  exact ⟨Matrix.of Δ, Matrix.ext fun i j ↦ by
    simpa only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] using hΔ i j⟩

private lemma map_toZMod_add_smul_p {p n : ℕ} [Fact p.Prime] (C X : MatP p n) :
    (C + (p : ℤ_[p]) • X).map PadicInt.toZMod = C.map PadicInt.toZMod :=
  Matrix.ext fun _ _ ↦ by simp [(PadicInt.toZMod_eq_zero_iff_dvd (p : ℤ_[p])).mpr dvd_rfl]

private lemma smul_mem_of_index_eq {p n d : ℕ} [Fact p.Prime] (hd : 0 < d)
    {L : Submodule ℤ_[p] (VecP p n)} (hL : L.toAddSubgroup.index = d) (v : VecP p n) :
    ((d : ℤ_[p]) • v) ∈ L := by
  have : Finite (VecP p n ⧸ L.toAddSubgroup) :=
    Nat.finite_of_card_ne_zero (by rw [show Nat.card _ = d from hL]; exact hd.ne')
  simpa [Nat.cast_smul_eq_nsmul] using (QuotientAddGroup.eq_zero_iff _).mp
    (show QuotientAddGroup.mk' L.toAddSubgroup (d • v) = 0 by
      rw [map_nsmul, ← hL]; exact card_nsmul_eq_zero')

/-- Every $\mathbb{Z}_p$-submodule $L \le \mathbb{Z}_p^n$ of finite positive additive index has
the same $\mathbb{Z}_p$-rank as $\mathbb{Z}_p^n$. -/
theorem finrank_submodule_padicInt_eq_of_index_pos {p n d : ℕ} [Fact p.Prime] (hd : 0 < d)
    {L : Submodule ℤ_[p] (Fin n → ℤ_[p])} (hL : L.toAddSubgroup.index = d) :
    Module.finrank ℤ_[p] L = Module.finrank ℤ_[p] (Fin n → ℤ_[p]) :=
  le_antisymm (Submodule.finrank_le L) <| LinearMap.finrank_le_finrank_of_injective (f :=
    { toFun := fun v ↦ ⟨(d : ℤ_[p]) • v, smul_mem_of_index_eq hd hL v⟩
      map_add' := fun u v ↦ Subtype.ext (smul_add (d : ℤ_[p]) u v)
      map_smul' := fun r v ↦ Subtype.ext (smul_comm (d : ℤ_[p]) r v) })
    fun _ _ huv ↦ funext fun i ↦ mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd.ne')
      (congr_fun (congr_arg Subtype.val huv) i)

/-- Every submodule $L \le \mathbb{Z}_p^n$ of finite index $p^m$ is free of rank $n$ over
$\mathbb{Z}_p$, i.e., linearly isomorphic to $\mathbb{Z}_p^n$. -/
theorem nonempty_linearEquiv_of_index_eq_pow {p n m : ℕ} [Fact p.Prime]
    {L : Submodule ℤ_[p] (Fin n → ℤ_[p])} (hL : L.toAddSubgroup.index = p ^ m) :
    Nonempty (L ≃ₗ[ℤ_[p]] (Fin n → ℤ_[p])) :=
  ⟨(Submodule.smithNormalFormBotBasis (Pi.basisFun ℤ_[p] (Fin n))
    (finrank_submodule_padicInt_eq_of_index_pos (pow_pos (Fact.out : p.Prime).pos m) hL)).equivFun⟩

/-- A $p$-adic integer $z \in \mathbb{Z}_p$ is a unit if and only if its mod-$p$ reduction is
nonzero. -/
theorem isUnit_padicInt_iff_toZMod_ne_zero {p : ℕ} [Fact p.Prime] (z : ℤ_[p]) :
    IsUnit z ↔ PadicInt.toZMod z ≠ 0 := by
  rw [ne_eq, PadicInt.toZMod_eq_zero_iff_dvd]
  refine ⟨fun hz hdvd ↦ ((isUnit_of_dvd_unit hdvd hz).map PadicInt.toZMod).ne_zero
      ((PadicInt.toZMod_eq_zero_iff_dvd (p : ℤ_[p])).mpr dvd_rfl), fun hndvd ↦ ?_⟩
  have hspan := PadicInt.span_singleton_eq_span_pow_valuation (x := z)
    (fun h0 ↦ hndvd (h0 ▸ dvd_zero _))
  have hval : z.valuation = 0 := by_contra fun hv ↦ hndvd ((dvd_pow_self _ hv).trans
    (Ideal.mem_span_singleton.mp (by rw [← hspan]; exact Ideal.subset_span rfl)))
  rw [hval, pow_zero] at hspan
  exact Ideal.span_singleton_eq_top.mp (hspan.trans Ideal.span_singleton_one)

/-- If an $n \times n$ matrix $C$ over $\mathbb{Z}_p$ has full column span $\mathbb{Z}_p^n$,
then $\det(C)$ is a unit in $\mathbb{Z}_p$. -/
theorem isUnit_det_of_padicMatrixColSpan_eq_top {p n : ℕ} [Fact p.Prime]
    {C : Matrix (Fin n) (Fin n) ℤ_[p]} (htop : padicMatrixColSpan C = ⊤) : IsUnit C.det := by
  choose x hx using fun j : Fin n ↦ show ∃ x : VecP p n, C.mulVec x = Pi.single j 1 by
    rw [← mem_padicMatrixColSpan_iff, htop]; trivial
  have hCD : C * Matrix.of (fun i j ↦ x j i) = 1 := Matrix.ext fun i j ↦ by
    rw [mul_ofCols_mulVec, hx j, Matrix.one_apply, Pi.single_apply, eq_comm]
  exact IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, hCD, Matrix.det_one])

/-- A matrix $C \in M_n(\mathbb{Z}_p)$ has column span $\mathbb{Z}_p^n$ if and only if
$\det(C \bmod p)$ is a unit in $\mathbb{Z}/p\mathbb{Z}$. -/
theorem padicMatrixColSpan_eq_top_iff_isUnit_toZMod_det {p n : ℕ} [Fact p.Prime]
    (C : Matrix (Fin n) (Fin n) ℤ_[p]) :
    padicMatrixColSpan C = ⊤ ↔ IsUnit (C.map PadicInt.toZMod).det := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det PadicInt.toZMod C, isUnit_iff_ne_zero,
    ← isUnit_padicInt_iff_toZMod_ne_zero]
  exact ⟨isUnit_det_of_padicMatrixColSpan_eq_top, fun hu ↦ eq_top_iff.mpr fun v _ ↦
    mem_padicMatrixColSpan_iff.mpr ⟨C⁻¹.mulVec v, by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv C hu, Matrix.one_mulVec]⟩⟩

private lemma card_isUnit_det_zmod_div_pow (p n : ℕ) [Fact p.Prime] :
    (Nat.card {A : MatZ p n // IsUnit A.det} : ℝ) / ((p : ℝ) ^ (n * n)) = etaProd p n := by
  have hp : p.Prime := Fact.out; have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  let eqv : GL (Fin n) (ZMod p) ≃ {A : MatZ p n // IsUnit A.det} :=
    ⟨fun g ↦ ⟨g.val, (Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit⟩,
      fun ⟨A, hA⟩ ↦ Matrix.GeneralLinearGroup.mk'' A hA, fun _ ↦ Units.ext rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have hcast : (Nat.card {A : MatZ p n // IsUnit A.det} : ℝ) =
      ∏ i ∈ Finset.range n, ((p : ℝ) ^ n - (p : ℝ) ^ i) := by
    rw [← Nat.card_congr eqv, Matrix.card_GL_field, ← Fin.prod_univ_eq_prod_range, Nat.cast_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by
      simp only [ZMod.card, Nat.cast_sub (Nat.pow_le_pow_right hp.pos i.isLt.le), Nat.cast_pow]
  rw [hcast, show ((p : ℝ) ^ (n * n)) = ∏ _i ∈ Finset.range n, ((p : ℝ) ^ n) by
      rw [Finset.prod_const, Finset.card_range, ← pow_mul], ← Finset.prod_div_distrib]
  refine (Finset.prod_congr rfl fun i hi ↦ ?_).trans
    (Finset.prod_range_reflect (fun k ↦ 1 - ((p : ℝ) ^ (k + 1))⁻¹) n)
  have hsplit : (p : ℝ) ^ n = (p : ℝ) ^ i * (p : ℝ) ^ (n - i) := by
    rw [← pow_add, Nat.add_sub_of_le (Finset.mem_range.mp hi).le]
  rw [show n - 1 - i + 1 = n - i by have := Finset.mem_range.mp hi; omega, sub_div,
    div_self (pow_ne_zero n hp_pos.ne'), hsplit, div_mul_eq_div_div,
    div_self (pow_ne_zero i hp_pos.ne'), one_div]

private lemma natCard_image_mul_ker_of_coset_closed {A B : Type*} [AddCommGroup A] [Finite A]
    [AddCommGroup B] (f : A →+ B) {S : Set A} (hS : ∀ x ∈ S, ∀ k ∈ f.ker, x + k ∈ S) :
    Nat.card (f '' S) * Nat.card f.ker = Nat.card S := by
  classical
  let _ := Fintype.ofFinite (f '' S); let φ : S → f '' S :=
    fun x ↦ ⟨f x.val, x.val, x.property, rfl⟩
  have hfib (y : f '' S) : Nat.card {x : S // φ x = y} = Nat.card f.ker := by
    let x₀ : S := ⟨y.property.choose, y.property.choose_spec.1⟩
    refine Nat.card_congr ⟨fun ⟨x, hx⟩ ↦ ⟨x.val - x₀.val, ?_⟩,
      fun k ↦ ⟨⟨x₀.val + k.val, hS x₀.val x₀.property k.val k.property⟩, Subtype.ext ?_⟩,
      fun ⟨_, _⟩ ↦ Subtype.ext (Subtype.ext (by simp)), fun _ ↦ Subtype.ext (by simp)⟩
    · change f (x.val - x₀.val) = 0
      rw [map_sub, show f x.val =
        y.val from congrArg Subtype.val hx, y.property.choose_spec.2, sub_self]
    · change f (x₀.val + k.val) =
      y.val; rw [map_add, k.property, add_zero, y.property.choose_spec.2]
  rw [show Nat.card S = ∑ y : f '' S, Nat.card {x : S // φ x = y} by
    rw [← Nat.card_sigma]; exact Nat.card_congr (Equiv.sigmaFiberEquiv φ).symm]
  simp_rw [hfib, Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]

/-- Basis-matrix factorization for any $\mathbb{Z}_p$-submodule $L \le \mathbb{Z}_p^n$ of
index $p^m$: there exist matrices $E, E' \in M_n(\mathbb{Z}_p)$ with $E$ injective of column span
$L$, $E E' = E' E = p^m I_n$, characterizing matrices $B$ with $\mathrm{colSpan}(B) = L$ as
$E C$ with $\det(C \bmod p) \in (\mathbb{Z}/p\mathbb{Z})^\times$. -/
theorem exists_basis_matrix_of_index_eq_pow {p n m : ℕ} [Fact p.Prime]
    {L : Submodule ℤ_[p] (Fin n → ℤ_[p])} (hL : L.toAddSubgroup.index = p ^ m) :
    ∃ E E' : Matrix (Fin n) (Fin n) ℤ_[p], Function.Injective (Matrix.mulVecLin E) ∧
      padicMatrixColSpan E = L ∧ E * E' = ((p : ℤ_[p]) ^ m) • 1 ∧
      E' * E = ((p : ℤ_[p]) ^ m) • 1 ∧ ∀ B : Matrix (Fin n) (Fin n) ℤ_[p],
        padicMatrixColSpan B = L ↔
          ∃ C : Matrix (Fin n) (Fin n) ℤ_[p], B = E * C ∧ IsUnit (C.map PadicInt.toZMod).det := by
  obtain ⟨eL⟩ := nonempty_linearEquiv_of_index_eq_pow hL
  let E : MatP p n := LinearMap.toMatrix' (L.subtype.comp eL.symm.toLinearMap)
  have hE_lin : Matrix.mulVecLin E = L.subtype.comp eL.symm.toLinearMap :=
    LinearMap.mulVecLin_toMatrix' _
  have hE_inj : Function.Injective (Matrix.mulVecLin E) :=
    hE_lin ▸ Subtype.val_injective.comp eL.symm.injective
  have hE_range : padicMatrixColSpan E = L := by
    rw [padicMatrixColSpan_def, hE_lin, LinearMap.range_comp, LinearEquiv.range,
      Submodule.map_top, Submodule.range_subtype]
  choose xE hxE using fun j : Fin n ↦ show ∃ x, E.mulVec x = ((p ^ m : ℕ) : ℤ_[p]) • Pi.single j 1
    by rw [← mem_padicMatrixColSpan_iff, hE_range]
       exact smul_mem_of_index_eq (pow_pos (Fact.out : p.Prime).pos m) hL _
  let E' : MatP p n := Matrix.of fun i j ↦ xE j i
  have hEE' : E * E' = ((p : ℤ_[p]) ^ m) • (1 : MatP p n) := Matrix.ext fun i j ↦ by
    rw [mul_ofCols_mulVec, hxE j]; simp [Matrix.one_apply, Pi.single_apply]
  have hE'E : E' * E = ((p : ℤ_[p]) ^ m) • (1 : MatP p n) := Matrix.ext fun i j ↦ by
    have hv : E.mulVec ((E' * E).mulVec (Pi.single j 1)) =
        E.mulVec ((((p : ℤ_[p]) ^ m) • (1 : MatP p n)).mulVec (Pi.single j 1)) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hEE', Matrix.smul_mul, Matrix.one_mul,
        Matrix.mulVec_mulVec, Matrix.mul_smul, Matrix.mul_one]
    simpa only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply] using
      congr_fun (hE_inj hv) i
  refine ⟨E, E', hE_inj, hE_range, hEE', hE'E, fun B ↦ ⟨fun hBL ↦ ?_, fun ⟨C, hBEC, hC⟩ ↦ ?_⟩⟩
  · choose c hc using fun j : Fin n ↦ show ∃ c, E.mulVec c = B.mulVec (Pi.single j 1) by
      rw [← mem_padicMatrixColSpan_iff, hE_range, ← hBL]
      exact mem_padicMatrixColSpan_iff.mpr ⟨_, rfl⟩
    let C : MatP p n := Matrix.of fun i j ↦ c j i
    have hBEC : B = E * C := Matrix.ext fun i j ↦ by rw [mul_ofCols_mulVec, hc j]; simp
    refine ⟨C, hBEC, (padicMatrixColSpan_eq_top_iff_isUnit_toZMod_det C).mp (eq_top_iff.mpr ?_)⟩
    intro v _; have hvL : E.mulVec v ∈ padicMatrixColSpan B := by
      rw [hBL, ← hE_range, mem_padicMatrixColSpan_iff]; exact ⟨v, rfl⟩
    rw [hBEC, padicMatrixColSpan_mul, Submodule.mem_map] at hvL
    rcases hvL with ⟨w, _, hwE⟩; rwa [← hE_inj hwE]
  · rw [hBEC, padicMatrixColSpan_mul, (padicMatrixColSpan_eq_top_iff_isUnit_toZMod_det C).mpr hC,
      Submodule.map_top, ← padicMatrixColSpan_def, hE_range]

/-- Modulo-$p^{m+1}$ preimage characterization and exact coset count for the event
`padicMatrixColSpan B = L` where $L \le \mathbb{Z}_p^n$ has index $p^m$. -/
theorem exists_modPow_set_colSpan_eq {p n m : ℕ} [Fact p.Prime]
    {L : Submodule ℤ_[p] (Fin n → ℤ_[p])} (hL : L.toAddSubgroup.index = p ^ m) :
    ∃ S : Set (Matrix (Fin n) (Fin n) (ZMod (p ^ (m + 1)))),
      {B : Matrix (Fin n) (Fin n) ℤ_[p] | padicMatrixColSpan B = L} =
        (fun A : Matrix (Fin n) (Fin n) ℤ_[p] ↦ A.map (PadicInt.toZModPow (m + 1))) ⁻¹' S ∧
      Nat.card S * (p ^ m) ^ n * p ^ (n * n) =
        Nat.card {A : Matrix (Fin n) (Fin n) (ZMod p) // IsUnit A.det} *
          Nat.card (Matrix (Fin n) (Fin n) (ZMod (p ^ (m + 1)))) := by
  have hp : p.Prime := Fact.out; let M := m + 1
  have : NeZero (p ^ M) := ⟨pow_ne_zero M hp.ne_zero⟩
  obtain ⟨E, E', _, hE_range, hEE', hE'E, hspan_iff⟩ := exists_basis_matrix_of_index_eq_pow hL
  let π₁ : MatZ (p ^ M) n →+ MatZ p n := AddMonoidHom.mk'
    (fun A ↦ A.map (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero m)) (ZMod p)))
    fun _ _ ↦ by ext i j; simp
  have hπ₁_redM (C : MatP p n) : π₁ (redMat M C) = C.map PadicInt.toZMod :=
    Matrix.ext fun i j ↦ PadicInt.cast_toZModPow_eq_toZMod (Nat.succ_ne_zero m) (C i j)
  let μE : MatZ (p ^ M) n →+ MatZ (p ^ M) n :=
    AddMonoidHom.mk' (redMat M E * ·) (Matrix.mul_add _)
  let U_M : Set (MatZ (p ^ M) n) := {C | IsUnit (π₁ C).det}; let S_M := μE '' U_M
  have hpre_eq : {B | padicMatrixColSpan B = L} = redMat M ⁻¹' S_M := by
    ext B; simp only [Set.mem_ofPred_eq, Set.mem_preimage, S_M, Set.mem_image, U_M, hspan_iff]
    refine ⟨fun ⟨C, hC, hU⟩ ↦ ⟨redMat M C, by simpa [hπ₁_redM] using hU,
        by rw [hC, redMat_mul]; rfl⟩, fun ⟨C₀, hC₀, hBC₀⟩ ↦ ?_⟩
    let C := liftZModPowMat (p := p) C₀; have hredC : redMat M C = C₀ := map_liftZModPowMat C₀
    obtain ⟨Δ, hB_eq⟩ := exists_matrix_smul_of_map_toZModPow_eq (p := p) (n := n) (M := M)
      (A := B) (B := E * C) (by rw [← hBC₀, ← hredC, redMat_mul]; rfl)
    refine ⟨C + (p : ℤ_[p]) • (E' * Δ), ?_, by rwa [map_toZMod_add_smul_p, ← hπ₁_redM, hredC]⟩
    rw [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, hEE', Matrix.smul_mul,
      Matrix.one_mul, ← mul_smul, ← pow_succ', ← hB_eq]; abel
  have hker_le : μE.ker ≤ π₁.ker := fun C₀ hC₀ ↦ by
    let C := liftZModPowMat (p := p) C₀; have hredC : redMat M C = C₀ := map_liftZModPowMat C₀
    have h0 : redMat M (E * C) = 0 := by rw [redMat_mul, hredC]; exact hC₀
    obtain ⟨D, hEC_eq⟩ := exists_matrix_smul_of_map_toZModPow_eq (p := p) (n := n) (M := M)
      (A := E * C) (B := 0) (by rw [h0]; ext; simp [redMat])
    rw [sub_zero] at hEC_eq
    have hpmC : ((p : ℤ_[p]) ^ m) • C = ((p : ℤ_[p]) ^ m) • ((p : ℤ_[p]) • (E' * D)) := by
      rw [← Matrix.one_mul C, ← Matrix.smul_mul, ← hE'E, Matrix.mul_assoc, hEC_eq,
        Matrix.mul_smul, pow_succ, mul_comm ((p : ℤ_[p]) ^ m), mul_smul, smul_comm]
    have hC_eq : C = (p : ℤ_[p]) • (E' * D) := Matrix.ext fun i j ↦ mul_left_cancel₀
      (pow_ne_zero m (Nat.cast_ne_zero.mpr hp.ne_zero)) (congr_fun (congr_fun hpmC i) j)
    change π₁ C₀ = 0; rw [← hredC, hπ₁_redM, hC_eq, ← zero_add ((p : ℤ_[p]) • _),
      map_toZMod_add_smul_p]; ext i j; simp
  have hSM_mul_ker : Nat.card S_M * Nat.card μE.ker = Nat.card U_M :=
    natCard_image_mul_ker_of_coset_closed μE fun x hx k hk ↦ by
      change IsUnit (π₁ (x + k)).det; rw [map_add, hker_le hk, add_zero]; exact hx
  have hrange_mul_ker : Nat.card μE.range * Nat.card μE.ker = Nat.card (MatZ (p ^ M) n) := by
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup μE.ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange μE).toEquiv]
  let qM := zmodPowVecHom p n M; let L_M := L.toAddSubgroup.map qM
  have hcard_LM_mul : Nat.card L_M * p ^ m = Nat.card (Fin n → ZMod (p ^ M)) := by
    let ψ := (QuotientAddGroup.mk' L_M).comp qM
    have hψ_ker : ψ.ker = L.toAddSubgroup := le_antisymm (fun v hv ↦ by
      obtain ⟨u, hu, huv⟩ := (QuotientAddGroup.eq_zero_iff _).mp hv
      obtain ⟨w, hw⟩ := exists_nsmul_eq_of_zmodPowVecHom_eq_zero
        (show qM (v - u) = 0 by rw [map_sub, huv, sub_self])
      have hpmw : (p ^ m) • w ∈ L := by
        rw [← Nat.cast_smul_eq_nsmul (R := ℤ_[p])]
        exact smul_mem_of_index_eq (pow_pos hp.pos m) hL w
      have hpow : (p ^ M) • w ∈ L := by
        rw [show M = m + 1 from rfl, pow_succ', mul_smul]
        exact L.toAddSubgroup.nsmul_mem hpmw p
      simpa [← hw] using L.add_mem hpow hu)
      fun v hv ↦ (QuotientAddGroup.eq_zero_iff _).mpr ⟨v, hv, rfl⟩
    have hqψ : Nat.card ((Fin n → ZMod (p ^ M)) ⧸ L_M) = L.toAddSubgroup.index :=
      (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ψ
        ((QuotientAddGroup.mk'_surjective L_M).comp (surjective_zmodPowVecHom p n M))).toEquiv
        ).symm.trans (Nat.card_congr (QuotientAddGroup.quotientAddEquivOfEq hψ_ker).toEquiv)
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup L_M, hqψ, hL, mul_comm]
  have hrange_eq_cols : Nat.card μE.range = (Nat.card L_M) ^ n := by
    let colEquiv : μE.range ≃ (Fin n → L_M) :=
      { toFun := fun A j ↦ ⟨fun i ↦ A.val i j, by
          let C₀ := A.property.choose
          refine ⟨E.mulVec (fun i ↦ liftZModPowMat (p := p) C₀ i j),
            by change E.mulVec _ ∈ L; rw [← hE_range, mem_padicMatrixColSpan_iff]; exact ⟨_, rfl⟩,
            funext fun i ↦ ?_⟩
          rw [show A.val i j =
            (μE C₀) i j from congr_fun (congr_fun A.property.choose_spec.symm i) j]
          simp [qM, zmodPowVecHom, μE, redMat, liftZModPowMat,
            Matrix.mul_apply, Matrix.mulVec, dotProduct]⟩
        invFun := fun cols ↦ ⟨Matrix.of fun i j ↦ (cols j).val i, by
          choose c hc using fun j : Fin n ↦ show ∃ c, qM (E.mulVec c) = (cols j).val by
            rcases (cols j).property with ⟨v, hvL, hvq⟩
            rcases mem_padicMatrixColSpan_iff.mp (hE_range.symm ▸ hvL) with ⟨c, rfl⟩
            exact ⟨c, hvq⟩
          refine ⟨redMat M (Matrix.of fun i j ↦ c j i), Matrix.ext fun i j ↦ ?_⟩
          simpa [qM, zmodPowVecHom, μE, redMat, Matrix.mul_apply, Matrix.mulVec, dotProduct] using
            congr_fun (hc j) i⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by ext i j; rfl)
        right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl }
    rw [Nat.card_congr colEquiv, Nat.card_pi, Finset.prod_const, Finset.card_univ]; simp
  have hπ₁_surj : Function.Surjective π₁ := fun A₀ ↦
    ⟨Matrix.of fun i j ↦ ((A₀ i j).val : ZMod (p ^ M)), by
      ext i j; change ZMod.cast ((A₀ i j).val : ZMod (p ^ M)) = A₀ i j
      rw [ZMod.cast_natCast (dvd_pow_self p (Nat.succ_ne_zero m)), ZMod.natCast_zmod_val]⟩
  have hUM_mul : Nat.card U_M * p ^ (n * n) =
      Nat.card {A : MatZ p n // IsUnit A.det} * Nat.card (MatZ (p ^ M) n) := by
    have himg : π₁ '' U_M = {A : MatZ p n | IsUnit A.det} := by
      ext A₀; simp only [Set.mem_image, U_M, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, hC, hCA⟩ ↦ hCA ▸ hC,
        fun hA₀ ↦ ⟨_, by rw [(hπ₁_surj A₀).choose_spec]; exact hA₀, (hπ₁_surj A₀).choose_spec⟩⟩
    have hcoset := natCard_image_mul_ker_of_coset_closed π₁ (S := U_M) fun x hx k hk ↦ by
      change IsUnit (π₁ (x + k)).det; rw [map_add, hk, add_zero]; exact hx
    rw [himg] at hcoset; rw [card_eq_codomain_mul_ker π₁ hπ₁_surj, Matrix.card_matrix,
      Nat.card_zmod, Nat.card_fin, ← show Nat.card ↑{A : MatZ p n | IsUnit A.det} =
        Nat.card {A : MatZ p n // IsUnit A.det} from rfl, ← hcoset]; ring
  have hMat_mul : Nat.card μE.range * (p ^ m) ^ n = Nat.card (MatZ (p ^ M) n) := by
    rw [hrange_eq_cols, ← mul_pow, hcard_LM_mul, Matrix.card_matrix, Nat.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.card_fin, ← pow_mul]
  have hker_pos : 0 < Nat.card μE.ker := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hrange_mul_ker
    have : 0 < Nat.card (MatZ (p ^ M) n) := by
      rw [Matrix.card_matrix, Nat.card_zmod]; exact pow_pos (pow_pos hp.pos M) _
    omega
  refine ⟨S_M, hpre_eq, Nat.mul_right_cancel hker_pos ?_⟩
  calc Nat.card S_M * (p ^ m) ^ n * p ^ (n * n) * Nat.card μE.ker
      = (Nat.card S_M * Nat.card μE.ker) * p ^ (n * n) * (p ^ m) ^ n := by ring
    _ = (Nat.card U_M * p ^ (n * n)) * (p ^ m) ^ n := by rw [hSM_mul_ker]
    _ = Nat.card {A : MatZ p n // IsUnit A.det} *
          (Nat.card (MatZ (p ^ M) n) * (p ^ m) ^ n) := by rw [hUM_mul]; ring
    _ = Nat.card {A : MatZ p n // IsUnit A.det} *
          (Nat.card μE.range * (p ^ m) ^ n * Nat.card μE.ker) := by rw [← hrange_mul_ker]; ring
    _ = Nat.card {A : MatZ p n // IsUnit A.det} * Nat.card (MatZ (p ^ M) n) *
          Nat.card μE.ker := by rw [hMat_mul]; ring

/-- **Fixed-lattice column-span probability**: for any submodule $L \le \mathbb{Z}_p^n$ of finite
index $[\mathbb{Z}_p^n : L] = p^m$, the `padicMatrixHaarProb p n` probability that a random matrix
$B \in M_n(\mathbb{Z}_p)$ has column span equal to $L$ is
$(p^m)^{-n} \prod_{j=0}^{n-1} (1 - p^{-(j+1)})$. -/
theorem padicMatrixHaarProb_real_colSpan_eq (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] {n m : ℕ}
    {L : Submodule ℤ_[p] (Fin n → ℤ_[p])} (hL : L.toAddSubgroup.index = p ^ m) :
    (padicMatrixHaarProb p n).real {B | padicMatrixColSpan B = L} =
      ((p : ℝ) ^ m)⁻¹ ^ n * ∏ j ∈ Finset.range n, (1 - ((p : ℝ) ^ (j + 1))⁻¹) := by
  have hp : p.Prime := Fact.out; have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  obtain ⟨S_M, hpre_eq, hcard_eq⟩ := exists_modPow_set_colSpan_eq hL
  let M := m + 1; have : NeZero (p ^ M) := ⟨pow_ne_zero M hp.ne_zero⟩
  have hprob : (padicMatrixHaarProb p n).real {B | padicMatrixColSpan B = L} =
      (Nat.card S_M : ℝ) / ((Nat.card (MatZ (p ^ M) n) : ℝ)) := by
    rw [hpre_eq, Measure.real_def, ← Measure.map_apply (measurable_matrix_map_toZModPow p n M)
        S_M.toFinite.countable.measurableSet, map_toZModPow_padicMatrixHaarProb, uniformOn_univ]
    classical
    rw [Measure.count_apply_finite S_M S_M.toFinite, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Set.Finite.card_toFinset]
  have hMat_pos : (0 : ℝ) < (Nat.card (MatZ (p ^ M) n) : ℝ) := Nat.cast_pos.mpr (by
    rw [Matrix.card_matrix, Nat.card_zmod]; exact pow_pos (pow_pos hp.pos M) _)
  have hp_pow_ne : ((p : ℝ) ^ m) ^ n ≠ 0 := (pow_pos (pow_pos hp_pos m) n).ne'
  have hp_nn_ne : (p : ℝ) ^ (n * n) ≠ 0 := pow_ne_zero _ hp_pos.ne'
  have hreal : (Nat.card S_M : ℝ) * (((p : ℝ) ^ m) ^ n) * ((p : ℝ) ^ (n * n)) =
      (Nat.card {A : MatZ p n // IsUnit A.det} : ℝ) * (Nat.card (MatZ (p ^ M) n) : ℝ) := by
    exact_mod_cast hcard_eq
  change _ = ((p : ℝ) ^ m)⁻¹ ^ n * etaProd p n
  rw [hprob, ← card_isUnit_det_zmod_div_pow p n, inv_pow, div_eq_iff hMat_pos.ne']
  apply mul_right_cancel₀ hp_pow_ne; apply mul_right_cancel₀ hp_nn_ne; rw [hreal]
  field_simp [hp_pow_ne, hp_nn_ne]

end FixedLattice

end PaperLib.NumberTheory.CohenLenstra
