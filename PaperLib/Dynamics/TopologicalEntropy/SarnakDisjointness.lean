module

public import PaperLib.Dynamics.Minimal.OpenFactor
public import PaperLib.Dynamics.SymbolicDynamics.Marker
public import PaperLib.Dynamics.TopologicalEntropy.Symbolic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import PaperLib.Dynamics.TopologicalEntropy.IterateProduct
import PaperLib.NumberTheory.ArithmeticFunction.TotientSum
import Mathlib.Dynamics.TopologicalEntropy.Semiconj

/-!
# Two-Sided Subshift Fekete Entropy, Squarefree Möbius Density, and Sarnak Disjointness

This module develops three reusable bridges connecting symbolic topological entropy, elementary
analytic number theory of the Möbius function, and Sarnak's Möbius disjointness program:

1. **Two-Sided Subshift Fekete Entropy, Bi-Complexity, Minimality, and Metric Uniformity**:
   defines `Dynamics.twoSidedLogWordSeq Z n = log (# W_n(Z))`, proves Fekete subadditivity and
   convergence of `(1 / n) log (# W_n(Z))` to its infimum over `n ≥ 1`, identifies
   `coverEntropy ⇑(twoSidedShift A) Z` with that infimum, bridges `twoSidedWordSet` on a bundled
   two-sided subshift `X : Subshift A ℤ` to `X.biComplexity`, establishes subsequence zero-entropy
   detection `Dynamics.coverEntropy_twoSidedShift_subshift_eq_zero_of_subseq`, proves Gottschalk's
   compact equivalence `Dynamics.isMinimalSubset_univ_iff_nonempty_and_isMinimal` between forward
   and two-sided minimality of homeomorphisms, and identifies the induced combinatorial metric
   uniformity `Dynamics.subshiftMetricSpace X` with the product subtype uniformity so that
   `coverEntropy ⇑(subshiftShiftHomeomorph X) Set.univ = coverEntropy ⇑(twoSidedShift A) X`.
2. **Cesàro Mean of Squarefree Indicators**: proves the divisor-square Möbius identity
   `μ(n)^2 = ∑_{d^2 ∣ n} μ(d)` (`ArithmeticFunction.moebius_sq_eq_sum_div_sq`) and the asymptotic
   density `(1 / N) ∑_{n=1}^N μ(n)^2 → 6 / π^2` (`ArithmeticFunction.tendsto_sum_moebius_sq_div`)
   from `ArithmeticFunction.hasSum_moebius_div_sq`.
3. **Canonical Open Sarnak Conjecture and Eisner's Polynomial Sarnak Conjecture**: formalizes
   object-wise sequential and linear Möbius disjointness (`Dynamics.SatisfiesSeqSarnakDisjointness`,
   `Dynamics.SatisfiesSarnakDisjointness`), real-observable equivalences, factor descent and
   topological conjugacy invariance, the canonical open `Prop` `Dynamics.SarnakConjecture`
   (Sarnak 2010) and Eisner's `Prop` `Dynamics.PolynomialSarnakConjecture` (Eisner 2015, refuted
   for $\deg P \ge 2$ by Lian–Shi 2021, Kanigowski–Lemańczyk–Radziwiłł 2023, and Pavlov 2023; open
   for $\deg P = 1$) with universe-polymorphic counterparts (`PaperLib/CONJECTURES.md`), standard
   Lean axioms
   conditional recovery of `(1 / N) ∑ μ(n) → 0` and linear-from-polynomial specialization, and the
   unconditional positive-entropy refutation
   `Dynamics.not_satisfiesSarnakDisjointness_twoSidedShift_fin_three` on `ℤ → Fin 3`.

## Main declarations

- `Dynamics.twoSidedLogWordSeq`, `Dynamics.ncard_twoSidedWordSet_zero`,
  `Dynamics.one_le_ncard_twoSidedWordSet`, `Dynamics.subadditive_twoSidedLogWordSeq`,
  `Dynamics.tendsto_twoSidedLogWordSeq_div`, `Dynamics.coverEntropy_twoSidedShift_eq_sInf`.
- `Dynamics.twoSidedShift_image_subshift`, `Dynamics.ncard_twoSidedWordSet_subshift`,
  `Dynamics.coverEntropy_twoSidedShift_subshift`,
  `Dynamics.coverEntropy_twoSidedShift_subshift_eq_zero_of_subseq`.
- `Dynamics.isMinimalSubset_univ_iff_nonempty_and_isMinimal`, `Dynamics.subshiftMetricSpace`,
  `Dynamics.subshiftMetricSpace_toTopologicalSpace_eq`,
  `Dynamics.subshiftMetricSpace_toUniformSpace_eq`, `Dynamics.coverEntropy_subshiftShiftHomeomorph`.
- `ArithmeticFunction.moebius_sq_eq_sum_div_sq`, `ArithmeticFunction.tendsto_sum_moebius_sq_div`.
- `Dynamics.SatisfiesSeqSarnakDisjointness`, `Dynamics.SatisfiesSarnakDisjointness`,
  `Dynamics.satisfiesSeqSarnakDisjointness_iff_real`,
  `Dynamics.satisfiesSarnakDisjointness_iff_real`,
  `Dynamics.SatisfiesSeqSarnakDisjointness.of_surjective_semiconj`,
  `Dynamics.satisfiesSeqSarnakDisjointness_iff_of_homeomorph_semiconj`,
  `Dynamics.SatisfiesSarnakDisjointness.of_surjective_semiconj`,
  `Dynamics.satisfiesSarnakDisjointness_iff_of_homeomorph_semiconj`.
- `Dynamics.SarnakConjectureUniv`, `Dynamics.SarnakConjecture`,
  `Dynamics.PolynomialSarnakConjectureUniv`, `Dynamics.PolynomialSarnakConjecture`,
  `Dynamics.satisfiesSarnakDisjointness_refl_iff`,
  `Dynamics.tendsto_sum_moebius_div_of_sarnakConjecture`,
  `Dynamics.satisfiesSarnakDisjointness_of_polynomialSarnakConjecture`,
  `Dynamics.coverEntropy_twoSidedShiftMetricSpace_univ`,
  `Dynamics.not_satisfiesSarnakDisjointness_twoSidedShift_fin_three`.

## References

* Ronnie Pavlov, *Minimal zero entropy subshifts can be unrestricted along any sparse set*,
  arXiv:2308.08013 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open ENNReal EReal ExpGrowth Filter Function Set SymbolicDynamics.FullShift UniformSpace
open scoped Finset Topology

/-! ### 1. Two-Sided Subshift Fekete Entropy, Bi-Complexity, Minimality, and Metric Bridge -/

namespace Dynamics

section TwoSidedFekete

/-- Real logarithmic word-complexity sequence $a_n = \log(\# \mathcal{W}_n(Z))$ for a two-sided
configuration set $Z \subseteq A^{\mathbb{Z}}$. -/
noncomputable def twoSidedLogWordSeq {A : Type*} (Z : Set (ℤ → A)) (n : ℕ) : ℝ :=
  Real.log ((twoSidedWordSet Z n).ncard : ℝ)

/-- Definitional unfolding of `Dynamics.twoSidedLogWordSeq`. -/
theorem twoSidedLogWordSeq_def {A : Type*} (Z : Set (ℤ → A)) :
    twoSidedLogWordSeq Z = fun n ↦ Real.log ((twoSidedWordSet Z n).ncard : ℝ) := rfl

/-- Evaluation of `Dynamics.twoSidedLogWordSeq Z n`. -/
@[simp, grind =]
theorem twoSidedLogWordSeq_apply {A : Type*} (Z : Set (ℤ → A)) (n : ℕ) :
    twoSidedLogWordSeq Z n = Real.log ((twoSidedWordSet Z n).ncard : ℝ) := rfl

/-- For any nonempty $Z \subseteq A^{\mathbb{Z}}$, the empty-word set $\mathcal{W}_0(Z)$ has
cardinality $1$. -/
theorem ncard_twoSidedWordSet_zero {A : Type*} {Z : Set (ℤ → A)} (hZ : Z.Nonempty) :
    (twoSidedWordSet Z 0).ncard = 1 := by
  obtain ⟨x, hx⟩ := hZ
  rw [show twoSidedWordSet Z 0 = {Fin.elim0} from Set.ext fun w ↦
    ⟨fun _ ↦ mem_singleton_iff.mpr (Subsingleton.elim w Fin.elim0),
      fun _ ↦ mem_twoSidedWordSet_iff.mpr ⟨x, hx, fun k ↦ Fin.elim0 k⟩⟩,
    Set.ncard_singleton]

/-- Over a finite alphabet, every nonempty $Z \subseteq A^{\mathbb{Z}}$ satisfies
$1 \le \# \mathcal{W}_n(Z)$ for all $n \in \mathbb{N}$. -/
theorem one_le_ncard_twoSidedWordSet {A : Type*} [Finite A] {Z : Set (ℤ → A)} (hZ : Z.Nonempty)
    (n : ℕ) : 1 ≤ (twoSidedWordSet Z n).ncard :=
  (ncard_twoSidedWordSet_zero hZ).symm.trans_le (ncard_twoSidedWordSet_monotone Z (Nat.zero_le n))

/-- Subadditivity of `Dynamics.twoSidedLogWordSeq Z` on a nonempty forward-shift-invariant subset
$Z \subseteq A^{\mathbb{Z}}$ over a finite alphabet. -/
theorem subadditive_twoSidedLogWordSeq {A : Type*} [Finite A] [TopologicalSpace A]
    {Z : Set (ℤ → A)} (hZ_ne : Z.Nonempty) (hZ_inv : MapsTo ⇑(twoSidedShift A) Z Z) :
    Subadditive (twoSidedLogWordSeq Z) := fun m n ↦ by
  have hm := Nat.cast_pos (α := ℝ).mpr (one_le_ncard_twoSidedWordSet hZ_ne m)
  have hn := Nat.cast_pos (α := ℝ).mpr (one_le_ncard_twoSidedWordSet hZ_ne n)
  have hmn := Nat.cast_pos (α := ℝ).mpr (one_le_ncard_twoSidedWordSet hZ_ne (m + n))
  rw [twoSidedLogWordSeq_apply, twoSidedLogWordSeq_apply, twoSidedLogWordSeq_apply,
    ← Real.log_mul hm.ne' hn.ne']
  exact Real.log_le_log hmn (by exact_mod_cast ncard_twoSidedWordSet_add_le hZ_inv m n)

/-- Fekete convergence of $\frac{1}{n} \log(\# \mathcal{W}_n(Z))$ to its infimum over $n \ge 1$ for
any nonempty forward-shift-invariant $Z \subseteq A^{\mathbb{Z}}$ over a finite alphabet. -/
theorem tendsto_twoSidedLogWordSeq_div {A : Type*} [Finite A] [TopologicalSpace A]
    {Z : Set (ℤ → A)} (hZ_ne : Z.Nonempty) (hZ_inv : MapsTo ⇑(twoSidedShift A) Z Z) :
    Tendsto (fun n : ℕ ↦ twoSidedLogWordSeq Z n / (n : ℝ)) atTop
      (𝓝 (sInf ((fun n : ℕ ↦ twoSidedLogWordSeq Z n / (n : ℝ)) '' Set.Ici 1))) := by
  have hlim := (subadditive_twoSidedLogWordSeq hZ_ne hZ_inv).tendsto_lim
    ⟨0, by
      rintro _ ⟨n, rfl⟩
      exact _root_.div_nonneg
        (Real.log_nonneg (Nat.one_le_cast.mpr (one_le_ncard_twoSidedWordSet hZ_ne n)))
        (Nat.cast_nonneg n)⟩
  rwa [Subadditive.lim] at hlim

/-- For any nonempty bi-invariant subset $Z \subseteq A^{\mathbb{Z}}$ ($\sigma(Z) = Z$) over a
finite discrete alphabet, `coverEntropy ⇑(twoSidedShift A) Z` equals
$\inf_{n \ge 1} \frac{1}{n} \log(\# \mathcal{W}_n(Z))$. -/
theorem coverEntropy_twoSidedShift_eq_sInf {A : Type*} [Finite A] [UniformSpace A]
    [DiscreteUniformity A] {Z : Set (ℤ → A)} (hZ_ne : Z.Nonempty)
    (hZ_inv : ⇑(twoSidedShift A) '' Z = Z) :
    coverEntropy ⇑(twoSidedShift A) Z =
      ((sInf ((fun n : ℕ ↦ twoSidedLogWordSeq Z n / (n : ℝ)) '' Set.Ici 1) : ℝ) : EReal) := by
  have hmaps : MapsTo ⇑(twoSidedShift A) Z Z := fun z hz ↦ hZ_inv ▸ mem_image_of_mem _ hz
  rw [coverEntropy_twoSidedShift_eq_expGrowthSup hZ_inv]
  have htend := EReal.tendsto_coe.mpr (tendsto_twoSidedLogWordSeq_div hZ_ne hmaps)
  have hev : ∀ᶠ n : ℕ in atTop,
      ENNReal.log ((twoSidedWordSet Z n).ncard : ℝ≥0∞) / (n : EReal) =
        ((twoSidedLogWordSeq Z n / (n : ℝ) : ℝ) : EReal) :=
    (eventually_ge_atTop 1).mono fun n _ ↦ by
      rw [← ENNReal.ofReal_natCast,
        ENNReal.log_ofReal_of_pos (Nat.cast_pos.mpr (one_le_ncard_twoSidedWordSet hZ_ne n)),
        EReal.coe_div, EReal.coe_natCast, twoSidedLogWordSeq_apply]
  exact (htend.congr' (hev.mono fun _ hn ↦ hn.symm)).limsup_eq

end TwoSidedFekete

section SubshiftEntropyBridge

/-- Every bundled two-sided subshift $X : \mathrm{Subshift}\,A\,\mathbb{Z}$ is bi-invariant under
`Dynamics.twoSidedShift A`. -/
theorem twoSidedShift_image_subshift {A : Type*} [TopologicalSpace A] (X : Subshift A ℤ) :
    ⇑(twoSidedShift A) '' (X : Set (ℤ → A)) = (X : Set (ℤ → A)) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [coe_twoSidedShift_eq_fullShift]
    exact X.mapsTo 1 hx
  · intro hy
    refine ⟨shift (-1 : ℤ) y, X.mapsTo (-1) hy, ?_⟩
    funext k
    simp [twoSidedShift_apply]

/-- For any two-sided subshift $X : \mathrm{Subshift}\,A\,\mathbb{Z}$ and word length
$n \in \mathbb{N}$, $\# \mathcal{W}_n(X)$ coincides with the factor complexity
`X.biComplexity n`. -/
@[simp]
theorem ncard_twoSidedWordSet_subshift {A : Type*} [TopologicalSpace A] (X : Subshift A ℤ)
    (n : ℕ) : (twoSidedWordSet (X : Set (ℤ → A)) n).ncard = X.biComplexity n := by
  rw [Subshift.biComplexity_def, ← Set.ncard_image_of_injective _ List.ofFn_injective]
  congr 1
  ext u
  simp only [mem_image, mem_twoSidedWordSet_iff, Subshift.mem_biLanguageOfLength_iff_zero]
  constructor
  · rintro ⟨w, ⟨x, hx, hxw⟩, rfl⟩
    refine ⟨x, hx, List.ext_getElem (by simp) fun k hk _ ↦ ?_⟩
    have hkn : k < n := by simpa [InfiniteWord.length_biSlice] using hk
    simpa [InfiniteWord.getElem_biSlice] using hxw ⟨k, hkn⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun k ↦ x (k : ℕ), ⟨x, hx, fun _ ↦ rfl⟩,
      List.ext_getElem (by simp) fun k hk _ ↦ ?_⟩
    simp [InfiniteWord.getElem_biSlice]

/-- Exact factor-complexity entropy formula for bundled two-sided subshifts over a finite discrete
alphabet. -/
theorem coverEntropy_twoSidedShift_subshift {A : Type*} [Finite A] [UniformSpace A]
    [DiscreteUniformity A] (X : Subshift A ℤ) :
    coverEntropy ⇑(twoSidedShift A) (X : Set (ℤ → A)) =
      ExpGrowth.expGrowthSup fun n ↦ (X.biComplexity n : ℝ≥0∞) := by
  rw [coverEntropy_twoSidedShift_eq_expGrowthSup (twoSidedShift_image_subshift X)]
  simp only [ncard_twoSidedWordSet_subshift]

/-- If a nonempty two-sided subshift $X$ over a finite discrete alphabet satisfies
$\frac{\log p_X(m_k)}{m_k} \to 0$ along a sequence $m_k \to \infty$, then
`coverEntropy ⇑(twoSidedShift A) X = 0`. -/
theorem coverEntropy_twoSidedShift_subshift_eq_zero_of_subseq {A : Type*} [Finite A]
    [UniformSpace A] [DiscreteUniformity A] {X : Subshift A ℤ}
    (hX : (X : Set (ℤ → A)).Nonempty) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hlim : Tendsto (fun k : ℕ ↦ Real.log (X.biComplexity (m k) : ℝ) / (m k : ℝ)) atTop (𝓝 0)) :
    coverEntropy ⇑(twoSidedShift A) (X : Set (ℤ → A)) = 0 := by
  have himg := twoSidedShift_image_subshift X
  have hmaps : MapsTo ⇑(twoSidedShift A) (X : Set (ℤ → A)) (X : Set (ℤ → A)) :=
    fun z hz ↦ himg ▸ mem_image_of_mem _ hz
  have hsub : Tendsto (fun k : ℕ ↦ twoSidedLogWordSeq (X : Set (ℤ → A)) (m k) / (m k : ℝ)) atTop
      (𝓝 (sInf ((fun n : ℕ ↦ twoSidedLogWordSeq (X : Set (ℤ → A)) n / (n : ℝ)) '' Set.Ici 1))) :=
    (tendsto_twoSidedLogWordSeq_div hX hmaps).comp hm
  have hcongr : (fun k : ℕ ↦ twoSidedLogWordSeq (X : Set (ℤ → A)) (m k) / (m k : ℝ)) =
      fun k : ℕ ↦ Real.log (X.biComplexity (m k) : ℝ) / (m k : ℝ) := by
    funext k
    rw [twoSidedLogWordSeq_apply, ncard_twoSidedWordSet_subshift]
  rw [hcongr] at hsub
  have hsInf_zero :
      sInf ((fun n : ℕ ↦ twoSidedLogWordSeq (X : Set (ℤ → A)) n / (n : ℝ)) '' Set.Ici 1) = 0 :=
    tendsto_nhds_unique hsub hlim
  rw [coverEntropy_twoSidedShift_eq_sInf hX himg, hsInf_zero, EReal.coe_zero]

end SubshiftEntropyBridge

section MinimalityAndMetricBridge

/-- **Gottschalk's Forward-vs-Two-Sided Minimality Equivalence**: for a homeomorphism
$T : Y \simeq_t Y$ of a compact topological space $Y$, `Set.univ` is a forward-minimal subset under
$T$ (`Dynamics.IsMinimalSubset ⇑T Set.univ`) if and only if $Y$ is nonempty and $T$ is minimal as a
$\mathbb{Z}$-flow (`T.IsMinimal`). -/
theorem isMinimalSubset_univ_iff_nonempty_and_isMinimal {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] (T : Y ≃ₜ Y) :
    IsMinimalSubset ⇑T (Set.univ : Set Y) ↔ Nonempty Y ∧ T.IsMinimal := by
  constructor
  · intro h
    obtain ⟨hne, hdense⟩ := (isMinimalSubset_univ_iff T.continuous).mp h
    refine ⟨hne, Homeomorph.isMinimal_iff_forall_dense_orbit.mpr fun y ↦ (hdense y).mono ?_⟩
    rintro _ ⟨n, rfl⟩
    exact ⟨(n : ℤ), homeomorph_zpow_natCast_eq_iterate T n y⟩
  · rintro ⟨hne, hmin⟩
    refine ⟨univ_nonempty, isClosed_univ, mapsTo_univ _ _, fun K _ hKne hKcl hKinv ↦ ?_⟩
    obtain ⟨M, hMK, hM⟩ :=
      exists_isMinimalSubset_of_isCompact_isClosed hKcl.isCompact hKcl hKne hKinv
    have hMimg : ⇑T '' M = M :=
      hM.eq_of_subset (image_subset_iff.mpr hM.mapsTo) (hM.nonempty.image _)
        (T.isClosed_image.mpr hM.isClosed)
        (by rintro _ ⟨x, hx, rfl⟩; exact ⟨T x, hM.mapsTo hx, rfl⟩)
    have hMsym : MapsTo ⇑T.symm M M := fun y hy ↦ by
      rw [← hMimg] at hy
      rcases hy with ⟨x, hx, rfl⟩
      simpa using hx
    have hMzpow : ∀ (n : ℤ), ∀ x ∈ M, (T ^ n) x ∈ M := fun n ↦ by
      induction n using Int.induction_on with
      | zero => intro x hx; simpa using hx
      | succ k ih =>
        intro x hx
        rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Homeomorph.mul_apply]
        exact hM.mapsTo (ih x hx)
      | pred k ih =>
        intro x hx
        rw [sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), zpow_add, zpow_neg_one, Homeomorph.mul_apply]
        exact hMsym (ih x hx)
    obtain ⟨x₀, hx₀⟩ := hM.nonempty
    have horb : Set.range (fun n : ℤ ↦ (T ^ n) x₀) ⊆ M := by
      rintro _ ⟨n, rfl⟩
      exact hMzpow n x₀ hx₀
    have huniv : Set.univ ⊆ K := by
      rw [← Homeomorph.isMinimal_iff_forall_closure_orbit_eq_univ.mp hmin x₀]
      exact (closure_minimal horb hM.isClosed).trans hMK
    exact Subset.antisymm (subset_univ K) huniv

/-- Induced combinatorial metric space on a two-sided subshift
$X : \mathrm{Subshift}\,A\,\mathbb{Z}$ over a discrete alphabet $A$, restricted from
`Dynamics.twoSidedShiftMetricSpace A`. -/
@[instance_reducible]
noncomputable def subshiftMetricSpace {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (X : Subshift A ℤ) : MetricSpace X :=
  let _ : MetricSpace (ℤ → A) := twoSidedShiftMetricSpace A
  Subtype.metricSpace

/-- The topology underlying `Dynamics.subshiftMetricSpace X` is definitionally the subtype product
topology `instTopologicalSpaceSubtype`. -/
theorem subshiftMetricSpace_toTopologicalSpace_eq {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] (X : Subshift A ℤ) :
    (subshiftMetricSpace X).toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype := rfl

/-- Over a finite discrete-uniformity alphabet $A$, the metric uniformity of
`Dynamics.subshiftMetricSpace X` coincides with the subtype product uniformity
`instUniformSpaceSubtype`. -/
theorem subshiftMetricSpace_toUniformSpace_eq {A : Type*} [Finite A] [UniformSpace A]
    [DiscreteUniformity A] (X : Subshift A ℤ) :
    (subshiftMetricSpace X).toUniformSpace = instUniformSpaceSubtype :=
  unique_uniformity_of_compact (t := instTopologicalSpaceSubtype) rfl rfl

/-- Over a finite discrete-uniformity alphabet $A$, the Bowen–Dinaburg topological entropy of
`Dynamics.subshiftShiftHomeomorph X` on `Set.univ` with respect to `Dynamics.subshiftMetricSpace X`
equals `coverEntropy ⇑(twoSidedShift A) (X : Set (ℤ → A))`. -/
theorem coverEntropy_subshiftShiftHomeomorph {A : Type*} [Finite A] [UniformSpace A]
    [DiscreteUniformity A] (X : Subshift A ℤ) :
    @coverEntropy X (subshiftMetricSpace X).toUniformSpace ⇑(subshiftShiftHomeomorph X) Set.univ =
      coverEntropy ⇑(twoSidedShift A) (X : Set (ℤ → A)) := by
  rw [subshiftMetricSpace_toUniformSpace_eq X]
  have himg := twoSidedShift_image_subshift X
  have hmaps : MapsTo ⇑(twoSidedShift A) (X : Set (ℤ → A)) (X : Set (ℤ → A)) :=
    fun z hz ↦ himg ▸ mem_image_of_mem _ hz
  have hfun : ⇑(subshiftShiftHomeomorph X) =
      hmaps.restrict ⇑(twoSidedShift A) (X : Set (ℤ → A)) (X : Set (ℤ → A)) := by
    ext x : 1
    apply Subtype.ext
    rw [subshiftShiftHomeomorph_apply, Subshift.coe_restrictShift,
      ← coe_twoSidedShift_eq_fullShift]
    rfl
  rw [hfun]
  exact coverEntropy_restrict hmaps

/-- Over a finite discrete-uniformity alphabet $A$, the full-shift entropy on `ℤ → A` with respect
to `Dynamics.twoSidedShiftMetricSpace A` equals $\log(\# A)$. -/
theorem coverEntropy_twoSidedShiftMetricSpace_univ (A : Type*) [Fintype A] [UniformSpace A]
    [DiscreteUniformity A] :
    @coverEntropy (ℤ → A) (twoSidedShiftMetricSpace A).toUniformSpace ⇑(twoSidedShift A)
      Set.univ = ENNReal.log (Fintype.card A) := by
  have hu : (twoSidedShiftMetricSpace A).toUniformSpace = Pi.uniformSpace (fun _ : ℤ ↦ A) :=
    unique_uniformity_of_compact (t := Pi.topologicalSpace) rfl rfl
  rw [hu]
  exact coverEntropy_twoSidedShift_univ A

end MinimalityAndMetricBridge

end Dynamics

/-! ### 2. Cesàro Mean of Squarefree Indicators -/

namespace ArithmeticFunction

section SquarefreeMoebiusCesaro

open scoped Moebius

/-- Square-divisor Möbius identity: for every integer $n \ge 1$,
$\mu(n)^2 = \sum_{1 \le d \le n,\; d^2 \mid n} \mu(d)$. -/
theorem moebius_sq_eq_sum_div_sq {n : ℕ} (hn : 1 ≤ n) :
    (ArithmeticFunction.moebius n : ℤ) ^ 2 =
      ∑ d ∈ (Finset.Icc 1 n).filter (fun d ↦ d ^ 2 ∣ n), ArithmeticFunction.moebius d := by
  obtain ⟨b, a, hb_pos, ha_pos, hba, hb_sqf⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hset : (Finset.Icc 1 n).filter (fun d ↦ d ^ 2 ∣ n) = a.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd1, _⟩, hd2⟩
      refine ⟨?_, ha_pos.ne'⟩
      rw [← hba] at hd2
      have hg_pos : 0 < d.gcd a := Nat.gcd_pos_of_pos_right d ha_pos
      obtain ⟨g, d', a', hg_pos', hcop, hd_eq, ha_eq⟩ := Nat.exists_coprime' hg_pos
      have hdvd_mul : g ^ 2 * d' ^ 2 ∣ g ^ 2 * (a' ^ 2 * b) := by
        have h1 : g ^ 2 * d' ^ 2 = d ^ 2 := by rw [hd_eq]; ring
        have h2 : g ^ 2 * (a' ^ 2 * b) = a ^ 2 * b := by rw [ha_eq]; ring
        rwa [h1, h2]
      have hd'_mul : d' ^ 2 ∣ a' ^ 2 * b :=
        Nat.dvd_of_mul_dvd_mul_left (pow_pos hg_pos' 2) hdvd_mul
      have hd'_b : d' ^ 2 ∣ b := (Nat.Coprime.pow 2 2 hcop).dvd_of_dvd_mul_left hd'_mul
      have hd'_one : d' = 1 := Nat.isUnit_iff.mp (hb_sqf d' (by simpa [sq] using hd'_b))
      rw [hd_eq, hd'_one, one_mul]
      exact ha_eq ▸ ⟨a', mul_comm a' g⟩
    · rintro ⟨hda, _⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hda ha_pos
      have hd2_a2 : d ^ 2 ∣ a ^ 2 := pow_dvd_pow_of_dvd hda 2
      have hd2_n : d ^ 2 ∣ n := hba ▸ dvd_mul_of_dvd_left hd2_a2 b
      refine ⟨⟨hd_pos, ?_⟩, hd2_n⟩
      calc d ≤ d ^ 2 := Nat.le_self_pow two_ne_zero d
        _ ≤ n := Nat.le_of_dvd hn hd2_n
  rw [hset]
  have hsum : (∑ d ∈ a.divisors, ArithmeticFunction.moebius d) = if a = 1 then 1 else 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℤ ↦ f a) moebius_mul_coe_zeta
    rwa [coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [hsum]
  by_cases ha1 : a = 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha1 h]
    have hn_eq : n = b := by rw [← hba, ha1, one_pow, one_mul]
    have habs : |ArithmeticFunction.moebius n| = 1 :=
      hn_eq ▸ abs_moebius_eq_one_of_squarefree hb_sqf
    rw [← sq_abs, habs, one_pow]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha1]
    have hnot_sqf : ¬ Squarefree n := by
      intro hnsqf
      apply ha1
      exact Nat.isUnit_iff.mp (hnsqf a (hba ▸ ⟨b, by ring⟩))
    rw [moebius_eq_zero_of_not_squarefree hnot_sqf, zero_pow two_ne_zero]

/-- Asymptotic density of squarefree integers:
$\lim_{N \to \infty} \frac{1}{N} \sum_{n=1}^N \mu(n)^2 = \frac{6}{\pi^2}$. -/
theorem tendsto_sum_moebius_sq_div :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℝ) ^ 2)) / (N : ℝ))
      atTop (𝓝 (6 / Real.pi ^ 2)) := by
  have hswap : ∀ N : ℕ,
      (∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℝ) ^ 2)) =
        ∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
          (ArithmeticFunction.moebius d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) := fun N ↦ by
    have h1 : (∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℝ) ^ 2)) =
        ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ (Finset.Icc 1 n).filter (fun d ↦ d ^ 2 ∣ n),
          (ArithmeticFunction.moebius d : ℝ) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hz := congrArg (Int.cast : ℤ → ℝ) (moebius_sq_eq_sum_div_sq (Finset.mem_Icc.mp hn).1)
      simpa using hz
    rw [h1, Finset.sum_sigma']
    have hrhs : (∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
          (ArithmeticFunction.moebius d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ)) =
        ∑ p ∈ (Finset.Icc 1 (Nat.sqrt N)).sigma (fun d ↦ Finset.Icc 1 (N / d ^ 2)),
          (ArithmeticFunction.moebius p.1 : ℝ) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp [mul_comm]
    rw [hrhs]
    refine Finset.sum_bij
      (fun p _ ↦ ⟨p.2, p.1 / p.2 ^ 2⟩)
      (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      (fun q hq ↦ ?_)
      (fun _ _ ↦ rfl)
    · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      rcases hp with ⟨⟨hn1, hnN⟩, ⟨hd1, _⟩, hd2⟩
      have hd2_pos : 0 < p.2 ^ 2 := pow_pos hd1 2
      have hd2_le : p.2 ^ 2 ≤ N := (Nat.le_of_dvd hn1 hd2).trans hnN
      have hm_pos : 0 < p.1 / p.2 ^ 2 := Nat.div_pos (Nat.le_of_dvd hn1 hd2) hd2_pos
      exact ⟨⟨hd1, Nat.le_sqrt.mpr (by simpa [sq] using hd2_le)⟩, hm_pos,
        Nat.div_le_div_right hnN⟩
    · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hp₁ hp₂
      have hd : p₁.2 = p₂.2 := congrArg Sigma.fst heq
      have hm : p₁.1 / p₁.2 ^ 2 = p₂.1 / p₂.2 ^ 2 := by simpa [hd] using (Sigma.ext_iff.mp heq).2
      have hn : p₁.1 = p₂.1 := by
        rw [← Nat.div_mul_cancel hp₁.2.2, ← Nat.div_mul_cancel hp₂.2.2, hm, hd]
      exact Sigma.ext hn (heq_of_eq hd)
    · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
      rcases hq with ⟨⟨hd1, hdsqrt⟩, hm1, hmdiv⟩
      have hd2_pos : 0 < q.1 ^ 2 := pow_pos hd1 2
      have hmul_le : q.2 * q.1 ^ 2 ≤ N :=
        (Nat.mul_le_mul_right (q.1 ^ 2) hmdiv).trans (Nat.div_mul_le_self N (q.1 ^ 2))
      have hmul_pos : 1 ≤ q.2 * q.1 ^ 2 := Nat.mul_pos hm1 hd2_pos
      refine ⟨⟨q.2 * q.1 ^ 2, q.1⟩, ⟨⟨hmul_pos, hmul_le⟩, ⟨hd1, ?_⟩, dvd_mul_left _ _⟩, ?_⟩
      · calc q.1 ≤ q.1 ^ 2 := Nat.le_self_pow two_ne_zero q.1
          _ ≤ q.2 * q.1 ^ 2 := Nat.le_mul_of_pos_left _ hm1
      · exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel q.2 hd2_pos))
  let mainTerm : ℕ → ℝ := fun N ↦
    ∑ d ∈ Finset.Icc 1 (Nat.sqrt N), (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2
  have hsqrt_atTop : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b * b, fun n hn ↦ Nat.le_sqrt.mpr hn⟩
  have hmain : Tendsto mainTerm atTop (𝓝 (6 / Real.pi ^ 2)) := by
    have hrange : ∀ M : ℕ,
        (∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) =
          ∑ d ∈ Finset.range (M + 1), (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 := fun M ↦ by
      have hset : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert (by simp)]
      simp
    have hcomp : mainTerm = (fun K : ℕ ↦
        ∑ d ∈ Finset.range K, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) ∘
          fun N : ℕ ↦ Nat.sqrt N + 1 := by
      funext N; exact hrange (Nat.sqrt N)
    rw [hcomp]
    exact hasSum_moebius_div_sq.tendsto_sum_nat.comp
      (tendsto_atTop_atTop.mpr fun b ↦
        ⟨b * b, fun n hn ↦ (Nat.le_sqrt.mpr hn).trans (Nat.le_add_right _ 1)⟩)
  have herr_bound : ∀ᶠ N : ℕ in atTop,
      ‖(∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℝ) ^ 2)) / (N : ℝ) - mainTerm N‖ ≤
        ((Nat.sqrt N : ℝ))⁻¹ := by
    refine (eventually_ge_atTop 1).mono fun N hN ↦ ?_
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsqrt_pos : 1 ≤ Nat.sqrt N := Nat.sqrt_pos.mpr hN
    have hsqrt_cast_pos : (0 : ℝ) < (Nat.sqrt N : ℝ) := Nat.cast_pos.mpr hsqrt_pos
    rw [Real.norm_eq_abs, hswap N, Finset.sum_div]
    have hdiff : (∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
          (ArithmeticFunction.moebius d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) / (N : ℝ)) - mainTerm N =
        ∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
          (ArithmeticFunction.moebius d : ℝ) *
            (((N / d ^ 2 : ℕ) : ℝ) / (N : ℝ) - 1 / (d : ℝ) ^ 2) := by
      dsimp only [mainTerm]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      ring
    rw [hdiff]
    calc |∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
            (ArithmeticFunction.moebius d : ℝ) *
              (((N / d ^ 2 : ℕ) : ℝ) / (N : ℝ) - 1 / (d : ℝ) ^ 2)|
        ≤ ∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
            |(ArithmeticFunction.moebius d : ℝ) *
              (((N / d ^ 2 : ℕ) : ℝ) / (N : ℝ) - 1 / (d : ℝ) ^ 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Finset.Icc 1 (Nat.sqrt N), (1 / (N : ℝ)) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          rw [_root_.abs_mul]
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
          have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
            exact_mod_cast abs_moebius_le_one (n := d)
          have hlow : ((N / d ^ 2 : ℕ) : ℝ) * (d : ℝ) ^ 2 ≤ (N : ℝ) := by
            exact_mod_cast Nat.div_mul_le_self N (d ^ 2)
          have hhigh : (N : ℝ) < (((N / d ^ 2 : ℕ) : ℝ) + 1) * (d : ℝ) ^ 2 := by
            have hlt : N < (N / d ^ 2 + 1) * d ^ 2 := by
              have := Nat.lt_div_mul_add (a := N) (b := d ^ 2) (pow_pos hd1 2)
              linarith [Nat.add_one_mul (N / d ^ 2) (d ^ 2)]
            exact_mod_cast hlt
          have hdisc : |((N / d ^ 2 : ℕ) : ℝ) / (N : ℝ) - 1 / (d : ℝ) ^ 2| ≤ 1 / (N : ℝ) := by
            rw [abs_le]
            constructor
            · have h1 : 1 / (d : ℝ) ^ 2 ≤ (((N / d ^ 2 : ℕ) : ℝ) + 1) / (N : ℝ) := by
                rw [div_le_div_iff₀ hd2_pos hN_pos]
                nlinarith
              rw [add_div] at h1
              linarith
            · have hle : ((N / d ^ 2 : ℕ) : ℝ) / (N : ℝ) ≤ 1 / (d : ℝ) ^ 2 := by
                rw [div_le_div_iff₀ hN_pos hd2_pos]
                linarith
              linarith [div_pos zero_lt_one hN_pos]
          calc |(ArithmeticFunction.moebius d : ℝ)| *
                |((N / d ^ 2 : ℕ) : ℝ) / (N : ℝ) - 1 / (d : ℝ) ^ 2|
              ≤ 1 * (1 / (N : ℝ)) := mul_le_mul hmu hdisc (abs_nonneg _) zero_le_one
            _ = 1 / (N : ℝ) := one_mul _
      _ = (Nat.sqrt N : ℝ) / (N : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ (Nat.sqrt N : ℝ) / ((Nat.sqrt N : ℝ) * (Nat.sqrt N : ℝ)) := by
          refine div_le_div_of_nonneg_left hsqrt_cast_pos.le (mul_pos hsqrt_cast_pos hsqrt_cast_pos)
            ?_
          exact_mod_cast Nat.sqrt_le N
      _ = ((Nat.sqrt N : ℝ))⁻¹ := by
          field_simp [hsqrt_cast_pos.ne']
  have herr_zero :
      Tendsto (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℝ) ^ 2)) / (N : ℝ) - mainTerm N)
        atTop (𝓝 0) :=
    squeeze_zero_norm' herr_bound
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hsqrt_atTop))
  simpa using herr_zero.add hmain

end SquarefreeMoebiusCesaro

end ArithmeticFunction

/-! ### 3. Canonical Open Sarnak Conjecture and Eisner's Polynomial Sarnak Conjecture -/

namespace Dynamics

section SarnakPredicates

/-- Sequential Möbius disjointness of a homeomorphism $T : X \simeq_t X$ along a time sequence
$p : \mathbb{N} \to \mathbb{N}$: for every $x \in X$ and every continuous observable
$f \in C(X, \mathbb{C})$, $\frac{1}{N} \sum_{n=1}^N \mu(n) f(T^{p(n)} x) \to 0$ as
$N \to \infty$. -/
def SatisfiesSeqSarnakDisjointness {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) (p : ℕ → ℕ) :
    Prop :=
  ∀ (x : X) (f : C(X, ℂ)),
    Tendsto (fun N : ℕ ↦
      (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ) * f ((T ^ (p n : ℤ)) x)) /
        (N : ℂ)) atTop (𝓝 0)

/-- Definitional unfolding of `Dynamics.SatisfiesSeqSarnakDisjointness`. -/
theorem satisfiesSeqSarnakDisjointness_def {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X)
    (p : ℕ → ℕ) :
    SatisfiesSeqSarnakDisjointness T p =
      ∀ (x : X) (f : C(X, ℂ)),
        Tendsto (fun N : ℕ ↦
          (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ) * f ((T ^ (p n : ℤ)) x)) /
            (N : ℂ)) atTop (𝓝 0) := rfl

/-- Characterization of `Dynamics.SatisfiesSeqSarnakDisjointness`. -/
@[simp, grind =]
theorem satisfiesSeqSarnakDisjointness_iff {X : Type*} [TopologicalSpace X] {T : X ≃ₜ X}
    {p : ℕ → ℕ} :
    SatisfiesSeqSarnakDisjointness T p ↔
      ∀ (x : X) (f : C(X, ℂ)),
        Tendsto (fun N : ℕ ↦
          (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ) * f ((T ^ (p n : ℤ)) x)) /
            (N : ℂ)) atTop (𝓝 0) := Iff.rfl

/-- Sarnak Möbius disjointness of a homeomorphism $T : X \simeq_t X$: for every $x \in X$ and
every $f \in C(X, \mathbb{C})$, $\frac{1}{N} \sum_{n=1}^N \mu(n) f(T^n x) \to 0$ as
$N \to \infty$. -/
def SatisfiesSarnakDisjointness {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) : Prop :=
  SatisfiesSeqSarnakDisjointness T id

/-- Definitional unfolding of `Dynamics.SatisfiesSarnakDisjointness`. -/
theorem satisfiesSarnakDisjointness_def {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) :
    SatisfiesSarnakDisjointness T = SatisfiesSeqSarnakDisjointness T id := rfl

/-- Characterization of `Dynamics.SatisfiesSarnakDisjointness`. -/
@[simp, grind =]
theorem satisfiesSarnakDisjointness_iff {X : Type*} [TopologicalSpace X] {T : X ≃ₜ X} :
    SatisfiesSarnakDisjointness T ↔
      ∀ (x : X) (f : C(X, ℂ)),
        Tendsto (fun N : ℕ ↦
          (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ) * f ((T ^ (n : ℤ)) x)) /
            (N : ℂ)) atTop (𝓝 0) := Iff.rfl

/-- Reformulation of `Dynamics.SatisfiesSarnakDisjointness` via forward iterates `(⇑T)^[n] x`. -/
theorem satisfiesSarnakDisjointness_iff_iterate {X : Type*} [TopologicalSpace X] {T : X ≃ₜ X} :
    SatisfiesSarnakDisjointness T ↔
      ∀ (x : X) (f : C(X, ℂ)),
        Tendsto (fun N : ℕ ↦
          (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ) * f ((⇑T)^[n] x)) /
            (N : ℂ)) atTop (𝓝 0) := by
  rw [satisfiesSarnakDisjointness_iff]
  simp_rw [homeomorph_zpow_natCast_eq_iterate]

/-- Equivalence between complex-observable and real-observable sequential Möbius disjointness. -/
theorem satisfiesSeqSarnakDisjointness_iff_real {X : Type*} [TopologicalSpace X] {T : X ≃ₜ X}
    {p : ℕ → ℕ} :
    SatisfiesSeqSarnakDisjointness T p ↔
      ∀ (x : X) (f : C(X, ℝ)),
        Tendsto (fun N : ℕ ↦
          (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ) * f ((T ^ (p n : ℤ)) x)) /
            (N : ℝ)) atTop (𝓝 0) := by
  constructor
  · intro h x f
    let fC : C(X, ℂ) := ⟨fun y ↦ (f y : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
    have hC := (Complex.continuous_re.continuousAt.tendsto).comp (h x fC)
    rw [Complex.zero_re] at hC
    refine hC.congr fun N ↦ ?_
    dsimp only [Function.comp_apply, fC, ContinuousMap.coe_mk]
    have hcast :
        (∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.moebius n : ℂ) * (f ((T ^ (p n : ℤ)) x) : ℂ)) / (N : ℂ) =
          (((∑ n ∈ Finset.Icc 1 N,
            (ArithmeticFunction.moebius n : ℝ) * f ((T ^ (p n : ℤ)) x)) / (N : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.ofReal_re]
  · intro h x f
    let fRe : C(X, ℝ) := ⟨fun y ↦ (f y).re, Complex.continuous_re.comp f.continuous⟩
    let fIm : C(X, ℝ) := ⟨fun y ↦ (f y).im, Complex.continuous_im.comp f.continuous⟩
    have hRe := Complex.continuous_ofReal.continuousAt.tendsto.comp (h x fRe)
    have hIm := Complex.continuous_ofReal.continuousAt.tendsto.comp (h x fIm)
    have hcomb := hRe.add (hIm.const_mul Complex.I)
    rw [Complex.ofReal_zero, mul_zero, add_zero] at hcomb
    refine hcomb.congr fun N ↦ ?_
    dsimp only [Function.comp_apply]
    push_cast
    rw [← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hfy : (fRe ((T ^ (p n : ℤ)) x) : ℂ) + Complex.I * (fIm ((T ^ (p n : ℤ)) x) : ℂ) =
        f ((T ^ (p n : ℤ)) x) := by
      dsimp [fRe, fIm]
      rw [mul_comm Complex.I, Complex.re_add_im]
    calc ((ArithmeticFunction.moebius n : ℂ) * (fRe ((T ^ (p n : ℤ)) x) : ℂ)) +
          Complex.I * ((ArithmeticFunction.moebius n : ℂ) * (fIm ((T ^ (p n : ℤ)) x) : ℂ))
        = (ArithmeticFunction.moebius n : ℂ) *
            ((fRe ((T ^ (p n : ℤ)) x) : ℂ) + Complex.I * (fIm ((T ^ (p n : ℤ)) x) : ℂ)) := by ring
      _ = (ArithmeticFunction.moebius n : ℂ) * f ((T ^ (p n : ℤ)) x) := by rw [hfy]

/-- Equivalence between complex-observable and real-observable linear Möbius disjointness. -/
theorem satisfiesSarnakDisjointness_iff_real {X : Type*} [TopologicalSpace X] {T : X ≃ₜ X} :
    SatisfiesSarnakDisjointness T ↔
      ∀ (x : X) (f : C(X, ℝ)),
        Tendsto (fun N : ℕ ↦
          (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ) * f ((T ^ (n : ℤ)) x)) /
            (N : ℝ)) atTop (𝓝 0) :=
  satisfiesSeqSarnakDisjointness_iff_real

/-- Factor descent of sequential Möbius disjointness along a continuous surjective semiconjugacy. -/
theorem SatisfiesSeqSarnakDisjointness.of_surjective_semiconj {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {T_X : X ≃ₜ X} {T_Y : Y ≃ₜ Y} {π : X → Y}
    {p : ℕ → ℕ} (hX : SatisfiesSeqSarnakDisjointness T_X p) (hπc : Continuous π)
    (hπs : Function.Surjective π) (hsemi : Function.Semiconj π T_X T_Y) :
    SatisfiesSeqSarnakDisjointness T_Y p := by
  intro y f
  obtain ⟨x, rfl⟩ := hπs y
  have hpull := hX x (f.comp ⟨π, hπc⟩)
  refine hpull.congr fun N ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 1
  exact congrArg f (Homeomorph.semiconj_zpow hsemi (p n : ℤ) x)

/-- Topological conjugacy invariance of `Dynamics.SatisfiesSeqSarnakDisjointness`. -/
theorem satisfiesSeqSarnakDisjointness_iff_of_homeomorph_semiconj {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {T_X : X ≃ₜ X} {T_Y : Y ≃ₜ Y} (e : X ≃ₜ Y)
    (hsemi : Function.Semiconj e T_X T_Y) {p : ℕ → ℕ} :
    SatisfiesSeqSarnakDisjointness T_X p ↔ SatisfiesSeqSarnakDisjointness T_Y p := by
  refine ⟨fun hX ↦ hX.of_surjective_semiconj e.continuous e.surjective hsemi, fun hY ↦ ?_⟩
  refine hY.of_surjective_semiconj e.symm.continuous e.symm.surjective fun y ↦ e.injective ?_
  rw [e.apply_symm_apply, hsemi, e.apply_symm_apply]

/-- Factor descent of Sarnak Möbius disjointness along a continuous surjective semiconjugacy. -/
theorem SatisfiesSarnakDisjointness.of_surjective_semiconj {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {T_X : X ≃ₜ X} {T_Y : Y ≃ₜ Y} {π : X → Y}
    (hX : SatisfiesSarnakDisjointness T_X) (hπc : Continuous π) (hπs : Function.Surjective π)
    (hsemi : Function.Semiconj π T_X T_Y) : SatisfiesSarnakDisjointness T_Y :=
  SatisfiesSeqSarnakDisjointness.of_surjective_semiconj hX hπc hπs hsemi

/-- Topological conjugacy invariance of `Dynamics.SatisfiesSarnakDisjointness`. -/
theorem satisfiesSarnakDisjointness_iff_of_homeomorph_semiconj {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {T_X : X ≃ₜ X} {T_Y : Y ≃ₜ Y} (e : X ≃ₜ Y)
    (hsemi : Function.Semiconj e T_X T_Y) :
    SatisfiesSarnakDisjointness T_X ↔ SatisfiesSarnakDisjointness T_Y :=
  satisfiesSeqSarnakDisjointness_iff_of_homeomorph_semiconj e hsemi

end SarnakPredicates

section SarnakConjectures

universe u

/-- **Universe-polymorphic Sarnak Conjecture** (Sarnak 2010; standard Lean axioms open `Prop`
  following the
`Mathlib` `RiemannHypothesis` pattern, `PaperLib/CONJECTURES.md`): every zero-topological-entropy
homeomorphism of a compact metric space in `Type u` satisfies Möbius disjointness. -/
def SarnakConjectureUniv : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X),
    coverEntropy ⇑T Set.univ = 0 → SatisfiesSarnakDisjointness T

/-- Definitional unfolding of `Dynamics.SarnakConjectureUniv`. -/
theorem sarnakConjectureUniv_def :
    SarnakConjectureUniv.{u} =
      ∀ (X : Type u) [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X),
        coverEntropy ⇑T Set.univ = 0 → SatisfiesSarnakDisjointness T := rfl

/-- Equivalence unfolding of `Dynamics.SarnakConjectureUniv`. -/
@[grind =]
theorem sarnakConjectureUniv_iff :
    SarnakConjectureUniv.{u} ↔
      ∀ (X : Type u) [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X),
        coverEntropy ⇑T Set.univ = 0 → SatisfiesSarnakDisjointness T := Iff.rfl

/-- **Sarnak's Möbius Disjointness Conjecture** (Sarnak 2010; canonical universe-`0` open `Prop`):
every zero-topological-entropy homeomorphism of a `Type`-level compact metric space satisfies
`Dynamics.SatisfiesSarnakDisjointness`. -/
def SarnakConjecture : Prop :=
  SarnakConjectureUniv.{0}

/-- Definitional unfolding of `Dynamics.SarnakConjecture`. -/
theorem sarnakConjecture_def :
    SarnakConjecture =
      ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X),
        coverEntropy ⇑T Set.univ = 0 → SatisfiesSarnakDisjointness T := rfl

/-- Equivalence unfolding of `Dynamics.SarnakConjecture`. -/
@[grind =]
theorem sarnakConjecture_iff :
    SarnakConjecture ↔
      ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X),
        coverEntropy ⇑T Set.univ = 0 → SatisfiesSarnakDisjointness T := Iff.rfl

/-- **Universe-polymorphic Polynomial Sarnak Conjecture** (Eisner 2015; standard Lean axioms `Prop`
  predicate
in `PaperLib/CONJECTURES.md`, refuted for $\deg P \ge 2$ and open for $\deg P = 1$): for every
minimal zero-topological-entropy homeomorphism $T : X \simeq_t X$ of a compact metric space
$X : \mathrm{Type}\,u$ and every polynomial $P \in \mathbb{N}[X]$, $T$ satisfies sequential Möbius
disjointness along $n \mapsto P(n)$. -/
def PolynomialSarnakConjectureUniv : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X),
    T.IsMinimal → coverEntropy ⇑T Set.univ = 0 →
      ∀ P : Polynomial ℕ, SatisfiesSeqSarnakDisjointness T (fun n ↦ P.eval n)

/-- Definitional unfolding of `Dynamics.PolynomialSarnakConjectureUniv`. -/
theorem polynomialSarnakConjectureUniv_def :
    PolynomialSarnakConjectureUniv.{u} =
      ∀ (X : Type u) [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X),
        T.IsMinimal → coverEntropy ⇑T Set.univ = 0 →
          ∀ P : Polynomial ℕ, SatisfiesSeqSarnakDisjointness T (fun n ↦ P.eval n) := rfl

/-- Equivalence unfolding of `Dynamics.PolynomialSarnakConjectureUniv`. -/
@[grind =]
theorem polynomialSarnakConjectureUniv_iff :
    PolynomialSarnakConjectureUniv.{u} ↔
      ∀ (X : Type u) [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X),
        T.IsMinimal → coverEntropy ⇑T Set.univ = 0 →
          ∀ P : Polynomial ℕ, SatisfiesSeqSarnakDisjointness T (fun n ↦ P.eval n) := Iff.rfl

/-- **Eisner's Polynomial Sarnak Conjecture** (Eisner 2015; canonical universe-`0` `Prop` predicate,
refuted for $\deg P \ge 2$ and open for $\deg P = 1$): every minimal zero-topological-entropy
homeomorphism of a `Type`-level compact metric space satisfies sequential Möbius disjointness along
every polynomial $P \in \mathbb{N}[X]$. -/
def PolynomialSarnakConjecture : Prop :=
  PolynomialSarnakConjectureUniv.{0}

/-- Definitional unfolding of `Dynamics.PolynomialSarnakConjecture`. -/
theorem polynomialSarnakConjecture_def :
    PolynomialSarnakConjecture =
      ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X),
        T.IsMinimal → coverEntropy ⇑T Set.univ = 0 →
          ∀ P : Polynomial ℕ, SatisfiesSeqSarnakDisjointness T (fun n ↦ P.eval n) := rfl

/-- Equivalence unfolding of `Dynamics.PolynomialSarnakConjecture`. -/
@[grind =]
theorem polynomialSarnakConjecture_iff :
    PolynomialSarnakConjecture ↔
      ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X),
        T.IsMinimal → coverEntropy ⇑T Set.univ = 0 →
          ∀ P : Polynomial ℕ, SatisfiesSeqSarnakDisjointness T (fun n ↦ P.eval n) := Iff.rfl

end SarnakConjectures

section ConditionalAndWitnesses

/-- On any nonempty topological space $X$, the identity homeomorphism `Homeomorph.refl X` satisfies
Sarnak Möbius disjointness if and only if the Prime Number Theorem Möbius average
$\frac{1}{N} \sum_{n=1}^N \mu(n) \to 0$ holds. -/
theorem satisfiesSarnakDisjointness_refl_iff {X : Type*} [TopologicalSpace X] [Nonempty X] :
    SatisfiesSarnakDisjointness (Homeomorph.refl X) ↔
      Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ)) / (N : ℝ))
        atTop (𝓝 0) := by
  rw [satisfiesSarnakDisjointness_iff_real]
  have hzpow : ∀ (n : ℤ) (x : X), ((Homeomorph.refl X ^ n) x) = x := fun n x ↦ by
    change ((1 : X ≃ₜ X) ^ n) x = x
    rw [one_zpow]
    rfl
  constructor
  · intro h
    obtain ⟨x₀⟩ := ‹Nonempty X›
    simpa [hzpow] using h x₀ (ContinuousMap.const X (1 : ℝ))
  · intro h x f
    have hmul := h.const_mul (f x)
    rw [mul_zero] at hmul
    refine hmul.congr fun N ↦ ?_
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hzpow, mul_comm]

/-- Standard Lean axioms conditional recovery of $\frac{1}{N} \sum_{n=1}^N \mu(n) \to 0$ from
`Dynamics.SarnakConjecture`, obtained by testing `Homeomorph.refl` on
$[0, 1] \subseteq \mathbb{R}$. -/
theorem tendsto_sum_moebius_div_of_sarnakConjecture (h : SarnakConjecture) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ)) / (N : ℝ))
      atTop (𝓝 0) := by
  let I : Type := Set.Icc (0 : ℝ) 1
  have : Nonempty I := ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩⟩
  have hent : coverEntropy ⇑(Homeomorph.refl I) (Set.univ : Set I) = 0 :=
    coverEntropy_iterate_zero_of_totallyBounded (id : I → I) univ_nonempty
      isCompact_univ.totallyBounded
  exact (satisfiesSarnakDisjointness_refl_iff (X := I)).mp
    (h I (Homeomorph.refl I) hent)

/-- Standard Lean axioms conditional implication: `Dynamics.PolynomialSarnakConjecture` implies
  linear Sarnak
disjointness for every minimal zero-topological-entropy homeomorphism of a compact metric space (by
evaluating at $P = X$). -/
theorem satisfiesSarnakDisjointness_of_polynomialSarnakConjecture
    (h : PolynomialSarnakConjecture) (X : Type) [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X)
    (hmin : T.IsMinimal) (hent : coverEntropy ⇑T Set.univ = 0) :
    SatisfiesSarnakDisjointness T := by
  have hX := h X T hmin hent Polynomial.X
  simpa [satisfiesSarnakDisjointness_def, Polynomial.eval_X] using hX

/-- **Positive-Entropy Sharpness Witness**: on $\mathbb{Z} \to \mathrm{Fin}\,3$ (whose combinatorial
metric `Dynamics.twoSidedShiftMetricSpace (Fin 3)` induces the product topology and has positive
topological entropy $\log 3 > 0$), the two-sided full shift `Dynamics.twoSidedShift (Fin 3)` does
**not** satisfy `Dynamics.SatisfiesSarnakDisjointness`, because evaluating along the Möbius
configuration produces $\frac{1}{N} \sum_{n=1}^N \mu(n)^2 \to \frac{6}{\pi^2} > 0$. -/
theorem not_satisfiesSarnakDisjointness_twoSidedShift_fin_three :
    ¬ SatisfiesSarnakDisjointness (twoSidedShift (Fin 3)) := by
  rw [satisfiesSarnakDisjointness_iff_real]
  intro h
  let encode : ℤ → Fin 3 := fun m ↦ if m = -1 then 0 else if m = 1 then 2 else 1
  let decode : Fin 3 → ℝ := fun a ↦ (a.val : ℝ) - 1
  have hdec_enc : ∀ n : ℕ,
      decode (encode (ArithmeticFunction.moebius n)) = (ArithmeticFunction.moebius n : ℝ) := by
    intro n
    have habs : |ArithmeticFunction.moebius n| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
    rw [abs_le] at habs
    have hcases : ArithmeticFunction.moebius n = -1 ∨ ArithmeticFunction.moebius n = 0 ∨
        ArithmeticFunction.moebius n = 1 := by omega
    rcases hcases with hm | hm | hm
    · simp [encode, decode, hm]
    · simp [encode, decode, hm]
    · simp [encode, decode, hm]; norm_num
  let x : ℤ → Fin 3 := fun z ↦
    if 0 ≤ z then encode (ArithmeticFunction.moebius z.toNat) else 1
  let f : C(ℤ → Fin 3, ℝ) :=
    ⟨fun y ↦ decode (y 0),
      (continuous_of_discreteTopology (f := decode)).comp (continuous_apply 0)⟩
  have hzero := h x f
  have hsq : (fun N : ℕ ↦
      (∑ n ∈ Finset.Icc 1 N,
        (ArithmeticFunction.moebius n : ℝ) * f ((twoSidedShift (Fin 3) ^ (n : ℤ)) x)) / (N : ℝ)) =
      fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℝ) ^ 2)) / (N : ℝ) := by
    funext N
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hfx : f ((twoSidedShift (Fin 3) ^ (n : ℤ)) x) = (ArithmeticFunction.moebius n : ℝ) := by
      change decode (((twoSidedShift (Fin 3) ^ (n : ℤ)) x) 0) = _
      rw [twoSidedShift_zpow_apply, zero_add]
      dsimp only [x]
      rw [ite_eq_left_iff.mpr fun hneg ↦ absurd (Int.natCast_nonneg n) hneg,
        Int.toNat_natCast, hdec_enc n]
    rw [hfx, sq]
  rw [hsq] at hzero
  have heq : (6 / Real.pi ^ 2 : ℝ) = 0 :=
    tendsto_nhds_unique ArithmeticFunction.tendsto_sum_moebius_sq_div hzero
  have hpos : (0 : ℝ) < 6 / Real.pi ^ 2 := by positivity [Real.pi_pos]
  linarith

end ConditionalAndWitnesses

end Dynamics
