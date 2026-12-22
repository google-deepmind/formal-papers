module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.VonNeumannAlgebra.Lattice

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Measurable Hilbert Bundles, Direct Integrals, and Type I Algebras

This module develops Dixmier measurable Hilbert bundles
(`MeasureTheory.IsFundamentalMeasurableSeq`), pointwise Gram–Schmidt measurability of inner products
and norms without fiber completeness, direct-integral $L^2$ inner-product spaces
(`MeasureTheory.DirectIntegralL2`) and bounded diagonal decomposable operators
(`MeasureTheory.decomposableOp`), and Murray–von Neumann Type I concrete von Neumann algebras
(`VonNeumannAlgebra.IsTypeI`), proving that commutative von Neumann algebras and the full
bounded-operator algebra $\mathcal{B}(H) = \top$ are Type I.

## Main declarations

- `MeasureTheory.IsFundamentalMeasurableSeq`, `MeasureTheory.IsMeasurableSection`,
  `MeasureTheory.IsFundamentalMeasurableSeq.isMeasurableSection_gramSchmidtNormed`,
  `MeasureTheory.gramSchmidtNormed_orthogonal`,
  `MeasureTheory.norm_gramSchmidtNormed_eq_zero_or_one`,
  `MeasureTheory.IsFundamentalMeasurableSeq.tendsto_sum_gramSchmidtNormed_inner`,
  `MeasureTheory.IsFundamentalMeasurableSeq.measurable_inner`,
  `MeasureTheory.IsFundamentalMeasurableSeq.measurable_norm`: Dixmier measurable Hilbert bundles,
  pointwise Gram–Schmidt measurability/Parseval convergence, and inner-product/norm measurability.
- `MeasureTheory.IsSquareIntegrableSection`, `MeasureTheory.DirectIntegralL2`,
  `MeasureTheory.IsBoundedMeasurableOpField`, `MeasureTheory.decomposableOp`,
  `MeasureTheory.norm_decomposableOp_le`: square-integrable sections, the direct-integral space
  $\int_X^\oplus H(x)\,d\nu(x)$, and bounded decomposable operator fields.
- `VonNeumannAlgebra.IsCentralProjection`, `VonNeumannAlgebra.ProjLe`,
  `VonNeumannAlgebra.projLe_iff_mul_left`, `VonNeumannAlgebra.IsAbelianProjection`,
  `VonNeumannAlgebra.IsTypeI`: central and abelian $*$-projections, projection dominance
  $p \preceq q \iff p q = p$, and Type I von Neumann algebras.
- `VonNeumannAlgebra.isTypeI_of_mul_comm`, `VonNeumannAlgebra.isTypeI_top`,
  `VonNeumannAlgebra.not_isAbelianProjection_one_fin_two`: Type I permanence for commutative von
  Neumann algebras and $\mathcal{B}(H) = \top$, together with non-abelianity of the identity
  projection on $\mathbb{C}^2$.

## References

* Fakhr-dine Nhari, Mohamed Rossafi, *Continuous relay fusion frame in Hilbert spaces*,
  arXiv:2212.14708 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped Topology InnerProductSpace ComplexConjugate

namespace MeasureTheory

universe u v

section MeasurableHilbertBundle

variable {X : Type u} [MeasurableSpace X] {H : X → Type v}
  [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]

/-- A sequence $e_n$ of sections of complex inner-product spaces $H(x)$ over $X$ is a **fundamental
measurable sequence** (Dixmier) when $\{e_n(x)\}_{n \in \mathbb{N}}$ has dense $\mathbb{C}$-span in
every fiber $H(x)$ and every pairwise inner product $x \mapsto \langle e_m(x), e_n(x) \rangle$ is
measurable. -/
def IsFundamentalMeasurableSeq (e : ℕ → ∀ x : X, H x) : Prop :=
  (∀ x : X, Dense (Submodule.span ℂ (Set.range fun n : ℕ ↦ e n x) : Set (H x))) ∧
    ∀ m n : ℕ, Measurable fun x : X ↦ ⟪e m x, e n x⟫_ℂ

/-- Definitional characterization of `IsFundamentalMeasurableSeq`. -/
lemma isFundamentalMeasurableSeq_def (e : ℕ → ∀ x : X, H x) :
    IsFundamentalMeasurableSeq e =
      ((∀ x : X, Dense (Submodule.span ℂ (Set.range fun n : ℕ ↦ e n x) : Set (H x))) ∧
        ∀ m n : ℕ, Measurable fun x : X ↦ ⟪e m x, e n x⟫_ℂ) := rfl

@[simp, grind =]
theorem isFundamentalMeasurableSeq_iff (e : ℕ → ∀ x : X, H x) :
    IsFundamentalMeasurableSeq e ↔
      (∀ x : X, Dense (Submodule.span ℂ (Set.range fun n : ℕ ↦ e n x) : Set (H x))) ∧
        ∀ m n : ℕ, Measurable fun x : X ↦ ⟪e m x, e n x⟫_ℂ := Iff.rfl

/-- A section $s : \prod_{x \in X} H(x)$ is **measurable** with respect to $e$ when
$x \mapsto \langle e_n(x), s(x) \rangle$ is measurable for every $n \in \mathbb{N}$. -/
def IsMeasurableSection (e : ℕ → ∀ x : X, H x) (s : ∀ x : X, H x) : Prop :=
  ∀ n : ℕ, Measurable fun x : X ↦ ⟪e n x, s x⟫_ℂ

/-- Definitional characterization of `IsMeasurableSection`. -/
lemma isMeasurableSection_def (e : ℕ → ∀ x : X, H x) (s : ∀ x : X, H x) :
    IsMeasurableSection e s = ∀ n : ℕ, Measurable fun x : X ↦ ⟪e n x, s x⟫_ℂ := rfl

@[simp, grind =]
theorem isMeasurableSection_iff (e : ℕ → ∀ x : X, H x) (s : ∀ x : X, H x) :
    IsMeasurableSection e s ↔ ∀ n : ℕ, Measurable fun x : X ↦ ⟪e n x, s x⟫_ℂ := Iff.rfl

/-- The identically zero section is $e$-measurable for every section sequence $e$. -/
theorem isMeasurableSection_zero (e : ℕ → ∀ x : X, H x) :
    IsMeasurableSection e (0 : ∀ x : X, H x) := fun _ ↦ by
  simpa only [Pi.zero_apply, inner_zero_right] using measurable_const

/-- Pointwise sum of two $e$-measurable sections is $e$-measurable. -/
theorem IsMeasurableSection.add {e : ℕ → ∀ x : X, H x} {s₁ s₂ : ∀ x : X, H x}
    (hs₁ : IsMeasurableSection e s₁) (hs₂ : IsMeasurableSection e s₂) :
    IsMeasurableSection e (s₁ + s₂) := fun n ↦ by
  simpa only [Pi.add_def, inner_add_right] using (hs₁ n).add (hs₂ n)

/-- Pointwise negation of an $e$-measurable section is $e$-measurable. -/
theorem IsMeasurableSection.neg {e : ℕ → ∀ x : X, H x} {s : ∀ x : X, H x}
    (hs : IsMeasurableSection e s) : IsMeasurableSection e (-s) := fun n ↦ by
  simpa only [Pi.neg_def, inner_neg_right] using (hs n).neg

/-- Pointwise difference of two $e$-measurable sections is $e$-measurable. -/
theorem IsMeasurableSection.sub {e : ℕ → ∀ x : X, H x} {s₁ s₂ : ∀ x : X, H x}
    (hs₁ : IsMeasurableSection e s₁) (hs₂ : IsMeasurableSection e s₂) :
    IsMeasurableSection e (s₁ - s₂) := fun n ↦ by
  simpa only [Pi.sub_def, inner_sub_right] using (hs₁ n).sub (hs₂ n)

/-- Pointwise multiplication of an $e$-measurable section by a measurable complex function is
$e$-measurable. -/
theorem IsMeasurableSection.smul {e : ℕ → ∀ x : X, H x} {φ : X → ℂ} {s : ∀ x : X, H x}
    (hφ : Measurable φ) (hs : IsMeasurableSection e s) :
    IsMeasurableSection e (fun x ↦ φ x • s x) := fun n ↦ by
  simpa only [Pi.mul_def, inner_smul_right] using hφ.mul (hs n)

/-- Every member $e_m$ of a fundamental measurable sequence $e$ is an $e$-measurable section. -/
theorem IsFundamentalMeasurableSeq.isMeasurableSection_apply {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (m : ℕ) : IsMeasurableSection e (e m) :=
  fun n ↦ he.2 n m

private lemma gramSchmidt_measurable_inner_right {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (n : ℕ) :
    ∀ ⦃s : ∀ x : X, H x⦄, IsMeasurableSection e s →
      Measurable fun x : X ↦ ⟪InnerProductSpace.gramSchmidt ℂ (fun k ↦ e k x) n, s x⟫_ℂ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hcoeff (i : ℕ) (hi : i < n) :
        Measurable fun x : X ↦
          ⟪InnerProductSpace.gramSchmidt ℂ (fun k ↦ e k x) i, e n x⟫_ℂ /
            (‖InnerProductSpace.gramSchmidt ℂ (fun k ↦ e k x) i‖ : ℂ) ^ 2 := by
      have hui : IsMeasurableSection e
          (fun x ↦ InnerProductSpace.gramSchmidt ℂ (fun k ↦ e k x) i) := fun m ↦ by
        simpa only [Function.comp_def, RCLike.star_def, inner_conj_symm] using
          continuous_star.measurable.comp (ih i hi (he.isMeasurableSection_apply m))
      have hden : Measurable fun x : X ↦
          (‖InnerProductSpace.gramSchmidt ℂ (fun k ↦ e k x) i‖ : ℂ) ^ 2 := by
        simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] using ih i hi hui
      exact (ih i hi (he.isMeasurableSection_apply n)).div hden
    intro s hs
    have hgs (x : X) :=
      eq_sub_of_add_eq (InnerProductSpace.gramSchmidt_def'' ℂ (fun k ↦ e k x) n).symm
    have hsum : Measurable fun x : X ↦ ∑ i ∈ Finset.Iio n,
        starRingEnd ℂ
          (⟪InnerProductSpace.gramSchmidt ℂ (fun k ↦ e k x) i, e n x⟫_ℂ /
            (‖InnerProductSpace.gramSchmidt ℂ (fun k ↦ e k x) i‖ : ℂ) ^ 2) *
          ⟪InnerProductSpace.gramSchmidt ℂ (fun k ↦ e k x) i, s x⟫_ℂ := by
      simpa only [Finset.sum_apply] using
        Finset.measurable_sum (Finset.Iio n) fun i hi ↦ by
          have hi' := Finset.mem_Iio.mp hi
          simpa only [Pi.mul_def, Function.comp_def, RCLike.star_def] using
            (continuous_star.measurable.comp (hcoeff i hi')).mul (ih i hi' hs)
    have hfun :
        (fun x : X ↦ ⟪InnerProductSpace.gramSchmidt ℂ (fun k ↦ e k x) n, s x⟫_ℂ) =
          ((fun x : X ↦ ⟪e n x, s x⟫_ℂ) - fun x : X ↦ ∑ i ∈ Finset.Iio n,
            starRingEnd ℂ
              (⟪InnerProductSpace.gramSchmidt ℂ (fun k ↦ e k x) i, e n x⟫_ℂ /
                (‖InnerProductSpace.gramSchmidt ℂ (fun k ↦ e k x) i‖ : ℂ) ^ 2) *
              ⟪InnerProductSpace.gramSchmidt ℂ (fun k ↦ e k x) i, s x⟫_ℂ) := by
      ext x; rw [Pi.sub_apply, hgs x, inner_sub_left, sum_inner]
      simp only [inner_smul_left, RCLike.ofReal_eq_complex_ofReal]
    rw [hfun]; exact (hs n).sub hsum

private lemma gramSchmidtNormed_measurable_inner_right {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (n : ℕ) {s : ∀ x : X, H x} (hs : IsMeasurableSection e s) :
    Measurable fun x : X ↦ ⟪InnerProductSpace.gramSchmidtNormed ℂ (fun k ↦ e k x) n, s x⟫_ℂ := by
  have hu : IsMeasurableSection e
      (fun x ↦ InnerProductSpace.gramSchmidt ℂ (fun k ↦ e k x) n) := fun m ↦ by
    simpa only [Function.comp_def, RCLike.star_def, inner_conj_symm] using
      continuous_star.measurable.comp
        (gramSchmidt_measurable_inner_right he n (he.isMeasurableSection_apply m))
  have hnorm : Measurable fun x : X ↦ ‖InnerProductSpace.gramSchmidt ℂ (fun k ↦ e k x) n‖ := by
    have hsq : (fun x : X ↦ ‖InnerProductSpace.gramSchmidt ℂ (fun k ↦ e k x) n‖) =
        fun x : X ↦ Real.sqrt ‖⟪InnerProductSpace.gramSchmidt ℂ (fun k ↦ e k x) n,
          InnerProductSpace.gramSchmidt ℂ (fun k ↦ e k x) n⟫_ℂ‖ := by
      ext x
      simp only [inner_self_eq_norm_sq_to_K, Algebra.algebraMap_eq_smul_one, norm_pow, norm_smul,
        Real.norm_of_nonneg (norm_nonneg _), norm_one, mul_one, Real.sqrt_sq (norm_nonneg _)]
    rw [hsq]
    exact Real.continuous_sqrt.measurable.comp (gramSchmidt_measurable_inner_right he n hu).norm
  have hfun :
      (fun x : X ↦ ⟪InnerProductSpace.gramSchmidtNormed ℂ (fun k ↦ e k x) n, s x⟫_ℂ) =
        ((fun x : X ↦ (‖InnerProductSpace.gramSchmidt ℂ (fun k ↦ e k x) n‖ : ℂ)⁻¹) *
          fun x : X ↦ ⟪InnerProductSpace.gramSchmidt ℂ (fun k ↦ e k x) n, s x⟫_ℂ) := by
    ext x
    simp only [Pi.mul_apply, InnerProductSpace.gramSchmidtNormed, inner_smul_left,
      RCLike.ofReal_eq_complex_ofReal, map_inv₀, Complex.conj_ofReal]
  rw [hfun]
  exact (Complex.continuous_ofReal.measurable.comp hnorm).inv.mul
    (gramSchmidt_measurable_inner_right he n hs)

private lemma tendsto_gramSchmidtNormed_partialSum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {f : ℕ → E}
    (hdense : Dense (Submodule.span ℂ (Set.range f) : Set E)) (v : E) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      ⟪InnerProductSpace.gramSchmidtNormed ℂ f k, v⟫_ℂ •
        InnerProductSpace.gramSchmidtNormed ℂ f k) atTop (𝓝 v) := by
  let w : ℕ → E := InnerProductSpace.gramSchmidtNormed ℂ f
  let P : ℕ → E := fun N ↦ ∑ k ∈ Finset.range N, ⟪w k, v⟫_ℂ • w k
  have horth_w {i j : ℕ} (hij : i ≠ j) : ⟪w i, w j⟫_ℂ = 0 := by
    simp only [w, InnerProductSpace.gramSchmidtNormed, inner_smul_left, inner_smul_right,
      InnerProductSpace.gramSchmidt_orthogonal ℂ f hij, mul_zero]
  have horth_res (N j : ℕ) (hj : j < N) : ⟪v - P N, w j⟫_ℂ = 0 := by
    by_cases hwj : w j = 0
    · simp [hwj]
    · have hself : ⟪w j, w j⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, InnerProductSpace.gramSchmidtNormed_unit_length' hwj,
          RCLike.ofReal_one, one_pow]
      rw [inner_sub_left, sum_inner]
      have hsum : (∑ k ∈ Finset.range N, ⟪⟪w k, v⟫_ℂ • w k, w j⟫_ℂ) = ⟪v, w j⟫_ℂ := by
        rw [Finset.sum_eq_single j]
        · rw [inner_smul_left, hself, mul_one, inner_conj_symm]
        · intro k _ hkj; rw [inner_smul_left, horth_w hkj, mul_zero]
        · intro hjmem; exact absurd (Finset.mem_range.mpr hj) hjmem
      rw [hsum, sub_self]
  have hP_mem (N : ℕ) : P N ∈ Submodule.span ℂ (w '' Set.Iio N) :=
    Submodule.sum_mem _ fun k hk ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, Finset.mem_range.mp hk, rfl⟩)
  have hspan_eq (N : ℕ) :
      Submodule.span ℂ (w '' Set.Iio N) = Submodule.span ℂ (f '' Set.Iio N) :=
    (InnerProductSpace.span_gramSchmidtNormed f (Set.Iio N)).trans
      (InnerProductSpace.span_gramSchmidt_Iio ℂ f N)
  have hbest (N : ℕ) {z : E} (hz : z ∈ Submodule.span ℂ (f '' Set.Iio N)) :
      ‖v - P N‖ ≤ ‖v - z‖ := by
    have hPz : P N - z ∈ Submodule.span ℂ (w '' Set.Iio N) :=
      Submodule.sub_mem _ (hP_mem N) (hspan_eq N ▸ hz)
    have horth_Pz : ⟪v - P N, P N - z⟫_ℂ = 0 := by
      refine Submodule.span_induction (p := fun y _ ↦ ⟪v - P N, y⟫_ℂ = 0) ?_ ?_ ?_ ?_ hPz
      · rintro _ ⟨j, hj, rfl⟩; exact horth_res N j hj
      · exact inner_zero_right _
      · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
      · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
    have hpyth : ‖v - z‖ ^ 2 = ‖v - P N‖ ^ 2 + ‖P N - z‖ ^ 2 := by
      rw [show v - z = (v - P N) + (P N - z) from (sub_add_sub_cancel v (P N) z).symm,
        sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_Pz]
    exact le_of_sq_le_sq (by linarith [sq_nonneg ‖P N - z‖]) (norm_nonneg _)
  have hrange_sub :
      Submodule.span ℂ (Set.range f) ≤ ⨆ N : ℕ, Submodule.span ℂ (f '' Set.Iio N) := by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
    exact Submodule.mem_iSup_of_mem (k + 1) (Submodule.subset_span ⟨k, Nat.lt_succ_self k, rfl⟩)
  have hdir : Directed (· ≤ ·) (fun N : ℕ ↦ Submodule.span ℂ (f '' Set.Iio N)) := fun i j ↦
    ⟨max i j, Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (le_max_left i j))),
      Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (le_max_right i j)))⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨z, hz_ball, hz_span⟩ := Metric.dense_iff.mp hdense v ε hε
  obtain ⟨N₀, hzN₀⟩ := (Submodule.mem_iSup_of_directed _ hdir).mp (hrange_sub hz_span)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hz_ball
  rw [dist_comm, dist_eq_norm]
  exact (hbest N (Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hN)) hzN₀)).trans_lt
    hz_ball

/-- Pointwise Gram–Schmidt orthogonalization of a fundamental measurable sequence $e$ produces
$e$-measurable sections $w_n(x) = \mathrm{gramSchmidtNormed}\,\mathbb{C}\,(e(\cdot)(x))\,n$. -/
theorem IsFundamentalMeasurableSeq.isMeasurableSection_gramSchmidtNormed
    {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e) (n : ℕ) :
    IsMeasurableSection e (fun x : X ↦
      InnerProductSpace.gramSchmidtNormed ℂ (fun j ↦ e j x) n) := fun m ↦ by
  simpa only [Function.comp_def, RCLike.star_def, inner_conj_symm] using
    continuous_star.measurable.comp
      (gramSchmidtNormed_measurable_inner_right he n (he.isMeasurableSection_apply m))

omit [MeasurableSpace X] in
/-- Pairwise fiberwise orthogonality $\langle w_k(x), w_n(x) \rangle = 0$ ($k \neq n$) of
pointwise normalized Gram–Schmidt sections. -/
theorem gramSchmidtNormed_orthogonal (e : ℕ → ∀ x : X, H x) {k n : ℕ} (hkn : k ≠ n) (x : X) :
    ⟪InnerProductSpace.gramSchmidtNormed ℂ (fun j ↦ e j x) k,
      InnerProductSpace.gramSchmidtNormed ℂ (fun j ↦ e j x) n⟫_ℂ = 0 := by
  simp only [InnerProductSpace.gramSchmidtNormed, inner_smul_left, inner_smul_right,
    InnerProductSpace.gramSchmidt_orthogonal ℂ (fun j ↦ e j x) hkn, mul_zero]

omit [MeasurableSpace X] in
/-- Every pointwise normalized Gram–Schmidt vector has norm in $\{0, 1\}$. -/
theorem norm_gramSchmidtNormed_eq_zero_or_one (e : ℕ → ∀ x : X, H x) (n : ℕ) (x : X) :
    ‖InnerProductSpace.gramSchmidtNormed ℂ (fun j ↦ e j x) n‖ = 0 ∨
      ‖InnerProductSpace.gramSchmidtNormed ℂ (fun j ↦ e j x) n‖ = 1 := by
  by_cases hw : InnerProductSpace.gramSchmidtNormed ℂ (fun j ↦ e j x) n = 0
  · exact Or.inl (by simp [hw])
  · exact Or.inr (InnerProductSpace.gramSchmidtNormed_unit_length' hw)

/-- Pointwise Parseval convergence of normalized Gram–Schmidt partial sums for any fundamental
measurable sequence $e$ and sections $s_1, s_2$ (without requiring fiber completeness). -/
theorem IsFundamentalMeasurableSeq.tendsto_sum_gramSchmidtNormed_inner
    {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (s₁ s₂ : ∀ x : X, H x) (x : X) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      starRingEnd ℂ ⟪InnerProductSpace.gramSchmidtNormed ℂ (fun j ↦ e j x) k, s₁ x⟫_ℂ *
        ⟪InnerProductSpace.gramSchmidtNormed ℂ (fun j ↦ e j x) k, s₂ x⟫_ℂ)
      atTop (𝓝 ⟪s₁ x, s₂ x⟫_ℂ) := by
  have hP := tendsto_gramSchmidtNormed_partialSum (he.1 x) (s₁ x)
  have hinner :=
    (Continuous.inner (𝕜 := ℂ) continuous_id (@continuous_const (H x) _ _ _ (s₂ x))).tendsto
      (s₁ x)
  have hF_eq : (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      starRingEnd ℂ ⟪InnerProductSpace.gramSchmidtNormed ℂ (fun j ↦ e j x) k, s₁ x⟫_ℂ *
        ⟪InnerProductSpace.gramSchmidtNormed ℂ (fun j ↦ e j x) k, s₂ x⟫_ℂ) =
      fun N : ℕ ↦ ⟪∑ k ∈ Finset.range N,
        ⟪InnerProductSpace.gramSchmidtNormed ℂ (fun j ↦ e j x) k, s₁ x⟫_ℂ •
          InnerProductSpace.gramSchmidtNormed ℂ (fun j ↦ e j x) k, s₂ x⟫_ℂ := by
    ext N; simp only [sum_inner, inner_smul_left]
  rw [hF_eq]; simpa only [Function.comp_def, id_eq] using hinner.comp hP

/-- **Dixmier's Pointwise Gram–Schmidt Inner-Product Measurability Theorem**: if $e$ is a
fundamental measurable sequence and $s_1, s_2$ are $e$-measurable sections, then
$x \mapsto \langle s_1(x), s_2(x) \rangle$ is measurable (without requiring fiber completeness). -/
theorem IsFundamentalMeasurableSeq.measurable_inner {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) {s₁ s₂ : ∀ x : X, H x}
    (hs₁ : IsMeasurableSection e s₁) (hs₂ : IsMeasurableSection e s₂) :
    Measurable fun x : X ↦ ⟪s₁ x, s₂ x⟫_ℂ := by
  let F : ℕ → X → ℂ := fun N x ↦ ∑ k ∈ Finset.range N,
    starRingEnd ℂ ⟪InnerProductSpace.gramSchmidtNormed ℂ (fun j ↦ e j x) k, s₁ x⟫_ℂ *
      ⟪InnerProductSpace.gramSchmidtNormed ℂ (fun j ↦ e j x) k, s₂ x⟫_ℂ
  have hF_meas (N : ℕ) : Measurable (F N) := by
    simpa only [F, Finset.sum_apply] using
      Finset.measurable_sum (Finset.range N) fun k _ ↦ by
        simpa only [Pi.mul_def, Function.comp_def, RCLike.star_def] using
          (continuous_star.measurable.comp
            (gramSchmidtNormed_measurable_inner_right he k hs₁)).mul
            (gramSchmidtNormed_measurable_inner_right he k hs₂)
  exact measurable_of_tendsto_metrizable hF_meas
    (tendsto_pi_nhds.mpr (he.tendsto_sum_gramSchmidtNormed_inner s₁ s₂))

/-- If $e$ is a fundamental measurable sequence and $s$ is an $e$-measurable section, then
$x \mapsto \|s(x)\|$ is measurable. -/
theorem IsFundamentalMeasurableSeq.measurable_norm {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) {s : ∀ x : X, H x}
    (hs : IsMeasurableSection e s) : Measurable fun x : X ↦ ‖s x‖ := by
  have hfun : (fun x : X ↦ ‖s x‖) = fun x : X ↦ Real.sqrt ‖⟪s x, s x⟫_ℂ‖ := by
    ext x
    simp only [inner_self_eq_norm_sq_to_K, Algebra.algebraMap_eq_smul_one, norm_pow, norm_smul,
      Real.norm_of_nonneg (norm_nonneg _), norm_one, mul_one, Real.sqrt_sq (norm_nonneg _)]
  rw [hfun]; exact Real.continuous_sqrt.measurable.comp (he.measurable_inner hs hs).norm

end MeasurableHilbertBundle

/-- On the constant bundle $X \times \mathbb{C}$, the constant unit sequence $(n, x) \mapsto 1$ is
a fundamental measurable sequence. -/
theorem isFundamentalMeasurableSeq_const_complex (X : Type u) [MeasurableSpace X] :
    IsFundamentalMeasurableSeq (fun (_ : ℕ) (_ : X) ↦ (1 : ℂ)) := by
  refine ⟨fun _ z ↦ subset_closure ?_, fun _ _ ↦ measurable_const⟩
  change z ∈ Submodule.span ℂ (Set.range fun _ : ℕ ↦ (1 : ℂ))
  rw [show z = z • (1 : ℂ) from (mul_one z).symm]
  exact Submodule.smul_mem _ z (Submodule.subset_span ⟨0, rfl⟩)

/-- On the nontrivial base `Bool` with constant fiber $\mathbb{C}$, the identically zero section
sequence fails to be a fundamental measurable sequence because its fiberwise span is $\{0\}$. -/
theorem not_isFundamentalMeasurableSeq_zero :
    ¬ IsFundamentalMeasurableSeq (fun (_ : ℕ) (_ : Bool) ↦ (0 : ℂ)) := by
  intro h
  have hspan : Submodule.span ℂ (Set.range fun _ : ℕ ↦ (0 : ℂ)) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨_, rfl⟩
    rfl
  have hbot : ((⊥ : Submodule ℂ ℂ) : Set ℂ) = {0} := by
    ext z
    exact Submodule.mem_bot ℂ
  have hmem : (1 : ℂ) ∈ closure ({(0 : ℂ)} : Set ℂ) := by
    simpa only [hspan, hbot] using h.1 true (1 : ℂ)
  rw [closure_singleton] at hmem
  exact one_ne_zero hmem

section DirectIntegralSpace

variable {X : Type u} [MeasurableSpace X] {H : X → Type v}
  [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]

/-- A section $s : \prod_{x \in X} H(x)$ is **square-integrable** with respect to $(e, \nu)$ when
$s$ is $e$-measurable and $x \mapsto \|s(x)\|^2$ is $\nu$-integrable. -/
def IsSquareIntegrableSection (e : ℕ → ∀ x : X, H x) (ν : Measure X) (s : ∀ x : X, H x) : Prop :=
  IsMeasurableSection e s ∧ Integrable (fun x : X ↦ ‖s x‖ ^ 2) ν

/-- Definitional characterization of `IsSquareIntegrableSection`. -/
lemma isSquareIntegrableSection_def (e : ℕ → ∀ x : X, H x) (ν : Measure X) (s : ∀ x : X, H x) :
    IsSquareIntegrableSection e ν s =
      (IsMeasurableSection e s ∧ Integrable (fun x : X ↦ ‖s x‖ ^ 2) ν) := rfl

@[simp, grind =]
theorem isSquareIntegrableSection_iff (e : ℕ → ∀ x : X, H x) (ν : Measure X) (s : ∀ x : X, H x) :
    IsSquareIntegrableSection e ν s ↔
      IsMeasurableSection e s ∧ Integrable (fun x : X ↦ ‖s x‖ ^ 2) ν := Iff.rfl

/-- The identically zero section is $(e, \nu)$-square-integrable for any $(e, \nu)$. -/
theorem isSquareIntegrableSection_zero (e : ℕ → ∀ x : X, H x) (ν : Measure X) :
    IsSquareIntegrableSection e ν (0 : ∀ x : X, H x) := ⟨isMeasurableSection_zero e, by simp⟩

/-- Pointwise negation preserves $(e, \nu)$-square-integrability of sections. -/
theorem IsSquareIntegrableSection.neg {e : ℕ → ∀ x : X, H x} {ν : Measure X}
    {s : ∀ x : X, H x} (hs : IsSquareIntegrableSection e ν s) :
    IsSquareIntegrableSection e ν (-s) :=
  ⟨hs.1.neg, by simpa only [Pi.neg_apply, norm_neg] using hs.2⟩

/-- Complex scalar multiplication preserves $(e, \nu)$-square-integrability of sections. -/
theorem IsSquareIntegrableSection.smul {e : ℕ → ∀ x : X, H x} {ν : Measure X}
    {s : ∀ x : X, H x} (c : ℂ) (hs : IsSquareIntegrableSection e ν s) :
    IsSquareIntegrableSection e ν (c • s) := by
  refine ⟨hs.1.smul measurable_const, ?_⟩
  have hfun : (fun x : X ↦ ‖(c • s) x‖ ^ 2) = fun x : X ↦ ‖c‖ ^ 2 * ‖s x‖ ^ 2 := by
    ext x; rw [Pi.smul_apply, norm_smul, mul_pow]
  rw [hfun]; exact hs.2.const_mul (‖c‖ ^ 2)

/-- Under a fundamental measurable sequence $e$, the pointwise sum of two
$(e, \nu)$-square-integrable sections is $(e, \nu)$-square-integrable. -/
theorem IsSquareIntegrableSection.add {e : ℕ → ∀ x : X, H x} {ν : Measure X}
    (he : IsFundamentalMeasurableSeq e) {s₁ s₂ : ∀ x : X, H x}
    (hs₁ : IsSquareIntegrableSection e ν s₁) (hs₂ : IsSquareIntegrableSection e ν s₂) :
    IsSquareIntegrableSection e ν (s₁ + s₂) := by
  have hm := hs₁.1.add hs₂.1
  refine ⟨hm, ((hs₁.2.add hs₂.2).const_mul 2).mono'
    ((he.measurable_norm hm).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)⟩
  dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (s₁ x) (s₂ x)) 2
  linarith [sq_nonneg (‖s₁ x‖ - ‖s₂ x‖)]

/-- Under a fundamental measurable sequence $e$, the pointwise difference of two
$(e, \nu)$-square-integrable sections is $(e, \nu)$-square-integrable. -/
theorem IsSquareIntegrableSection.sub {e : ℕ → ∀ x : X, H x} {ν : Measure X}
    (he : IsFundamentalMeasurableSeq e) {s₁ s₂ : ∀ x : X, H x}
    (hs₁ : IsSquareIntegrableSection e ν s₁) (hs₂ : IsSquareIntegrableSection e ν s₂) :
    IsSquareIntegrableSection e ν (s₁ - s₂) :=
  sub_eq_add_neg s₁ s₂ ▸ hs₁.add he hs₂.neg

/-- **Pointwise Cauchy–Schwarz Integrability**: for square-integrable sections $s_1, s_2$ over $e$,
$x \mapsto \langle s_1(x), s_2(x) \rangle$ is $\nu$-integrable. -/
theorem IsFundamentalMeasurableSeq.integrable_inner {e : ℕ → ∀ x : X, H x} {ν : Measure X}
    (he : IsFundamentalMeasurableSeq e) {s₁ s₂ : ∀ x : X, H x}
    (hs₁ : IsSquareIntegrableSection e ν s₁) (hs₂ : IsSquareIntegrableSection e ν s₂) :
    Integrable (fun x : X ↦ ⟪s₁ x, s₂ x⟫_ℂ) ν := by
  refine ((hs₁.2.add hs₂.2).const_mul (1 / 2 : ℝ)).mono'
    (he.measurable_inner hs₁.1 hs₂.1).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  linarith [norm_inner_le_norm (𝕜 := ℂ) (s₁ x) (s₂ x), sq_nonneg (‖s₁ x‖ - ‖s₂ x‖)]

/-- Almost-everywhere equality `Setoid` on square-integrable measurable sections. -/
def directIntegralSetoid (e : ℕ → ∀ x : X, H x) (ν : Measure X) :
    Setoid { s : ∀ x : X, H x // IsSquareIntegrableSection e ν s } where
  r s₁ s₂ := ∀ᵐ x ∂ν, s₁.val x = s₂.val x
  iseqv := ⟨fun _ ↦ Eventually.of_forall fun _ ↦ rfl, fun h ↦ h.mono fun _ hx ↦ hx.symm,
    fun h₁ h₂ ↦ h₁.mp (h₂.mono fun _ hx₂ hx₁ ↦ hx₁.trans hx₂)⟩

/-- Definitional characterization of the equivalence relation of `directIntegralSetoid`. -/
lemma directIntegralSetoid_rel_def (e : ℕ → ∀ x : X, H x) (ν : Measure X)
    (s₁ s₂ : { s : ∀ x : X, H x // IsSquareIntegrableSection e ν s }) :
    (directIntegralSetoid e ν).r s₁ s₂ = (∀ᵐ x ∂ν, s₁.val x = s₂.val x) := rfl

/-- **Direct-integral $L^2$ space** $\int_X^\oplus H(x)\,d\nu(x)$ of square-integrable measurable
sections modulo $\nu$-almost everywhere equality. -/
def DirectIntegralL2 {e : ℕ → ∀ x : X, H x} (_he : IsFundamentalMeasurableSeq e)
    (ν : Measure X) : Type (max u v) :=
  Quotient (directIntegralSetoid e ν)

namespace DirectIntegralL2

variable {e : ℕ → ∀ x : X, H x}

/-- Equivalence class in `DirectIntegralL2 he ν` represented by a square-integrable section $s$. -/
def mk (he : IsFundamentalMeasurableSeq e) (ν : Measure X) (s : ∀ x : X, H x)
    (hs : IsSquareIntegrableSection e ν s) : DirectIntegralL2 he ν :=
  Quotient.mk (directIntegralSetoid e ν) ⟨s, hs⟩

/-- Definitional characterization of `DirectIntegralL2.mk`. -/
lemma mk_def (he : IsFundamentalMeasurableSeq e) (ν : Measure X) (s : ∀ x : X, H x)
    (hs : IsSquareIntegrableSection e ν s) :
    mk he ν s hs = Quotient.mk (directIntegralSetoid e ν) ⟨s, hs⟩ := rfl

@[simp]
theorem mk_eq_mk_iff {he : IsFundamentalMeasurableSeq e} {ν : Measure X}
    {s₁ s₂ : ∀ x : X, H x} {hs₁ : IsSquareIntegrableSection e ν s₁}
    {hs₂ : IsSquareIntegrableSection e ν s₂} :
    mk he ν s₁ hs₁ = mk he ν s₂ hs₂ ↔ (∀ᵐ x ∂ν, s₁ x = s₂ x) := Quotient.eq

/-- Zero element of `DirectIntegralL2`. -/
instance instZero (he : IsFundamentalMeasurableSeq e) (ν : Measure X) :
    Zero (DirectIntegralL2 he ν) := ⟨mk he ν 0 (isSquareIntegrableSection_zero e ν)⟩

/-- Pointwise addition on `DirectIntegralL2`. -/
instance instAdd (he : IsFundamentalMeasurableSeq e) (ν : Measure X) :
    Add (DirectIntegralL2 he ν) where
  add := Quotient.lift₂ (fun s₁ s₂ ↦ mk he ν (s₁.val + s₂.val) (s₁.property.add he s₂.property))
    (fun _ _ _ _ h₁ h₂ ↦ Quotient.sound <|
      h₁.mp (h₂.mono fun _ hx₂ hx₁ ↦ congrArg₂ (· + ·) hx₁ hx₂))

/-- Pointwise negation on `DirectIntegralL2`. -/
instance instNeg (he : IsFundamentalMeasurableSeq e) (ν : Measure X) :
    Neg (DirectIntegralL2 he ν) where
  neg := Quotient.lift (fun s ↦ mk he ν (-s.val) s.property.neg)
    (fun _ _ h ↦ Quotient.sound <| h.mono fun _ hx ↦ congrArg Neg.neg hx)

/-- Pointwise subtraction on `DirectIntegralL2`. -/
instance instSub (he : IsFundamentalMeasurableSeq e) (ν : Measure X) :
    Sub (DirectIntegralL2 he ν) where
  sub := Quotient.lift₂ (fun s₁ s₂ ↦ mk he ν (s₁.val - s₂.val) (s₁.property.sub he s₂.property))
    (fun _ _ _ _ h₁ h₂ ↦ Quotient.sound <|
      h₁.mp (h₂.mono fun _ hx₂ hx₁ ↦ congrArg₂ (· - ·) hx₁ hx₂))

/-- Complex scalar multiplication on `DirectIntegralL2`. -/
instance instSMulComplex (he : IsFundamentalMeasurableSeq e) (ν : Measure X) :
    SMul ℂ (DirectIntegralL2 he ν) where
  smul c := Quotient.lift (fun s ↦ mk he ν (c • s.val) (s.property.smul c))
    (fun _ _ h ↦ Quotient.sound <| h.mono fun _ hx ↦ congrArg (c • ·) hx)

/-- Additive commutative group structure on `DirectIntegralL2`. -/
instance instAddCommGroup (he : IsFundamentalMeasurableSeq e) (ν : Measure X) :
    AddCommGroup (DirectIntegralL2 he ν) where
  add_assoc a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦
    Quotient.sound <| Eventually.of_forall fun _ ↦ add_assoc _ _ _
  zero_add a := Quotient.inductionOn a fun _ ↦
    Quotient.sound <| Eventually.of_forall fun _ ↦ zero_add _
  add_zero a := Quotient.inductionOn a fun _ ↦
    Quotient.sound <| Eventually.of_forall fun _ ↦ add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := Quotient.inductionOn a fun _ ↦
    Quotient.sound <| Eventually.of_forall fun _ ↦ neg_add_cancel _
  sub_eq_add_neg a b := Quotient.inductionOn₂ a b fun _ _ ↦
    Quotient.sound <| Eventually.of_forall fun _ ↦ sub_eq_add_neg _ _
  add_comm a b := Quotient.inductionOn₂ a b fun _ _ ↦
    Quotient.sound <| Eventually.of_forall fun _ ↦ add_comm _ _

/-- Complex vector-space structure on `DirectIntegralL2`. -/
instance instModuleComplex (he : IsFundamentalMeasurableSeq e) (ν : Measure X) :
    Module ℂ (DirectIntegralL2 he ν) where
  one_smul a := Quotient.inductionOn a fun _ ↦
    Quotient.sound <| Eventually.of_forall fun _ ↦ one_smul ℂ _
  mul_smul c₁ c₂ a := Quotient.inductionOn a fun _ ↦
    Quotient.sound <| Eventually.of_forall fun _ ↦ mul_smul c₁ c₂ _
  smul_zero c := Quotient.sound <| Eventually.of_forall fun _ ↦ smul_zero c
  smul_add c a b := Quotient.inductionOn₂ a b fun _ _ ↦
    Quotient.sound <| Eventually.of_forall fun _ ↦ smul_add c _ _
  add_smul c₁ c₂ a := Quotient.inductionOn a fun _ ↦
    Quotient.sound <| Eventually.of_forall fun _ ↦ add_smul c₁ c₂ _
  zero_smul a := Quotient.inductionOn a fun _ ↦
    Quotient.sound <| Eventually.of_forall fun _ ↦ zero_smul ℂ _

@[simp]
theorem mk_zero (he : IsFundamentalMeasurableSeq e) (ν : Measure X) :
    mk he ν 0 (isSquareIntegrableSection_zero e ν) = 0 := rfl

@[simp]
theorem mk_add (he : IsFundamentalMeasurableSeq e) (ν : Measure X)
    (s₁ s₂ : ∀ x : X, H x) (hs₁ : IsSquareIntegrableSection e ν s₁)
    (hs₂ : IsSquareIntegrableSection e ν s₂) :
    mk he ν s₁ hs₁ + mk he ν s₂ hs₂ = mk he ν (s₁ + s₂) (hs₁.add he hs₂) := rfl

@[simp]
theorem mk_neg (he : IsFundamentalMeasurableSeq e) (ν : Measure X)
    (s : ∀ x : X, H x) (hs : IsSquareIntegrableSection e ν s) :
    -mk he ν s hs = mk he ν (-s) hs.neg := rfl

@[simp]
theorem mk_sub (he : IsFundamentalMeasurableSeq e) (ν : Measure X)
    (s₁ s₂ : ∀ x : X, H x) (hs₁ : IsSquareIntegrableSection e ν s₁)
    (hs₂ : IsSquareIntegrableSection e ν s₂) :
    mk he ν s₁ hs₁ - mk he ν s₂ hs₂ = mk he ν (s₁ - s₂) (hs₁.sub he hs₂) := rfl

@[simp]
theorem mk_smul (he : IsFundamentalMeasurableSeq e) (ν : Measure X)
    (c : ℂ) (s : ∀ x : X, H x) (hs : IsSquareIntegrableSection e ν s) :
    c • mk he ν s hs = mk he ν (c • s) (hs.smul c) := rfl

private lemma re_integral_inner_self (he : IsFundamentalMeasurableSeq e) {ν : Measure X}
    {s : ∀ x : X, H x} (hs : IsSquareIntegrableSection e ν s) :
    RCLike.re (∫ x, ⟪s x, s x⟫_ℂ ∂ν) = ∫ x, ‖s x‖ ^ 2 ∂ν := by
  have hre := Complex.reCLM.integral_comp_comm (he.integrable_inner hs hs)
  have hpt : (fun x : X ↦ Complex.reCLM ⟪s x, s x⟫_ℂ) = fun x : X ↦ ‖s x‖ ^ 2 := by
    ext x; exact @inner_self_eq_norm_sq ℂ (H x) _ _ _ (s x)
  change Complex.reCLM (∫ x, ⟪s x, s x⟫_ℂ ∂ν) = ∫ x, ‖s x‖ ^ 2 ∂ν
  rw [← hre, hpt]

/-- `InnerProductSpace.Core` instance on `DirectIntegralL2`. -/
noncomputable instance instInnerProductSpaceCore
    (he : IsFundamentalMeasurableSeq e) (ν : Measure X) :
    InnerProductSpace.Core ℂ (DirectIntegralL2 he ν) where
  inner := Quotient.lift₂ (fun s₁ s₂ ↦ ∫ x, ⟪s₁.val x, s₂.val x⟫_ℂ ∂ν)
    (fun _ _ _ _ h₁ h₂ ↦ integral_congr_ae <|
      h₁.mp (h₂.mono fun _ hx₂ hx₁ ↦ by dsimp only; rw [hx₁, hx₂]))
  conj_inner_symm a b := Quotient.inductionOn₂ a b fun s₁ s₂ ↦ by
    change starRingEnd ℂ (∫ x, ⟪s₂.val x, s₁.val x⟫_ℂ ∂ν) = ∫ x, ⟪s₁.val x, s₂.val x⟫_ℂ ∂ν
    rw [← integral_conj]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ inner_conj_symm (s₁.val x) (s₂.val x))
  re_inner_nonneg a := Quotient.inductionOn a fun s ↦ by
    change 0 ≤ RCLike.re (∫ x, ⟪s.val x, s.val x⟫_ℂ ∂ν)
    rw [re_integral_inner_self he s.property]; exact integral_nonneg fun _ ↦ sq_nonneg _
  definite a ha := Quotient.inductionOn a (fun s hs ↦ by
    change ∫ x, ⟪s.val x, s.val x⟫_ℂ ∂ν = 0 at hs
    have hre0 : ∫ x, ‖s.val x‖ ^ 2 ∂ν = 0 := by
      rw [← re_integral_inner_self he s.property, hs, map_zero]
    have hae0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦
        sq_nonneg _) s.property.2).mp hre0
    exact Quotient.sound (hae0.mono fun _ hx ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp hx))) ha
  add_left a b c := Quotient.inductionOn₃ a b c fun s₁ s₂ s₃ ↦ by
    change ∫ x, ⟪s₁.val x + s₂.val x, s₃.val x⟫_ℂ ∂ν =
      (∫ x, ⟪s₁.val x, s₃.val x⟫_ℂ ∂ν) + ∫ x, ⟪s₂.val x, s₃.val x⟫_ℂ ∂ν
    simp_rw [inner_add_left]
    exact integral_add (he.integrable_inner s₁.property s₃.property)
      (he.integrable_inner s₂.property s₃.property)
  smul_left a b r := Quotient.inductionOn₂ a b fun s₁ s₂ ↦ by
    change ∫ x, ⟪(r • s₁.val) x, s₂.val x⟫_ℂ ∂ν = starRingEnd ℂ r * ∫ x, ⟪s₁.val x, s₂.val x⟫_ℂ ∂ν
    simp_rw [Pi.smul_apply, inner_smul_left, integral_const_mul]

/-- $L^2$ normed group structure on `DirectIntegralL2`. -/
noncomputable instance instNormedAddCommGroup
    (he : IsFundamentalMeasurableSeq e) (ν : Measure X) :
    NormedAddCommGroup (DirectIntegralL2 he ν) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)

/-- Complex inner-product space structure on `DirectIntegralL2`. -/
noncomputable instance instInnerProductSpace
    (he : IsFundamentalMeasurableSeq e) (ν : Measure X) :
    InnerProductSpace ℂ (DirectIntegralL2 he ν) :=
  InnerProductSpace.ofCore _

end DirectIntegralL2

@[simp, grind =]
theorem inner_mk_mk {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e) (ν : Measure X)
    (s₁ s₂ : ∀ x : X, H x) (hs₁ : IsSquareIntegrableSection e ν s₁)
    (hs₂ : IsSquareIntegrableSection e ν s₂) :
    ⟪DirectIntegralL2.mk he ν s₁ hs₁, DirectIntegralL2.mk he ν s₂ hs₂⟫_ℂ =
      ∫ x, ⟪s₁ x, s₂ x⟫_ℂ ∂ν := rfl

@[simp, grind =]
theorem norm_mk {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e) (ν : Measure X)
    (s : ∀ x : X, H x) (hs : IsSquareIntegrableSection e ν s) :
    ‖DirectIntegralL2.mk he ν s hs‖ = Real.sqrt (∫ x, ‖s x‖ ^ 2 ∂ν) := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_mk_mk, DirectIntegralL2.re_integral_inner_self he hs]

/-- A fiberwise operator family $T(x) \in \mathcal{B}(H(x))$ is a **bounded measurable operator
field** with respect to $(e, \nu)$ when it preserves $e$-measurable sections and is
$\nu$-essentially bounded in operator norm. -/
def IsBoundedMeasurableOpField (e : ℕ → ∀ x : X, H x) (ν : Measure X)
    (T : ∀ x : X, H x →L[ℂ] H x) : Prop :=
  (∀ s, IsMeasurableSection e s → IsMeasurableSection e (fun x ↦ T x (s x))) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂ν, ‖T x‖ ≤ C

/-- Definitional characterization of `IsBoundedMeasurableOpField`. -/
lemma isBoundedMeasurableOpField_def (e : ℕ → ∀ x : X, H x) (ν : Measure X)
    (T : ∀ x : X, H x →L[ℂ] H x) :
    IsBoundedMeasurableOpField e ν T =
      ((∀ s, IsMeasurableSection e s → IsMeasurableSection e (fun x ↦ T x (s x))) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂ν, ‖T x‖ ≤ C) := rfl

@[simp, grind =]
theorem isBoundedMeasurableOpField_iff (e : ℕ → ∀ x : X, H x) (ν : Measure X)
    (T : ∀ x : X, H x →L[ℂ] H x) :
    IsBoundedMeasurableOpField e ν T ↔
      (∀ s, IsMeasurableSection e s → IsMeasurableSection e (fun x ↦ T x (s x))) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂ν, ‖T x‖ ≤ C := Iff.rfl

/-- The fiberwise identity operator field $(\mathrm{id}_{H(x)})_{x \in X}$ is a bounded measurable
operator field with respect to any $(e, \nu)$. -/
theorem isBoundedMeasurableOpField_id (e : ℕ → ∀ x : X, H x) (ν : Measure X) :
    IsBoundedMeasurableOpField e ν (fun x ↦ ContinuousLinearMap.id ℂ (H x)) :=
  ⟨fun _ hs ↦ hs, 1, zero_le_one, Eventually.of_forall fun _ ↦ ContinuousLinearMap.norm_id_le⟩

/-- Fiberwise composition of two $(e, \nu)$-bounded measurable operator fields is an
$(e, \nu)$-bounded measurable operator field. -/
theorem IsBoundedMeasurableOpField.comp {e : ℕ → ∀ x : X, H x} {ν : Measure X}
    {S T : ∀ x : X, H x →L[ℂ] H x}
    (hS : IsBoundedMeasurableOpField e ν S) (hT : IsBoundedMeasurableOpField e ν T) :
    IsBoundedMeasurableOpField e ν (fun x ↦ (S x).comp (T x)) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := hS.2; obtain ⟨C₂, hC₂0, hC₂⟩ := hT.2
  refine ⟨fun s hs ↦ hS.1 _ (hT.1 s hs), C₁ * C₂, mul_nonneg hC₁0 hC₂0, ?_⟩
  exact hC₁.mp (hC₂.mono fun x hx₂ hx₁ ↦
    ((S x).opNorm_comp_le (T x)).trans (mul_le_mul hx₁ hx₂ (norm_nonneg _) hC₁0))

/-- Applying an $(e, \nu)$-bounded measurable operator field $T$ fiberwise to an
$(e, \nu)$-square-integrable section yields an $(e, \nu)$-square-integrable section. -/
theorem IsBoundedMeasurableOpField.isSquareIntegrableSection_apply
    {e : ℕ → ∀ x : X, H x} {ν : Measure X} (he : IsFundamentalMeasurableSeq e)
    {T : ∀ x : X, H x →L[ℂ] H x} (hT : IsBoundedMeasurableOpField e ν T)
    {s : ∀ x : X, H x} (hs : IsSquareIntegrableSection e ν s) :
    IsSquareIntegrableSection e ν (fun x ↦ T x (s x)) := by
  have hm := hT.1 s hs.1; obtain ⟨C, _, hC⟩ := hT.2
  refine ⟨hm, (hs.2.const_mul (C ^ 2)).mono'
    ((he.measurable_norm hm).pow_const 2).aestronglyMeasurable (hC.mono fun x hx ↦ ?_)⟩
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hle := ((T x).le_opNorm (s x)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2

private lemma norm_mk_apply_le_of_ae_bound {e : ℕ → ∀ x : X, H x} {ν : Measure X}
    (he : IsFundamentalMeasurableSeq e) {T : ∀ x : X, H x →L[ℂ] H x}
    (hT : IsBoundedMeasurableOpField e ν T) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ᵐ x ∂ν, ‖T x‖ ≤ C) {s : ∀ x : X, H x} (hs : IsSquareIntegrableSection e ν s) :
    ‖DirectIntegralL2.mk he ν (fun x ↦ T x (s x)) (hT.isSquareIntegrableSection_apply he hs)‖ ≤
      C * ‖DirectIntegralL2.mk he ν s hs‖ := by
  have hsq_le : ∫ x, ‖T x (s x)‖ ^ 2 ∂ν ≤ C ^ 2 * ∫ x, ‖s x‖ ^ 2 ∂ν := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hT.isSquareIntegrableSection_apply he hs).2
      (hs.2.const_mul (C ^ 2)) (hC.mono fun x hx ↦ ?_)
    have hle := ((T x).le_opNorm (s x)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [norm_mk, norm_mk, ← Real.sqrt_sq hC0, ← Real.sqrt_mul (sq_nonneg C)]
  exact Real.sqrt_le_sqrt hsq_le

/-- **Decomposable continuous linear operator** $\int_X^\oplus T(x)\,d\nu(x)$ acting fiberwise on
`DirectIntegralL2 he ν`. -/
noncomputable def decomposableOp {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (ν : Measure X) (T : ∀ x : X, H x →L[ℂ] H x) (hT : IsBoundedMeasurableOpField e ν T) :
    DirectIntegralL2 he ν →L[ℂ] DirectIntegralL2 he ν :=
  LinearMap.mkContinuous
    { toFun := Quotient.lift
        (fun s ↦ DirectIntegralL2.mk he ν (fun x ↦ T x (s.val x))
          (hT.isSquareIntegrableSection_apply he s.property))
        (fun _ _ h ↦ Quotient.sound <| h.mono fun x hx ↦ congrArg (T x) hx)
      map_add' := fun a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦
        Quotient.sound <| Eventually.of_forall fun x ↦ (T x).map_add _ _
      map_smul' := fun c a ↦ Quotient.inductionOn a fun _ ↦
        Quotient.sound <| Eventually.of_forall fun x ↦ (T x).map_smul c _ }
    hT.2.choose
    (by intro a; exact Quotient.inductionOn a fun s ↦
      norm_mk_apply_le_of_ae_bound he hT hT.2.choose_spec.1 hT.2.choose_spec.2 s.property)

/-- Definitional action of `decomposableOp` on a section representative `DirectIntegralL2.mk`. -/
lemma decomposableOp_def {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (ν : Measure X) (T : ∀ x : X, H x →L[ℂ] H x) (hT : IsBoundedMeasurableOpField e ν T)
    (s : ∀ x : X, H x) (hs : IsSquareIntegrableSection e ν s) :
    decomposableOp he ν T hT (DirectIntegralL2.mk he ν s hs) =
      DirectIntegralL2.mk he ν (fun x ↦ T x (s x))
        (hT.isSquareIntegrableSection_apply he hs) := rfl

@[simp, grind =]
theorem decomposableOp_mk {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (ν : Measure X) (T : ∀ x : X, H x →L[ℂ] H x) (hT : IsBoundedMeasurableOpField e ν T)
    (s : ∀ x : X, H x) (hs : IsSquareIntegrableSection e ν s) :
    decomposableOp he ν T hT (DirectIntegralL2.mk he ν s hs) =
      DirectIntegralL2.mk he ν (fun x ↦ T x (s x))
        (hT.isSquareIntegrableSection_apply he hs) := rfl

/-- The diagonal decomposable operator of the fiberwise identity family is the identity on
`DirectIntegralL2 he ν`. -/
@[simp]
theorem decomposableOp_id {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e) (ν : Measure X)
    {hid : IsBoundedMeasurableOpField e ν (fun x ↦ ContinuousLinearMap.id ℂ (H x))} :
    decomposableOp he ν (fun x ↦ ContinuousLinearMap.id ℂ (H x)) hid =
      ContinuousLinearMap.id ℂ (DirectIntegralL2 he ν) := by
  ext a; exact Quotient.inductionOn a fun _ ↦ rfl

/-- The diagonal decomposable operator of a fiberwise composite $(S_x \circ T_x)_{x \in X}$ equals
the composite of the corresponding decomposable operators. -/
theorem decomposableOp_comp {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (ν : Measure X) (S T : ∀ x : X, H x →L[ℂ] H x)
    (hS : IsBoundedMeasurableOpField e ν S) (hT : IsBoundedMeasurableOpField e ν T)
    {hST : IsBoundedMeasurableOpField e ν (fun x ↦ (S x).comp (T x))} :
    decomposableOp he ν (fun x ↦ (S x).comp (T x)) hST =
      (decomposableOp he ν S hS).comp (decomposableOp he ν T hT) := by
  ext a; exact Quotient.inductionOn a fun _ ↦ rfl

/-- Operator-norm bound: if $\|T(x)\| \le C$ holds $\nu$-almost everywhere for $C \ge 0$, then
$\left\|\int_X^\oplus T(x)\,d\nu(x)\right\| \le C$. -/
theorem norm_decomposableOp_le {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (ν : Measure X) (T : ∀ x : X, H x →L[ℂ] H x) (hT : IsBoundedMeasurableOpField e ν T)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ᵐ x ∂ν, ‖T x‖ ≤ C) :
    ‖decomposableOp he ν T hT‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC0 fun a ↦
    Quotient.inductionOn a fun s ↦ norm_mk_apply_le_of_ae_bound he hT hC0 hC s.property

end DirectIntegralSpace

end MeasureTheory

namespace VonNeumannAlgebra

section TypeIProjections

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A **central projection** in $M$: a $*$-projection commuting with every element of $M$. -/
def IsCentralProjection {M : VonNeumannAlgebra H} (z : M) : Prop :=
  IsStarProjection z ∧ ∀ x : M, z * x = x * z

/-- Definitional characterization of `IsCentralProjection`. -/
lemma isCentralProjection_def {M : VonNeumannAlgebra H} (z : M) :
    IsCentralProjection z = (IsStarProjection z ∧ ∀ x : M, z * x = x * z) := rfl

@[simp, grind =]
theorem isCentralProjection_iff {M : VonNeumannAlgebra H} (z : M) :
    IsCentralProjection z ↔ IsStarProjection z ∧ ∀ x : M, z * x = x * z :=
  Iff.rfl

/-- Projection dominance relation $p \preceq q \iff p q = p$ in a von Neumann algebra $M$. -/
def ProjLe {M : VonNeumannAlgebra H} (p q : M) : Prop := p * q = p

/-- Definitional characterization of `ProjLe`. -/
lemma projLe_def {M : VonNeumannAlgebra H} (p q : M) : ProjLe p q = (p * q = p) := rfl

@[simp, grind =]
theorem projLe_iff {M : VonNeumannAlgebra H} (p q : M) : ProjLe p q ↔ p * q = p := Iff.rfl

/-- For $*$-projections $p, q \in M$, $p \preceq q$ ($p q = p$) holds iff $q p = p$. -/
theorem projLe_iff_mul_left {M : VonNeumannAlgebra H} {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) : ProjLe p q ↔ q * p = p := by
  rw [projLe_iff]
  have hp' := isStarProjection_iff'.mp hp
  have hq' := isStarProjection_iff'.mp hq
  constructor
  · intro h
    have hs := congrArg star h
    rwa [star_mul, hp'.2, hq'.2] at hs
  · intro h
    have hs := congrArg star h
    rwa [star_mul, hp'.2, hq'.2] at hs

/-- An **abelian projection** in $M$: a $*$-projection $p \in M$ whose corner $p M p$ is
commutative. -/
def IsAbelianProjection {M : VonNeumannAlgebra H} (p : M) : Prop :=
  IsStarProjection p ∧
    ∀ x y : M, (p * x * p) * (p * y * p) = (p * y * p) * (p * x * p)

/-- Definitional characterization of `IsAbelianProjection`. -/
lemma isAbelianProjection_def {M : VonNeumannAlgebra H} (p : M) :
    IsAbelianProjection p = (IsStarProjection p ∧
      ∀ x y : M, (p * x * p) * (p * y * p) = (p * y * p) * (p * x * p)) := rfl

@[simp, grind =]
theorem isAbelianProjection_iff {M : VonNeumannAlgebra H} (p : M) :
    IsAbelianProjection p ↔ IsStarProjection p ∧
      ∀ x y : M, (p * x * p) * (p * y * p) = (p * y * p) * (p * x * p) := Iff.rfl

/-- A concrete von Neumann algebra $M \subseteq \mathcal{B}(H)$ has **Murray–von Neumann Type I**
when every nonzero central projection $z \in Z(M)$ dominates a nonzero abelian projection
$p \in M$. -/
def IsTypeI (M : VonNeumannAlgebra H) : Prop :=
  ∀ z : M, z ≠ 0 → IsCentralProjection z → ∃ p : M, p ≠ 0 ∧ ProjLe p z ∧ IsAbelianProjection p

/-- Definitional characterization of `IsTypeI`. -/
lemma isTypeI_def (M : VonNeumannAlgebra H) :
    M.IsTypeI = ∀ z : M, z ≠ 0 → IsCentralProjection z →
      ∃ p : M, p ≠ 0 ∧ ProjLe p z ∧ IsAbelianProjection p := rfl

@[simp, grind =]
theorem isTypeI_iff (M : VonNeumannAlgebra H) :
    M.IsTypeI ↔ ∀ z : M, z ≠ 0 → IsCentralProjection z →
      ∃ p : M, p ≠ 0 ∧ ProjLe p z ∧ IsAbelianProjection p := Iff.rfl

/-- Every commutative von Neumann algebra has Type I, taking $p = z$. -/
theorem isTypeI_of_mul_comm (M : VonNeumannAlgebra H) (hcomm : ∀ x y : M, x * y = y * x) :
    M.IsTypeI := fun z hz hzc ↦
  ⟨z, hz, hzc.1.isIdempotentElem, hzc.1, fun x y ↦ hcomm (z * x * z) (z * y * z)⟩

/-- The full bounded-operator algebra $\mathcal{B}(H) = \top$ has Type I, witnessed by the
rank-one projection `Submodule.starProjection` onto $\mathbb{C} \cdot u$ for a unit vector $u$ in
the range of $z$. -/
theorem isTypeI_top : (⊤ : VonNeumannAlgebra H).IsTypeI := by
  intro z hz hzc
  have hz_ne : (z : H →L[ℂ] H) ≠ 0 := fun h0 ↦ hz (Subtype.ext h0)
  obtain ⟨v₀, hv₀⟩ : ∃ v : H, (z : H →L[ℂ] H) v ≠ 0 := by
    by_contra! hall; exact hz_ne (ContinuousLinearMap.ext hall)
  let w : H := (z : H →L[ℂ] H) v₀
  have hw_eq : (z : H →L[ℂ] H) w = w :=
    congrArg (· v₀) (congrArg Subtype.val hzc.1.isIdempotentElem.eq)
  let u : H := ‖w‖⁻¹ • w
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hv₀
  have hu_ne : u ≠ 0 := fun hu0 ↦ one_ne_zero (by rw [← hu_norm, hu0, norm_zero])
  have hzu : (z : H →L[ℂ] H) u = u := by
    simp only [u, ContinuousLinearMap.map_smul_of_tower, hw_eq]
  let P : H →L[ℂ] H := (ℂ ∙ u).starProjection
  have hP_apply (ξ : H) : P ξ = ⟪u, ξ⟫_ℂ • u := by
    simp only [P, Submodule.starProjection_singleton, hu_norm, one_pow, RCLike.ofReal_one, div_one]
  have hP_u : P u = u := by
    rw [hP_apply, inner_self_eq_norm_sq_to_K, hu_norm, RCLike.ofReal_one, one_pow, one_smul]
  let p : (⊤ : VonNeumannAlgebra H) := ⟨P, mem_top⟩
  have hp_ne : p ≠ 0 := fun hp0 ↦ hu_ne (by
    simpa [p, hP_u] using congrArg (fun S : H →L[ℂ] H ↦ S u) (congrArg Subtype.val hp0))
  have hp_idem : p * p = p := Subtype.ext <| ContinuousLinearMap.ext fun ξ ↦ by
    change P (P ξ) = P ξ; rw [hP_apply ξ, map_smul, hP_u]
  have hp_sa : star p = p := Subtype.ext <| by
    change star P = P
    rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro ξ η
    rw [hP_apply ξ, hP_apply η, inner_smul_left, inner_smul_right, inner_conj_symm]
    ring
  have hp_starProj : IsStarProjection p := isStarProjection_iff'.mpr ⟨hp_idem, hp_sa⟩
  have hp_le : ProjLe p z := by
    rw [projLe_iff_mul_left hp_starProj hzc.1]
    exact Subtype.ext <| ContinuousLinearMap.ext fun ξ ↦ by
      change (z : H →L[ℂ] H) (P ξ) = P ξ; rw [hP_apply ξ, map_smul, hzu]
  have hp_corner (x : (⊤ : VonNeumannAlgebra H)) : p * x * p = ⟪u, (x : H →L[ℂ] H) u⟫_ℂ • p :=
    Subtype.ext <| ContinuousLinearMap.ext fun ξ ↦ by
      change P ((x : H →L[ℂ] H) (P ξ)) = ⟪u, (x : H →L[ℂ] H) u⟫_ℂ • P ξ
      rw [hP_apply ξ, map_smul, map_smul, hP_apply ((x : H →L[ℂ] H) u), smul_comm]
  refine ⟨p, hp_ne, hp_le, hp_starProj, fun x y ↦ ?_⟩
  rw [hp_corner x, hp_corner y, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ⟪u, _⟫_ℂ]

/-- On $\mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`), the identity element $1$ of the full von Neumann
algebra $\mathcal{B}(\mathbb{C}^2) = \top$ is a central $*$-projection that is not an abelian
projection. -/
theorem not_isAbelianProjection_one_fin_two :
    IsCentralProjection (1 : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) ∧
      ¬ IsAbelianProjection (1 : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) := by
  refine ⟨⟨isStarProjection_iff'.mpr ⟨mul_one 1, star_one _⟩, fun _ ↦ by simp⟩, fun hab ↦ ?_⟩
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    ContinuousLinearMap.smulRight (innerSL ℂ e₀) e₀
  let B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    ContinuousLinearMap.smulRight (innerSL ℂ e₁) e₀
  have hcomm := hab.2 ⟨A, mem_top⟩ ⟨B, mem_top⟩
  simp only [one_mul, mul_one] at hcomm
  have heval := congrArg (fun S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    (S e₁).ofLp 0) (congrArg Subtype.val hcomm)
  change (A (B e₁)).ofLp 0 = (B (A e₁)).ofLp 0 at heval
  have h00 : ⟪e₀, e₀⟫_ℂ = 1 := by simp [e₀]
  have h11 : ⟪e₁, e₁⟫_ℂ = 1 := by simp [e₁]
  have h01 : ⟪e₀, e₁⟫_ℂ = 0 :=
    EuclideanSpace.orthonormal_single.2 (by decide : (0 : Fin 2) ≠ 1)
  have hBe1 : B e₁ = e₀ := by
    change ⟪e₁, e₁⟫_ℂ • e₀ = e₀
    rw [h11, one_smul]
  have hAe0 : A e₀ = e₀ := by
    change ⟪e₀, e₀⟫_ℂ • e₀ = e₀
    rw [h00, one_smul]
  have hAe1 : A e₁ = 0 := by
    change ⟪e₀, e₁⟫_ℂ • e₀ = 0
    rw [h01, zero_smul]
  rw [hBe1, hAe0, hAe1, map_zero] at heval
  simp [e₀] at heval

end TypeIProjections

end VonNeumannAlgebra
