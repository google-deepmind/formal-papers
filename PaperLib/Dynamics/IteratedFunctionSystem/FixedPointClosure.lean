/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson

/-!
# Finite-Word Fixed Points, Williams's Closure Theorem, and Complex Similarity Conjugacy

This module develops finite-word compositions of indexed iterated function systems (IFS), unique
Banach fixed points of nonempty word compositions, Williams's 1971 fixed-point closure theorem
characterizing the Hutchinson–Barnsley attractor as the closure of all finite-word fixed points, and
complex affine contracting similarities and scaling conjugacy:
1. **Finite-word compositions and contractions**: `Dynamics.ifsWordComp` evaluating
   $w_{i_1} \circ w_{i_2} \circ \cdots \circ w_{i_n}$ along a finite word
   $u : \mathrm{List}\,\iota$, together with $r^{|u|}$-Lipschitz continuity
   `Dynamics.lipschitzWith_ifsWordComp` and strict contractivity
   `Dynamics.contractingWith_ifsWordComp` for nonempty words $u \neq []$.
2. **Finite-word Banach fixed points**: `Dynamics.ifsWordFixedPoint` defining the unique fixed
   point $\mathrm{Fix}(w_{i_1} \circ \cdots \circ w_{i_n})$ on a nonempty complete metric space, its
   uniqueness `Dynamics.eq_ifsWordFixedPoint_of_isFixedPt`, and membership
   `Dynamics.ifsWordFixedPoint_mem_attractor` in the self-similar attractor.
3. **Williams's fixed-point closure theorem (1971)**:
   `Dynamics.closure_iUnion_ifsWordFixedPoint_eq_attractor` proving
   $\overline{\bigcup_{u \neq []} \{\mathrm{Fix}(w_u)\}} = \mathcal{A}_w$ for every finite nonempty
   hyperbolic IFS on a nonempty complete metric space, along with the finite-index tuple
   specialization `Dynamics.closure_iUnion_ifsWordFixedPoint_fin_eq_attractor`.
4. **Complex affine similarities and scaling conjugacy**: Lipschitz and contracting similarity
   criteria `Dynamics.lipschitzWith_mul_add_complex`,
   `Dynamics.lipschitzWith_mul_conj_add_complex`,
   `Dynamics.isContractingSimilarity_mul_add_complex`, and
   `Dynamics.isContractingSimilarity_mul_conj_add_complex` for holomorphic and anti-holomorphic
   affine maps on $\mathbb{C}$, and attractor scaling conjugacy
   `Dynamics.attractor_eq_div_image_of_mul_conjugacy`.
5. **Concrete witnesses on $\mathbb{R}$**: `Dynamics.ifsWordFixedPoint_halfContractionIFS_zero_one`
   and `Dynamics.not_contractingWith_ifsWordComp_nil`.

## Main definitions

- `Dynamics.ifsWordComp`: finite-word composition of an indexed iterated function system.
- `Dynamics.ifsWordFixedPoint`: unique Banach fixed point of a nonempty word composition of a
  hyperbolic IFS on a nonempty complete metric space.

## Main results

- `Dynamics.ifsWordComp_def`, `Dynamics.ifsWordComp_nil`, `Dynamics.ifsWordComp_cons`,
  `Dynamics.ifsWordComp_append`, `Dynamics.lipschitzWith_ifsWordComp`,
  `Dynamics.contractingWith_ifsWordComp`: word-composition algebra and contraction bounds.
- `Dynamics.ifsWordFixedPoint_def`, `Dynamics.isFixedPt_ifsWordFixedPoint`,
  `Dynamics.ifsWordComp_ifsWordFixedPoint`, `Dynamics.eq_ifsWordFixedPoint_of_isFixedPt`,
  `Dynamics.ifsWordFixedPoint_mem_attractor`: fixed-point equations, uniqueness, and attractor
  membership.
- `Dynamics.closure_iUnion_ifsWordFixedPoint_eq_attractor`,
  `Dynamics.closure_iUnion_ifsWordFixedPoint_fin_eq_attractor`: Williams's 1971 fixed-point
  closure theorem and its finite-index tuple specialization.
- `Dynamics.lipschitzWith_mul_add_complex`, `Dynamics.lipschitzWith_mul_conj_add_complex`,
  `Dynamics.isContractingSimilarity_mul_add_complex`,
  `Dynamics.isContractingSimilarity_mul_conj_add_complex`,
  `Dynamics.attractor_eq_div_image_of_mul_conjugacy`: complex affine similarity bounds and scaling
  conjugacy of attractors.
- `Dynamics.ifsWordFixedPoint_halfContractionIFS_zero_one`,
  `Dynamics.not_contractingWith_ifsWordComp_nil`: concrete positive and negative witnesses on
  $\mathbb{R}$.

## References

- R. F. Williams, *Composition of contractions*, Bol. Soc. Brasil. Mat. **2** (1971), no. 2,
  55–59, `doi:10.1007/bf02584684`.
- J. E. Hutchinson, *Fractals and self similarity*, Indiana Univ. Math. J. **30** (1981), no. 5,
  713–747, `doi:10.1512/iumj.1981.30.30055`.
- M. F. Barnsley and S. Demko, *Iterated function systems and the global construction of fractals*,
  Proc. Roy. Soc. London Ser. A **399** (1985), 243–275, `doi:10.1098/rspa.1985.0057`.
- G. A. Edgar, *Measure, Topology, and Fractal Geometry*, Undergraduate Texts in Mathematics,
  Springer, 1990, `doi:10.1007/978-1-4757-4134-6`.
- K. J. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, 2nd ed.,
  John Wiley & Sons, 2003, `doi:10.1002/0470013850`.
* Tobey Mathis, Kiko Kawamura, *Revolving sequences and Terdragon*, arXiv:2106.10549 (2021)
  (source licensed under CC BY 4.0).

## Tags

iterated function system, hyperbolic IFS, Banach fixed point, Williams closure theorem,
self-similar attractor, complex similarity conjugacy
-/

public section

namespace Dynamics

section WilliamsFixedPointClosure

open Set Filter TopologicalSpace Metric
open scoped NNReal Topology

/-- Composition $w_{i_1} \circ w_{i_2} \circ \cdots \circ w_{i_n}$ of branches of an indexed
iterated function system $w : \iota \to X \to X$ along a finite word $u : \mathrm{List}\,\iota$,
sending the empty word to $\mathrm{id}$. -/
@[expose] def ifsWordComp {ι X : Type*} (w : ι → X → X) (u : List ι) : X → X :=
  u.foldr (fun i f ↦ w i ∘ f) id

/-- Definitional equality for `Dynamics.ifsWordComp`. -/
lemma ifsWordComp_def {ι X : Type*} (w : ι → X → X) (u : List ι) :
    ifsWordComp w u = u.foldr (fun i f ↦ w i ∘ f) id :=
  rfl

/-- Evaluation of `Dynamics.ifsWordComp` on the empty word `[]`. -/
@[simp, grind =]
lemma ifsWordComp_nil {ι X : Type*} (w : ι → X → X) :
    ifsWordComp w [] = id :=
  rfl

/-- Evaluation of `Dynamics.ifsWordComp` on a nonempty cons word `i :: u`. -/
@[simp, grind =]
lemma ifsWordComp_cons {ι X : Type*} (w : ι → X → X) (i : ι) (u : List ι) :
    ifsWordComp w (i :: u) = w i ∘ ifsWordComp w u :=
  rfl

/-- Multiplicativity of `Dynamics.ifsWordComp` under word concatenation `u ++ v`. -/
@[simp]
lemma ifsWordComp_append {ι X : Type*} (w : ι → X → X) (u v : List ι) :
    ifsWordComp w (u ++ v) = ifsWordComp w u ∘ ifsWordComp w v := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    ext x
    simp only [List.cons_append, ifsWordComp_cons, Function.comp_apply, ih]

/-- If $w : \iota \to X \to X$ is hyperbolic with contraction factor $r < 1$, then for every finite
word $u : \mathrm{List}\,\iota$, the map `Dynamics.ifsWordComp w u` is $r^{|u|}$-Lipschitz. -/
theorem lipschitzWith_ifsWordComp {ι X : Type*} [PseudoEMetricSpace X]
    {r : ℝ≥0} {w : ι → X → X} (hr : IsHyperbolicIFSWith r w) (u : List ι) :
    LipschitzWith (r ^ u.length) (ifsWordComp w u) := by
  induction u with
  | nil =>
    simpa only [ifsWordComp_nil, List.length_nil, pow_zero] using LipschitzWith.id
  | cons i u ih =>
    simpa only [ifsWordComp_cons, List.length_cons, pow_succ'] using
      (hr.lipschitzWith i).comp ih

/-- If $w : \iota \to X \to X$ is hyperbolic with contraction factor $r < 1$ on an extended metric
space $X$, then for every nonempty word $u \neq []$, `Dynamics.ifsWordComp w u` is a strict
contraction with factor $r^{|u|} < 1$. -/
theorem contractingWith_ifsWordComp {ι X : Type*} [EMetricSpace X]
    {r : ℝ≥0} {w : ι → X → X} (hr : IsHyperbolicIFSWith r w)
    {u : List ι} (hu : u ≠ []) :
    ContractingWith (r ^ u.length) (ifsWordComp w u) :=
  ⟨pow_lt_one₀ zero_le hr.lt_one (List.length_pos_iff.mpr hu).ne',
    lipschitzWith_ifsWordComp hr u⟩

/-- The unique Banach fixed point $\mathrm{Fix}(w_{i_1} \circ \cdots \circ w_{i_n})$ of the
composition `Dynamics.ifsWordComp w u` of a hyperbolic IFS $w$ along a nonempty word $u \neq []$ on
a nonempty complete metric space $X$. -/
@[expose] noncomputable def ifsWordFixedPoint {ι X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {w : ι → X → X} (hw : IsHyperbolicIFS w) {u : List ι} (hu : u ≠ []) : X :=
  ContractingWith.fixedPoint (ifsWordComp w u) (contractingWith_ifsWordComp hw.choose_spec hu)

/-- Definitional equality for `Dynamics.ifsWordFixedPoint`. -/
lemma ifsWordFixedPoint_def {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {w : ι → X → X} (hw : IsHyperbolicIFS w) {u : List ι} (hu : u ≠ []) :
    ifsWordFixedPoint hw hu =
      ContractingWith.fixedPoint (ifsWordComp w u)
        (contractingWith_ifsWordComp hw.choose_spec hu) :=
  rfl

/-- The point `Dynamics.ifsWordFixedPoint hw hu` is a fixed point of `Dynamics.ifsWordComp w u`. -/
theorem isFixedPt_ifsWordFixedPoint {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {w : ι → X → X} (hw : IsHyperbolicIFS w) {u : List ι} (hu : u ≠ []) :
    Function.IsFixedPt (ifsWordComp w u) (ifsWordFixedPoint hw hu) :=
  ContractingWith.fixedPoint_isFixedPt (contractingWith_ifsWordComp hw.choose_spec hu)

/-- Pointwise fixed-point equation for `Dynamics.ifsWordFixedPoint`. -/
@[simp, grind =]
lemma ifsWordComp_ifsWordFixedPoint {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {w : ι → X → X} (hw : IsHyperbolicIFS w) {u : List ι} (hu : u ≠ []) :
    ifsWordComp w u (ifsWordFixedPoint hw hu) = ifsWordFixedPoint hw hu :=
  isFixedPt_ifsWordFixedPoint hw hu

/-- Any fixed point of `Dynamics.ifsWordComp w u` for a nonempty word $u \neq []$ coincides with
`Dynamics.ifsWordFixedPoint hw hu`. -/
theorem eq_ifsWordFixedPoint_of_isFixedPt {ι X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {w : ι → X → X} (hw : IsHyperbolicIFS w) {u : List ι} (hu : u ≠ [])
    {x : X} (hx : Function.IsFixedPt (ifsWordComp w u) x) :
    x = ifsWordFixedPoint hw hu :=
  ContractingWith.fixedPoint_unique (contractingWith_ifsWordComp hw.choose_spec hu) hx

private lemma mapsTo_ifsWordComp_attractor {ι X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] [Finite ι] [Nonempty ι] {w : ι → X → X} (hw : IsHyperbolicIFS w) (u : List ι) :
    MapsTo (ifsWordComp w u) (hw.attractor : Set X) (hw.attractor : Set X) := by
  induction u with
  | nil =>
    intro x hx
    exact hx
  | cons i u ih =>
    intro x hx
    exact image_attractor_subset hw i (mem_image_of_mem (w i) (ih hx))

/-- Every nonempty-word fixed point `Dynamics.ifsWordFixedPoint hw hu` belongs to the self-similar
attractor `hw.attractor`. -/
theorem ifsWordFixedPoint_mem_attractor {ι X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] [Finite ι] [Nonempty ι] {w : ι → X → X} (hw : IsHyperbolicIFS w)
    {u : List ι} (hu : u ≠ []) :
    ifsWordFixedPoint hw hu ∈ (hw.attractor : Set X) := by
  obtain ⟨x₀, hx₀⟩ := hw.attractor.nonempty
  have hmaps : MapsTo (ifsWordComp w u) (hw.attractor : Set X) (hw.attractor : Set X) :=
    mapsTo_ifsWordComp_attractor hw u
  have hiter : ∀ n : ℕ, (ifsWordComp w u)^[n] x₀ ∈ (hw.attractor : Set X) := fun n ↦
    hmaps.iterate n hx₀
  exact hw.attractor.isCompact.isClosed.mem_of_tendsto
    (ContractingWith.tendsto_iterate_fixedPoint
      (contractingWith_ifsWordComp hw.choose_spec hu) x₀)
    (Eventually.of_forall hiter)

private lemma exists_word_of_mem_attractor {ι X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] [Finite ι] [Nonempty ι] {w : ι → X → X} (hw : IsHyperbolicIFS w)
    {x : X} (hx : x ∈ (hw.attractor : Set X)) :
    ∀ n : ℕ, ∃ u : List ι, u.length = n ∧
      ∃ y ∈ (hw.attractor : Set X), ifsWordComp w u y = x := by
  intro n
  induction n generalizing x with
  | zero =>
    exact ⟨[], rfl, x, hx, rfl⟩
  | succ n ih =>
    have hx' : x ∈ ⋃ i : ι, w i '' (hw.attractor : Set X) := by
      rwa [iUnion_image_attractor hw]
    rcases mem_iUnion.mp hx' with ⟨i, z, hz, rfl⟩
    rcases ih hz with ⟨u, hlen, y, hy, rfl⟩
    exact ⟨i :: u, by simp only [List.length_cons, hlen], y, hy, rfl⟩

/-- **Williams's Fixed-Point Closure Theorem (1971)**: for a finite nonempty hyperbolic IFS
$w : \iota \to X \to X$ on a nonempty complete metric space $X$, the closure of the union of fixed
points of all nonempty finite-word compositions equals the unique nonempty compact self-similar
attractor `hw.attractor`. -/
theorem closure_iUnion_ifsWordFixedPoint_eq_attractor
    {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Finite ι] [Nonempty ι] {w : ι → X → X} (hw : IsHyperbolicIFS w) :
    closure (⋃ u : {u : List ι // u ≠ []}, ({ifsWordFixedPoint hw u.property} : Set X)) =
      (hw.attractor : Set X) := by
  apply Subset.antisymm
  -- Step 1: Every nonempty-word fixed point lies in the closed attractor.
  · refine closure_minimal (iUnion_subset fun u ↦ ?_) hw.attractor.isCompact.isClosed
    rw [singleton_subset_iff]
    exact ifsWordFixedPoint_mem_attractor hw u.property
  -- Step 2: Approximate any attractor point by the fixed point of a long finite word.
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    let r : ℝ≥0 := hw.choose
    have hr : IsHyperbolicIFSWith r w := hw.choose_spec
    have hbdd : Bornology.IsBounded (hw.attractor : Set X) := hw.attractor.isCompact.isBounded
    have htend :
        Tendsto (fun n : ℕ ↦ (r : ℝ) ^ (n + 1) * Metric.diam (hw.attractor : Set X))
          atTop (𝓝 0) := by
      simpa only [Function.comp_apply, zero_mul] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg r)
          (NNReal.coe_lt_one.mpr hr.lt_one)).comp (tendsto_add_atTop_nat 1)).mul_const
          (Metric.diam (hw.attractor : Set X))
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hε)).exists
    obtain ⟨u, hlen, y, hy, hyx⟩ := exists_word_of_mem_attractor hw hx (n + 1)
    have hu : u ≠ [] := by
      intro hnil
      rw [hnil] at hlen
      exact Nat.succ_ne_zero n hlen.symm
    refine ⟨ifsWordFixedPoint hw hu, mem_iUnion.mpr ⟨⟨u, hu⟩, rfl⟩, ?_⟩
    have hdist :
        dist x (ifsWordFixedPoint hw hu) ≤
          (r : ℝ) ^ (n + 1) * Metric.diam (hw.attractor : Set X) := by
      calc dist x (ifsWordFixedPoint hw hu)
          = dist (ifsWordComp w u y) (ifsWordComp w u (ifsWordFixedPoint hw hu)) := by
            rw [hyx, ifsWordComp_ifsWordFixedPoint hw hu]
        _ ≤ ↑(r ^ u.length) * dist y (ifsWordFixedPoint hw hu) :=
            (lipschitzWith_ifsWordComp hr u).dist_le_mul y (ifsWordFixedPoint hw hu)
        _ = (r : ℝ) ^ (n + 1) * dist y (ifsWordFixedPoint hw hu) := by
            rw [hlen, NNReal.coe_pow]
        _ ≤ (r : ℝ) ^ (n + 1) * Metric.diam (hw.attractor : Set X) :=
            mul_le_mul_of_nonneg_left
              (Metric.dist_le_diam_of_mem hbdd hy (ifsWordFixedPoint_mem_attractor hw hu))
              (pow_nonneg (NNReal.coe_nonneg r) (n + 1))
    exact lt_of_le_of_lt hdist hn

/-- Specialization of Williams's fixed-point closure theorem to an $m$-branch hyperbolic IFS
$\psi : \mathrm{Fin}\,m \to X \to X$ ($m > 0$):
$\overline{\bigcup_{n \ge 1} \bigcup_{i_1, \dots, i_n} \{\mathrm{Fix}(\psi_{i_1} \circ \cdots \circ
\psi_{i_n})\}} = A_\psi$. -/
theorem closure_iUnion_ifsWordFixedPoint_fin_eq_attractor
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {m : ℕ} (hm : 0 < m) {ψ : Fin m → X → X} (hψ : IsHyperbolicIFS ψ) :
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    closure
        (⋃ (n : ℕ) (i : Fin (n + 1) → Fin m),
          ({ifsWordFixedPoint hψ
              (mt (List.ofFn_eq_nil_iff (f := i)).mp (Nat.succ_ne_zero n))} : Set X)) =
      (hψ.attractor : Set X) := by
  extract_lets
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  rw [← closure_iUnion_ifsWordFixedPoint_eq_attractor hψ]
  congr 1
  ext x
  simp only [mem_iUnion, mem_singleton_iff, Subtype.exists]
  constructor
  · rintro ⟨n, i, rfl⟩
    exact ⟨List.ofFn i, mt (List.ofFn_eq_nil_iff (f := i)).mp (Nat.succ_ne_zero n), rfl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_iff.mpr hu).ne'
    let i : Fin (n + 1) → Fin m := fun k ↦ u.get (k.cast hn.symm)
    have hi : List.ofFn i = u := by
      rw [← List.ofFn_congr hn]
      exact List.ofFn_get u
    refine ⟨n, i, ?_⟩
    exact eq_ifsWordFixedPoint_of_isFixedPt hψ _
      (by simpa only [hi] using isFixedPt_ifsWordFixedPoint hψ hu)

end WilliamsFixedPointClosure

section ComplexAffineSimilaritiesAndConjugacy

open Set TopologicalSpace

private lemma dist_mul_add_complex (a b z w : ℂ) :
    dist (a * z + b) (a * w + b) = ‖a‖ * dist z w := by
  rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← mul_sub, norm_mul]

private lemma dist_mul_conj_add_complex (a b z w : ℂ) :
    dist (a * starRingEnd ℂ z + b) (a * starRingEnd ℂ w + b) = ‖a‖ * dist z w := by
  rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← mul_sub, ← map_sub, norm_mul,
    Complex.norm_conj]

/-- Every complex affine map $z \mapsto a z + b$ on $\mathbb{C}$ is $\|a\|$-Lipschitz. -/
theorem lipschitzWith_mul_add_complex (a b : ℂ) :
    LipschitzWith (Real.toNNReal ‖a‖) (fun z : ℂ ↦ a * z + b) :=
  LipschitzWith.of_dist_le_mul fun z w ↦ by
    rw [Real.coe_toNNReal ‖a‖ (norm_nonneg a), dist_mul_add_complex]

/-- Every anti-holomorphic complex affine map $z \mapsto a \overline{z} + b$ on $\mathbb{C}$ is
$\|a\|$-Lipschitz. -/
theorem lipschitzWith_mul_conj_add_complex (a b : ℂ) :
    LipschitzWith (Real.toNNReal ‖a‖) (fun z : ℂ ↦ a * starRingEnd ℂ z + b) :=
  LipschitzWith.of_dist_le_mul fun z w ↦ by
    rw [Real.coe_toNNReal ‖a‖ (norm_nonneg a), dist_mul_conj_add_complex]

/-- For $a, b \in \mathbb{C}$ with $a \neq 0$ and $\|a\| < 1$, the holomorphic affine map
$z \mapsto a z + b$ is a contracting similarity on $\mathbb{C}$ with ratio $\|a\|$. -/
theorem isContractingSimilarity_mul_add_complex {a : ℂ} (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1) (b : ℂ) :
    IsContractingSimilarity ‖a‖ (fun z : ℂ ↦ a * z + b) :=
  ⟨norm_pos_iff.mpr ha0, ha1, dist_mul_add_complex a b⟩

/-- For $a, b \in \mathbb{C}$ with $a \neq 0$ and $\|a\| < 1$, the anti-holomorphic affine map
$z \mapsto a \overline{z} + b$ is a contracting similarity on $\mathbb{C}$ with ratio $\|a\|$. -/
theorem isContractingSimilarity_mul_conj_add_complex {a : ℂ} (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1)
    (b : ℂ) :
    IsContractingSimilarity ‖a‖ (fun z : ℂ ↦ a * starRingEnd ℂ z + b) :=
  ⟨norm_pos_iff.mpr ha0, ha1, dist_mul_conj_add_complex a b⟩

/-- Complex scaling conjugacy of self-similar attractors: if $\psi, \varphi : \iota \to \mathbb{C}
\to \mathbb{C}$ are finite nonempty hyperbolic iterated function systems related by
$\psi_i(z) = c\,\varphi_i(z / c)$ for a nonzero complex factor $c \neq 0$, then the attractor of
$\varphi$ equals $(z \mapsto z / c)(A_\psi)$. -/
theorem attractor_eq_div_image_of_mul_conjugacy {ι : Type*} [Finite ι] [Nonempty ι]
    {ψ φ : ι → ℂ → ℂ} (hψ : IsHyperbolicIFS ψ) (hφ : IsHyperbolicIFS φ)
    {c : ℂ} (hc : c ≠ 0) (hconj : ∀ i z, ψ i z = c * φ i (z / c)) :
    (hφ.attractor : Set ℂ) = (· / c) '' (hψ.attractor : Set ℂ) := by
  let e : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ c hc
  have hsymm : ∀ z : ℂ, e.symm z = z / c := fun z ↦ by
    change c⁻¹ * z = z / c
    rw [div_eq_inv_mul]
  have he_conj : ∀ i z, ψ i z = e (φ i (e.symm z)) := fun i z ↦ by
    rw [hsymm]
    exact hconj i z
  have himg := symm_image_attractor_eq e (iUnion_image_attractor hφ) he_conj hψ
  rw [← himg]
  ext z
  simp only [mem_image, hsymm]

end ComplexAffineSimilaritiesAndConjugacy

section ConcreteWitnesses

open scoped NNReal

/-- Positive witness on $\mathbb{R}$: for the two-branch affine IFS $w_0(x) = \frac{1}{2}x$,
$w_1(x) = \frac{1}{2}x + 1$, the finite word $[0, 1]$ has unique fixed point $2/3$, which lies in
the self-similar attractor. -/
theorem ifsWordFixedPoint_halfContractionIFS_zero_one :
    ifsWordFixedPoint isHyperbolicIFS_halfContractionIFS
        (by decide : ([0, 1] : List (Fin 2)) ≠ []) = 2 / 3 ∧
      (2 / 3 : ℝ) ∈ (isHyperbolicIFS_halfContractionIFS.attractor : Set ℝ) := by
  have hu : ([0, 1] : List (Fin 2)) ≠ [] := by decide
  have hfix : Function.IsFixedPt (ifsWordComp halfContractionIFS [0, 1]) (2 / 3 : ℝ) := by
    simp only [Function.IsFixedPt, ifsWordComp_cons, ifsWordComp_nil, Function.comp_apply,
      id_eq, halfContractionIFS_apply]
    norm_num
  have hfp : ifsWordFixedPoint isHyperbolicIFS_halfContractionIFS hu = 2 / 3 :=
    (eq_ifsWordFixedPoint_of_isFixedPt isHyperbolicIFS_halfContractionIFS hu hfix).symm
  refine ⟨hfp, ?_⟩
  rw [← hfp]
  exact ifsWordFixedPoint_mem_attractor isHyperbolicIFS_halfContractionIFS hu

/-- Negative witness on $\mathbb{R}$: the empty-word composition of the two-branch identity IFS
is the identity map and therefore fails to be a strict contraction for every factor
$r \in \mathbb{R}_{\ge 0}$. -/
theorem not_contractingWith_ifsWordComp_nil :
    ∀ r : ℝ≥0, ¬ ContractingWith r (ifsWordComp identityIFS ([] : List (Fin 2))) := by
  intro r hr
  have hdist := hr.2.dist_le_mul (1 : ℝ) (0 : ℝ)
  simp only [ifsWordComp_nil, id_eq, Real.dist_eq, sub_zero, abs_one, mul_one] at hdist
  exact (NNReal.coe_lt_one.mpr hr.1).not_ge hdist

end ConcreteWitnesses

end Dynamics
