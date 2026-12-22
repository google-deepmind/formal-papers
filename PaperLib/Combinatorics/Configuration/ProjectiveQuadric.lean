module

public import PaperLib.Combinatorics.Configuration.AffinePlane
public import PaperLib.Combinatorics.Configuration.Desargues
public import PaperLib.LinearAlgebra.Projectivization.Quadric
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Projective Conics and Line-Intersection Multiplicities

This module develops non-degenerate projective conics in the Desarguesian coordinate projective
plane `PG₂(K) = (ℙ K (Fin 3 → K), ℙ K (Fin 3 → K))` over an arbitrary field `K` (including
characteristic `2`), reusing the canonical projective quadric locus
`Projectivization.projectiveQuadric` from `PaperLib.LinearAlgebra.Projectivization.Quadric`.
It proves the secant bound of at most two conic points per line, establishes existence of a
rational point and the cardinality `|K| + 1` over every finite field `K`, computes the
line-intersection multiplicity distribution (external, tangent, and secant lines), and verifies
concrete witnesses for the standard conic `x₀ x₂ - x₁²` over `ZMod 2` and `ZMod 3`. All results
use only standard Lean axioms.

## Main declarations

- `Configuration.IsNondegenerateConic`: non-degeneracy of a ternary quadratic form `Q` over any
  field `K`, with `isNondegenerateConic_def`, `isNondegenerateConic_iff`,
  `isNondegenerateConic_iff_polarBilin_nondegenerate` (for `(2 : K) ≠ 0`), and
  `isNondegenerateConic_comp_linearEquiv`.
- `Configuration.conicFinset`: finite projective zero locus of a ternary quadratic form over
  `[Finite K]` wrapping `Projectivization.projectiveQuadric Q`, with `conicFinset_def`,
  `mem_conicFinset_iff`, and `mk_mem_conicFinset_iff`.
- `Configuration.not_three_mem_projectiveQuadric_and_line`,
  `Configuration.card_conicFinset_inter_line_le_two`: no line meets a non-degenerate conic in
  three or more distinct points (valid in every characteristic).
- `Configuration.nonempty_projectiveQuadric_of_finite`, `Configuration.card_conicFinset_eq`: every
  non-degenerate conic over a finite field `K` has a rational point and exact cardinality
  `Fintype.card K + 1`.
- `Configuration.conicLineInterSize`, `Configuration.conicLineMultiplicity`,
  `Configuration.conicLineMultiplicity_eq_card_filter`,
  `Configuration.conicLineInterSize_mem_zero_one_two`,
  `Configuration.conicLineMultiplicity_zero`, `Configuration.conicLineMultiplicity_one`,
  `Configuration.conicLineMultiplicity_two`: every line meets a non-degenerate conic in `0`, `1`,
  or `2` points, with `(q² - q) / 2` external lines, `q + 1` tangent lines, and `(q² + q) / 2`
  secant lines.
- `Configuration.stdConic`, `Configuration.isNondegenerateConic_stdConic`,
  `Configuration.stdConic_zmod_two_witness`, `Configuration.stdConic_zmod_three_witness`:
  canonical non-degenerate conic `v 0 * v 2 - v 1 ^ 2` across all characteristics and concrete
  finite-field witnesses over `ZMod 2` and `ZMod 3`.

## References

* Goldwyn Millar, Michel Kulhandjian, Ayse Alaca, Saban Alaca, Claude D'Amours, et al.,
  *Low-Density Spreading Design Based on an Algebraic Scheme for NOMA Systems*, arXiv:2201.00204
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Configuration

open scoped LinearAlgebra.Projectivization Matrix

section BasicHelpers

variable {K : Type*} [Field K]

private lemma mem_line_iff_dotProduct {p l : ℙ K (Fin 3 → K)} :
    p ∈ l ↔ p.rep ⬝ᵥ l.rep = 0 := by
  have hp := Projectivization.mk_rep p
  have hl := Projectivization.mk_rep l
  conv_lhs => rw [← hp, ← hl]
  rw [ofField.mem_iff, Projectivization.orthogonal_mk]

private lemma mk_mem_line_iff_dotProduct {v : Fin 3 → K} (hv : v ≠ 0) {l : ℙ K (Fin 3 → K)} :
    Projectivization.mk K v hv ∈ l ↔ v ⬝ᵥ l.rep = 0 := by
  have hl := Projectivization.mk_rep l
  conv_lhs => rw [← hl]
  rw [ofField.mem_iff, Projectivization.orthogonal_mk]

private lemma mem_mk_line_iff_dotProduct {p : ℙ K (Fin 3 → K)} {w : Fin 3 → K} (hw : w ≠ 0) :
    p ∈ Projectivization.mk K w hw ↔ p.rep ⬝ᵥ w = 0 := by
  have hp := Projectivization.mk_rep p
  conv_lhs => rw [← hp]
  rw [ofField.mem_iff, Projectivization.orthogonal_mk]

private lemma mk_mem_mk_iff_dotProduct {v w : Fin 3 → K} (hv : v ≠ 0) (hw : w ≠ 0) :
    Projectivization.mk K v hv ∈ Projectivization.mk K w hw ↔ v ⬝ᵥ w = 0 := by
  rw [ofField.mem_iff, Projectivization.orthogonal_mk]

private lemma eq_of_rep_eq_smul {p q : ℙ K (Fin 3 → K)} {a : K} (ha : a • q.rep = p.rep) :
    p = q := by
  rw [← Projectivization.mk_rep p, ← Projectivization.mk_rep q,
    Projectivization.mk_eq_mk_iff']
  exact ⟨a, ha⟩

private def dotLinear (n : Fin 3 → K) : (Fin 3 → K) →ₗ[K] K where
  toFun v := v ⬝ᵥ n
  map_add' u v := add_dotProduct u v n
  map_smul' a v := by simp [smul_dotProduct]

private lemma finrank_ker_dotLinear {n : Fin 3 → K} (hn : n ≠ 0) :
    Module.finrank K (LinearMap.ker (dotLinear n)) = 2 := by
  classical
  have hne : ∃ i : Fin 3, n i ≠ 0 := by
    by_contra h
    push Not at h
    exact hn (funext h)
  obtain ⟨i, hi⟩ := hne
  have htop : LinearMap.range (dotLinear n) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    refine ⟨Pi.single i (x * (n i)⁻¹), ?_⟩
    simp [dotLinear, dotProduct, Pi.single_apply, hi]
  have hrk := LinearMap.finrank_range_add_finrank_ker (dotLinear n)
  rw [htop, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
  omega

private lemma exists_dotProduct_eq_one {n : Fin 3 → K} (hn : n ≠ 0) :
    ∃ u : Fin 3 → K, u ⬝ᵥ n = 1 := by
  classical
  have hne : ∃ i : Fin 3, n i ≠ 0 := by
    by_contra h
    push Not at h
    exact hn (funext h)
  obtain ⟨i, hi⟩ := hne
  exact ⟨Pi.single i (n i)⁻¹, by simp [dotProduct, Pi.single_apply, hi]⟩

private lemma polar_add_smul (Q : QuadraticForm K (Fin 3 → K)) (a b : K) (u v : Fin 3 → K) :
    Q (a • u + b • v) = a ^ 2 * Q u + b ^ 2 * Q v + a * b * QuadraticMap.polar Q u v := by
  rw [QuadraticMap.map_add Q, Q.map_smul, Q.map_smul,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right]
  simp [sq, smul_eq_mul, mul_assoc]

private lemma polar_self_eq_two_mul (Q : QuadraticForm K (Fin 3 → K)) (v : Fin 3 → K) :
    QuadraticMap.polar Q v v = (2 : K) * Q v := by
  rw [QuadraticMap.polar_self]
  simp [two_smul, two_mul]

private lemma exists_ne_zero_of_finrank_pos {V : Type*} [AddCommGroup V] [Module K V]
    {S : Submodule K V} (hpos : 0 < Module.finrank K S) :
    ∃ v ∈ S, v ≠ 0 := by
  have hne : S ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hpos
    omega
  obtain ⟨v, hv, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨v, hv, hvne⟩

private lemma exists_ne_zero_ker_pair (f g : (Fin 3 → K) →ₗ[K] K) :
    ∃ v : Fin 3 → K, v ≠ 0 ∧ f v = 0 ∧ g v = 0 := by
  let ψ : (Fin 3 → K) →ₗ[K] K × K := f.prod g
  have hrk := LinearMap.finrank_range_add_finrank_ker ψ
  have hle : Module.finrank K (LinearMap.range ψ) ≤ Module.finrank K (K × K) :=
    Submodule.finrank_le _
  rw [Module.finrank_prod, Module.finrank_self] at hle
  rw [Module.finrank_fin_fun] at hrk
  have hker : 0 < Module.finrank K (LinearMap.ker ψ) := by omega
  obtain ⟨v, hv, hv0⟩ := exists_ne_zero_of_finrank_pos hker
  exact ⟨v, hv0, congr_arg Prod.fst (LinearMap.mem_ker.mp hv),
    congr_arg Prod.snd (LinearMap.mem_ker.mp hv)⟩

private lemma polarBilin_eq_zero_iff (Q : QuadraticForm K (Fin 3 → K)) :
    Q.polarBilin = 0 ↔ ∀ x y : Fin 3 → K, QuadraticMap.polar Q x y = 0 := by
  constructor
  · intro h x y
    rw [← Q.polarBilin_apply_apply, h]
    simp
  · intro h
    ext x y
    simpa [Q.polarBilin_apply_apply] using h (Pi.single x 1) (Pi.single y 1)

private lemma polar_comp_apply (Q : QuadraticForm K (Fin 3 → K))
    (f : (Fin 3 → K) →ₗ[K] (Fin 3 → K)) (x y : Fin 3 → K) :
    QuadraticMap.polar (Q.comp f) x y = QuadraticMap.polar Q (f x) (f y) := by
  simp [QuadraticMap.polar]

end BasicHelpers

section NondegenerateConic

variable {K : Type*} [Field K]

/-- A ternary quadratic form `Q` over a field `K` defines a *non-degenerate projective conic* if
its polar bilinear form is nonzero and its singular radical
`{v | Q v = 0 ∧ ∀ w, QuadraticMap.polar Q v w = 0}` is trivial. This definition is uniform across
all characteristics, including characteristic `2`. -/
def IsNondegenerateConic (Q : QuadraticForm K (Fin 3 → K)) : Prop :=
  Q.polarBilin ≠ 0 ∧
    ∀ v : Fin 3 → K, (∀ w : Fin 3 → K, QuadraticMap.polar Q v w = 0) → Q v = 0 → v = 0

/-- Definitional unfolding of `Configuration.IsNondegenerateConic`. -/
lemma isNondegenerateConic_def (Q : QuadraticForm K (Fin 3 → K)) :
    IsNondegenerateConic Q =
      (Q.polarBilin ≠ 0 ∧
        ∀ v : Fin 3 → K, (∀ w : Fin 3 → K, QuadraticMap.polar Q v w = 0) → Q v = 0 → v = 0) := by
  rfl

/-- Explicit characterization of `Configuration.IsNondegenerateConic`. -/
@[simp, grind =] lemma isNondegenerateConic_iff {Q : QuadraticForm K (Fin 3 → K)} :
    IsNondegenerateConic Q ↔
      Q.polarBilin ≠ 0 ∧
        ∀ v : Fin 3 → K, (∀ w : Fin 3 → K, QuadraticMap.polar Q v w = 0) → Q v = 0 → v = 0 := by
  rfl

/-- When `(2 : K) ≠ 0`, a ternary quadratic form defines a non-degenerate conic if and only if
its polar bilinear form is non-degenerate. -/
theorem isNondegenerateConic_iff_polarBilin_nondegenerate {Q : QuadraticForm K (Fin 3 → K)}
    (h2 : (2 : K) ≠ 0) :
    IsNondegenerateConic Q ↔
      ∀ v : Fin 3 → K, (∀ w : Fin 3 → K, QuadraticMap.polar Q v w = 0) → v = 0 := by
  rw [isNondegenerateConic_iff]
  constructor
  · intro hQ v hv
    have hvv : QuadraticMap.polar Q v v = 0 := hv v
    rw [polar_self_eq_two_mul] at hvv
    have hQv : Q v = 0 := (mul_eq_zero.mp hvv).resolve_left h2
    exact hQ.2 v hv hQv
  · intro h
    refine ⟨?_, fun v hv _ ↦ h v hv⟩
    intro h0
    have hv : (![1, 0, 0] : Fin 3 → K) = 0 :=
      h ![1, 0, 0] (fun w ↦ (polarBilin_eq_zero_iff Q).mp h0 _ w)
    have h1 : (1 : K) = 0 := by simpa using congr_fun hv 0
    exact one_ne_zero h1

/-- Non-degeneracy of a conic is invariant under invertible linear changes of coordinates. -/
theorem isNondegenerateConic_comp_linearEquiv (Q : QuadraticForm K (Fin 3 → K))
    (e : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K)) :
    IsNondegenerateConic (Q.comp e.toLinearMap) ↔ IsNondegenerateConic Q := by
  simp only [isNondegenerateConic_iff, ne_eq, polarBilin_eq_zero_iff, polar_comp_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h0 ↦ h1 (fun x y ↦ h0 (e x) (e y)), fun v hv hQv ↦ ?_⟩
    have hev : e.symm v = 0 := by
      refine h2 (e.symm v) (fun w ↦ ?_) ?_
      · simpa using hv (e w)
      · simpa using hQv
    simpa using congr_arg e hev
  · rintro ⟨h1, h2⟩
    refine ⟨fun h0 ↦ h1 (fun x y ↦ ?_), fun v hv hQv ↦ ?_⟩
    · simpa using h0 (e.symm x) (e.symm y)
    · have hev : e v = 0 := h2 (e v) (fun w ↦ by simpa using hv (e.symm w)) hQv
      exact e.map_eq_zero_iff.mp hev

end NondegenerateConic

section ConicSetAndFinset

variable {K : Type*} [Field K]

/-- Over a finite field `K`, the projective zero locus `Projectivization.projectiveQuadric Q` as a
`Finset`. -/
noncomputable def conicFinset [Finite K] (Q : QuadraticForm K (Fin 3 → K)) :
    Finset (ℙ K (Fin 3 → K)) :=
  (Set.toFinite (Projectivization.projectiveQuadric Q)).toFinset

/-- Definitional unfolding of `Configuration.conicFinset`. -/
lemma conicFinset_def [Finite K] (Q : QuadraticForm K (Fin 3 → K)) :
    conicFinset Q = (Set.toFinite (Projectivization.projectiveQuadric Q)).toFinset := by rfl

/-- Membership characterization for `Configuration.conicFinset`. -/
@[simp, grind =] lemma mem_conicFinset_iff [Finite K] {Q : QuadraticForm K (Fin 3 → K)}
    {p : ℙ K (Fin 3 → K)} :
    p ∈ conicFinset Q ↔ p ∈ Projectivization.projectiveQuadric Q := by
  rw [conicFinset_def, Set.Finite.mem_toFinset]

/-- Representative-independent membership test for `Configuration.conicFinset`. -/
@[grind =] lemma mk_mem_conicFinset_iff [Finite K] {Q : QuadraticForm K (Fin 3 → K)}
    {v : Fin 3 → K} (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ conicFinset Q ↔ Q v = 0 := by
  rw [mem_conicFinset_iff, Projectivization.mk_mem_projectiveQuadric_iff]

end ConicSetAndFinset

section SecantBound

variable {K : Type*} [Field K]

/-- No line in `PG₂(K)` can contain three pairwise distinct points of a non-degenerate conic.
This holds over every field `K`, regardless of characteristic. -/
theorem not_three_mem_projectiveQuadric_and_line {Q : QuadraticForm K (Fin 3 → K)}
    (hQ : IsNondegenerateConic Q) {p₁ p₂ p₃ l : ℙ K (Fin 3 → K)}
    (hp₁ : p₁ ∈ Projectivization.projectiveQuadric Q)
    (hp₂ : p₂ ∈ Projectivization.projectiveQuadric Q)
    (hp₃ : p₃ ∈ Projectivization.projectiveQuadric Q)
    (hl₁ : p₁ ∈ l) (hl₂ : p₂ ∈ l) (hl₃ : p₃ ∈ l)
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃) : False := by
  set u₁ := p₁.rep
  set u₂ := p₂.rep
  set u₃ := p₃.rep
  set n := l.rep
  set W : Submodule K (Fin 3 → K) := LinearMap.ker (dotLinear n)
  have hu₁W : u₁ ∈ W := LinearMap.mem_ker.mpr (mem_line_iff_dotProduct.mp hl₁)
  have hu₂W : u₂ ∈ W := LinearMap.mem_ker.mpr (mem_line_iff_dotProduct.mp hl₂)
  have hu₃W : u₃ ∈ W := LinearMap.mem_ker.mpr (mem_line_iff_dotProduct.mp hl₃)
  have hli : LinearIndependent K ![u₁, u₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • u₁ + g 1 • u₂ = 0 := by
      simpa [Fin.sum_univ_two] using hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      have hsm : (-(g 1)⁻¹ * g 0) • u₁ = u₂ := by
        have h1' : g 1 • u₂ = (-g 0) • u₁ := by
          rw [neg_smul]
          exact eq_neg_of_add_eq_zero_right hsum
        calc (-(g 1)⁻¹ * g 0) • u₁ = (g 1)⁻¹ • ((-g 0) • u₁) := by
              rw [smul_smul]; ring_nf
          _ = (g 1)⁻¹ • (g 1 • u₂) := by rw [← h1']
          _ = u₂ := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
      exact h₁₂ (eq_of_rep_eq_smul hsm).symm
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right p₁.rep_ne_zero
    intro i
    fin_cases i <;> assumption
  have hspan_le : Submodule.span K (Set.range ![u₁, u₂]) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hu₁W
    · exact hu₂W
  have hspan_eq : Submodule.span K (Set.range ![u₁, u₂]) = W := by
    apply Submodule.eq_of_le_of_finrank_eq hspan_le
    rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_ker_dotLinear l.rep_ne_zero]
  have hmem_span : ∀ w ∈ W, ∃ a b : K, a • u₁ + b • u₂ = w := by
    intro w hw
    rw [← hspan_eq, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨c, hc⟩ := hw
    exact ⟨c 0, c 1, by simpa [Fin.sum_univ_two] using hc⟩
  obtain ⟨a, b, hab⟩ := hmem_span u₃ hu₃W
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at hab
    exact h₂₃ (eq_of_rep_eq_smul hab).symm
  have hb : b ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hab
    exact h₁₃ (eq_of_rep_eq_smul hab).symm
  have hQ₁ : Q u₁ = 0 := Projectivization.mem_projectiveQuadric_iff_rep.mp hp₁
  have hQ₂ : Q u₂ = 0 := Projectivization.mem_projectiveQuadric_iff_rep.mp hp₂
  have hQ₃ : Q u₃ = 0 := Projectivization.mem_projectiveQuadric_iff_rep.mp hp₃
  have hpol₁₂ : QuadraticMap.polar Q u₁ u₂ = 0 := by
    have h0 := hQ₃
    rw [← hab, polar_add_smul, hQ₁, hQ₂] at h0
    simp only [mul_zero, add_zero, zero_add] at h0
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero ha hb)
  have hpol₁₁ : QuadraticMap.polar Q u₁ u₁ = 0 := by
    rw [polar_self_eq_two_mul, hQ₁, mul_zero]
  have hpol₂₂ : QuadraticMap.polar Q u₂ u₂ = 0 := by
    rw [polar_self_eq_two_mul, hQ₂, mul_zero]
  have hpol₂₁ : QuadraticMap.polar Q u₂ u₁ = 0 := by
    rw [QuadraticMap.polar_comm, hpol₁₂]
  have hQ_W : ∀ w ∈ W, Q w = 0 := by
    intro w hw
    obtain ⟨c, d, rfl⟩ := hmem_span w hw
    rw [polar_add_smul, hQ₁, hQ₂, hpol₁₂]
    simp
  have hpol_W : ∀ v ∈ W, ∀ w ∈ W, QuadraticMap.polar Q v w = 0 := by
    intro v hv w hw
    obtain ⟨c, d, rfl⟩ := hmem_span v hv
    obtain ⟨c', d', rfl⟩ := hmem_span w hw
    simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_add_right,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
      hpol₁₁, hpol₁₂, hpol₂₁, hpol₂₂, smul_zero, add_zero]
  obtain ⟨u₀, hu₀⟩ := exists_dotProduct_eq_one l.rep_ne_zero
  let φ : W →ₗ[K] K := (Q.polarBilin.flip u₀).comp W.subtype
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  have hle : Module.finrank K (LinearMap.range φ) ≤ Module.finrank K K := Submodule.finrank_le _
  rw [Module.finrank_self] at hle
  rw [finrank_ker_dotLinear l.rep_ne_zero] at hrk
  have hker : 0 < Module.finrank K (LinearMap.ker φ) := by omega
  obtain ⟨⟨v, hvW⟩, hvker, hvne⟩ := exists_ne_zero_of_finrank_pos hker
  have hv0 : v ≠ 0 := fun h ↦ hvne (Subtype.ext h)
  have hvu₀ : QuadraticMap.polar Q v u₀ = 0 := by
    have := LinearMap.mem_ker.mp hvker
    simpa [φ, LinearMap.flip_apply, Q.polarBilin_apply_apply] using this
  have hv_all : ∀ w : Fin 3 → K, QuadraticMap.polar Q v w = 0 := by
    intro w
    set t : K := w ⬝ᵥ n
    have hwW : w - t • u₀ ∈ W := by
      change (w - t • u₀) ⬝ᵥ n = 0
      rw [sub_dotProduct, smul_dotProduct, hu₀, smul_eq_mul, mul_one, sub_self]
    have hw_eq : w = t • u₀ + (w - t • u₀) := by abel
    rw [hw_eq, QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, hvu₀,
      hpol_W v hvW (w - t • u₀) hwW]
    simp
  exact hv0 ((isNondegenerateConic_iff.mp hQ).2 v hv_all (hQ_W v hvW))

/-- Over a finite field `K`, every line intersects a non-degenerate conic in at most `2` points. -/
theorem card_conicFinset_inter_line_le_two [Finite K] {Q : QuadraticForm K (Fin 3 → K)}
    (hQ : IsNondegenerateConic Q) (l : ℙ K (Fin 3 → K)) [DecidablePred (· ∈ l)] :
    ((conicFinset Q).filter (· ∈ l)).card ≤ 2 := by
  by_contra h
  push Not at h
  obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h₁₂, h₁₃, h₂₃⟩ := Finset.two_lt_card.mp h
  rw [Finset.mem_filter, mem_conicFinset_iff] at hp₁ hp₂ hp₃
  exact not_three_mem_projectiveQuadric_and_line hQ hp₁.1 hp₂.1 hp₃.1 hp₁.2 hp₂.2 hp₃.2
    h₁₂ h₁₃ h₂₃

end SecantBound

section ExistenceOverFiniteField

variable {K : Type*} [Field K]

private lemma card_add_one_le_two_mul_card_image_quad [Fintype K] [DecidableEq K]
    (α β : K) (hα : α ≠ 0) :
    Fintype.card K + 1 ≤ 2 * (Finset.univ.image (fun x : K ↦ α * x ^ 2 + β)).card := by
  let f : K → K := fun x ↦ α * x ^ 2 + β
  set S : Finset K := Finset.univ.image f
  have hβ : β ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp [f]⟩
  have hsum : Fintype.card K = ∑ y ∈ S, (Finset.univ.filter (fun x ↦ f x = y)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise
      (fun x _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ x))
  have hfibβ : (Finset.univ.filter (fun x ↦ f x = β)).card = 1 := by
    have hset : Finset.univ.filter (fun x ↦ f x = β) = {0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, f]
      constructor
      · intro hx
        have hx' : α * x ^ 2 = 0 := by simpa using congr_arg (· - β) hx
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hx').resolve_left hα)
      · rintro rfl
        simp
    rw [hset, Finset.card_singleton]
  have hfib_le : ∀ y ∈ S.erase β, (Finset.univ.filter (fun x ↦ f x = y)).card ≤ 2 := by
    intro y hy
    obtain ⟨x₀, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hy)
    have hsub : Finset.univ.filter (fun x ↦ f x = f x₀) ⊆ {x₀, -x₀} := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f] at hx
      have hsq : x ^ 2 = x₀ ^ 2 := by
        have h1 : α * x ^ 2 = α * x₀ ^ 2 := by simpa using congr_arg (· - β) hx
        exact mul_left_cancel₀ hα h1
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hsplit := Finset.add_sum_erase S (fun y ↦ (Finset.univ.filter (fun x ↦ f x = y)).card) hβ
  have hbound : ∑ y ∈ S.erase β, (Finset.univ.filter (fun x ↦ f x = y)).card ≤
      ∑ _y ∈ S.erase β, 2 := Finset.sum_le_sum hfib_le
  rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hβ] at hbound
  have hSpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨β, hβ⟩
  rw [hsum, ← hsplit, hfibβ]
  omega

/-- Every non-degenerate conic over a finite field `K` has at least one rational point. -/
theorem nonempty_projectiveQuadric_of_finite [Finite K] {Q : QuadraticForm K (Fin 3 → K)}
    (hQ : IsNondegenerateConic Q) : (Projectivization.projectiveQuadric Q).Nonempty := by
  classical
  have hQ' := isNondegenerateConic_iff.mp hQ
  by_cases h2 : (2 : K) = 0
  · have hne : ∃ u v : Fin 3 → K, QuadraticMap.polar Q u v ≠ 0 := by
      by_contra h
      push Not at h
      exact hQ'.1 ((polarBilin_eq_zero_iff Q).mpr h)
    obtain ⟨u, e₂, huv⟩ := hne
    set e₁ : Fin 3 → K := (QuadraticMap.polar Q u e₂)⁻¹ • u
    have h12 : QuadraticMap.polar Q e₁ e₂ = 1 := by
      simp [e₁, QuadraticMap.polar_smul_left, smul_eq_mul, inv_mul_cancel₀ huv]
    have h21 : QuadraticMap.polar Q e₂ e₁ = 1 := by rw [QuadraticMap.polar_comm, h12]
    have halt : ∀ v : Fin 3 → K, QuadraticMap.polar Q v v = 0 := fun v ↦ by
      rw [polar_self_eq_two_mul, h2, zero_mul]
    obtain ⟨n, hn0, hn1, hn2⟩ :=
      exists_ne_zero_ker_pair (Q.polarBilin.flip e₁) (Q.polarBilin.flip e₂)
    have hn1' : QuadraticMap.polar Q n e₁ = 0 := by
      simpa [LinearMap.flip_apply, Q.polarBilin_apply_apply] using hn1
    have hn2' : QuadraticMap.polar Q n e₂ = 0 := by
      simpa [LinearMap.flip_apply, Q.polarBilin_apply_apply] using hn2
    have hli : LinearIndependent K ![n, e₁, e₂] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum : g 0 • n + g 1 • e₁ + g 2 • e₂ = 0 := by
        simpa [Fin.sum_univ_three, add_assoc] using hg
      have hg1 : g 1 = 0 := by
        have h := congr_arg (fun w ↦ QuadraticMap.polar Q w e₂) hsum
        simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
          hn2', h12, halt e₂, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero,
          QuadraticMap.polar_zero_left] at h
        exact h
      have hg2 : g 2 = 0 := by
        have h := congr_arg (fun w ↦ QuadraticMap.polar Q w e₁) hsum
        simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
          hn1', halt e₁, h21, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero,
          QuadraticMap.polar_zero_left] at h
        exact h
      have hg0 : g 0 = 0 := by
        rw [hg1, hg2, zero_smul, zero_smul, add_zero, add_zero] at hsum
        exact (smul_eq_zero.mp hsum).resolve_right hn0
      intro i
      fin_cases i <;> assumption
    have hspan_top : Submodule.span K (Set.range ![n, e₁, e₂]) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun])
    have hn_rad : ∀ w : Fin 3 → K, QuadraticMap.polar Q n w = 0 := by
      intro w
      have hw : w ∈ Submodule.span K (Set.range ![n, e₁, e₂]) := by
        rw [hspan_top]; exact Submodule.mem_top
      rw [Submodule.mem_span_range_iff_exists_fun] at hw
      obtain ⟨c, rfl⟩ := hw
      have hw_eq : ∑ i : Fin 3, c i • ![n, e₁, e₂] i = c 0 • n + c 1 • e₁ + c 2 • e₂ := by
        simp [Fin.sum_univ_three]
      rw [hw_eq]
      simp only [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
        halt n, hn1', hn2', smul_zero, add_zero]
    have hQn : Q n ≠ 0 := fun h0 ↦ hn0 (hQ'.2 n hn_rad h0)
    have hsq_inj : Function.Injective (fun x : K ↦ x ^ 2) := by
      intro x y hxy
      dsimp only at hxy
      have hsub : (x - y) ^ 2 = 0 := by
        calc (x - y) ^ 2 = x ^ 2 - (2 : K) * x * y + y ^ 2 := by ring
          _ = x ^ 2 + y ^ 2 := by rw [h2]; ring
          _ = (2 : K) * y ^ 2 := by rw [hxy]; ring
          _ = 0 := by rw [h2, zero_mul]
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
    obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.mp hsq_inj) (-(Q e₁) / Q n)
    dsimp only at hx
    set v : Fin 3 → K := x • n + e₁
    have hv : v ≠ 0 := by
      intro h0
      have h := congr_arg (fun w ↦ QuadraticMap.polar Q w e₂) h0
      simp only [v, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
        hn2', h12, smul_zero, zero_add, QuadraticMap.polar_zero_left] at h
      exact one_ne_zero h
    have hQv : Q v = 0 := by
      have hv' : v = x • n + (1 : K) • e₁ := by simp [v]
      rw [hv', polar_add_smul, hn1', hx]
      field_simp [hQn]
      ring
    exact ⟨Projectivization.mk K v hv,
      (Projectivization.mk_mem_projectiveQuadric_iff hv).mpr hQv⟩
  · by_cases hzero : ∃ v : Fin 3 → K, v ≠ 0 ∧ Q v = 0
    · obtain ⟨v, hv, hQv⟩ := hzero
      exact ⟨Projectivization.mk K v hv,
        (Projectivization.mk_mem_projectiveQuadric_iff hv).mpr hQv⟩
    · exfalso
      push Not at hzero
      set e₀ : Fin 3 → K := ![1, 0, 0]
      have he₀ : e₀ ≠ 0 := by
        intro h
        have h1 : (1 : K) = 0 := by simpa [e₀] using congr_fun h 0
        exact one_ne_zero h1
      have hQ₀ : Q e₀ ≠ 0 := hzero e₀ he₀
      have hker₁ : 0 < Module.finrank K (LinearMap.ker (Q.polarBilin e₀)) := by
        have hrk := LinearMap.finrank_range_add_finrank_ker (Q.polarBilin e₀)
        have hle : Module.finrank K (LinearMap.range (Q.polarBilin e₀)) ≤ Module.finrank K K :=
          Submodule.finrank_le _
        rw [Module.finrank_self] at hle
        rw [Module.finrank_fin_fun] at hrk
        omega
      obtain ⟨e₁, he₁ker, he₁⟩ := exists_ne_zero_of_finrank_pos hker₁
      have h01 : QuadraticMap.polar Q e₀ e₁ = 0 := by
        simpa [Q.polarBilin_apply_apply] using LinearMap.mem_ker.mp he₁ker
      have hQ₁ : Q e₁ ≠ 0 := hzero e₁ he₁
      obtain ⟨e₂, he₂, h02, h12⟩ := exists_ne_zero_ker_pair (Q.polarBilin e₀) (Q.polarBilin e₁)
      have h02' : QuadraticMap.polar Q e₀ e₂ = 0 := by simpa [Q.polarBilin_apply_apply] using h02
      have h12' : QuadraticMap.polar Q e₁ e₂ = 0 := by simpa [Q.polarBilin_apply_apply] using h12
      have hQ₂ : Q e₂ ≠ 0 := hzero e₂ he₂
      have : Fintype K := Fintype.ofFinite K
      set S₁ := Finset.univ.image (fun x : K ↦ Q e₀ * x ^ 2 + 0)
      set S₂ := Finset.univ.image (fun y : K ↦ (-Q e₁) * y ^ 2 + (-Q e₂))
      have hS₁ := card_add_one_le_two_mul_card_image_quad (Q e₀) 0 hQ₀
      have hS₂ := card_add_one_le_two_mul_card_image_quad (-Q e₁) (-Q e₂) (neg_ne_zero.mpr hQ₁)
      have hunion : (S₁ ∪ S₂).card ≤ Fintype.card K := by
        rw [← Finset.card_univ]
        exact Finset.card_le_card (Finset.subset_univ _)
      have hinter : 0 < (S₁ ∩ S₂).card := by
        have hadd := Finset.card_union_add_card_inter S₁ S₂
        change Fintype.card K + 1 ≤ 2 * S₁.card at hS₁
        change Fintype.card K + 1 ≤ 2 * S₂.card at hS₂
        omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hinter
      rw [Finset.mem_inter] at hz
      obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hz.1
      obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hz.2
      set v : Fin 3 → K := x • e₀ + y • e₁ + e₂
      have hv : v ≠ 0 := by
        intro h0
        have h := congr_arg (fun w ↦ QuadraticMap.polar Q w e₂) h0
        simp only [v, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
          h02', h12', polar_self_eq_two_mul, smul_zero, zero_add,
          QuadraticMap.polar_zero_left] at h
        exact mul_ne_zero h2 hQ₂ h
      have hQv : Q v = 0 := by
        have hpol_xy_2 : QuadraticMap.polar Q (x • e₀ + y • e₁) e₂ = 0 := by
          simp [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, h02', h12']
        rw [show v = (x • e₀ + y • e₁) + e₂ from rfl, QuadraticMap.map_add Q,
          polar_add_smul, h01, hpol_xy_2]
        have hxy : Q e₀ * x ^ 2 = (-Q e₁) * y ^ 2 + (-Q e₂) := by
          simpa using hx.trans hy.symm
        linear_combination hxy
      exact hzero v hv hQv

end ExistenceOverFiniteField

section StereographicAndCardinality

variable {K : Type*} [Field K]

private lemma tangent_line_exists {Q : QuadraticForm K (Fin 3 → K)}
    (hQ : IsNondegenerateConic Q) {p₀ : ℙ K (Fin 3 → K)}
    (hp₀ : p₀ ∈ Projectivization.projectiveQuadric Q) :
    ∃ l₀ : ℙ K (Fin 3 → K),
      (∀ p : ℙ K (Fin 3 → K), p ∈ l₀ ↔ QuadraticMap.polar Q p₀.rep p.rep = 0) ∧
      p₀ ∈ l₀ ∧
      ∀ p ∈ Projectivization.projectiveQuadric Q, p ∈ l₀ → p = p₀ := by
  classical
  set v₀ := p₀.rep
  set t₀ : Fin 3 → K := fun i ↦ QuadraticMap.polar Q v₀ (Pi.single i 1)
  have hdot : ∀ w : Fin 3 → K, w ⬝ᵥ t₀ = QuadraticMap.polar Q v₀ w := by
    intro w
    have hw : w = ∑ i : Fin 3, w i • Pi.single i (1 : K) := by
      ext j; simp [Pi.single_apply]
    conv_rhs => rw [hw]
    rw [← Q.polarBilin_apply_apply, map_sum]
    simp [dotProduct, t₀, Q.polarBilin_apply_apply, smul_eq_mul]
  have ht₀ : t₀ ≠ 0 := by
    intro h0
    have hall : ∀ w : Fin 3 → K, QuadraticMap.polar Q v₀ w = 0 := fun w ↦ by
      rw [← hdot w, h0, dotProduct_zero]
    exact p₀.rep_ne_zero ((isNondegenerateConic_iff.mp hQ).2 v₀ hall
      (Projectivization.mem_projectiveQuadric_iff_rep.mp hp₀))
  let l₀ : ℙ K (Fin 3 → K) := Projectivization.mk K t₀ ht₀
  have hmem : ∀ p : ℙ K (Fin 3 → K), p ∈ l₀ ↔ QuadraticMap.polar Q v₀ p.rep = 0 := fun p ↦ by
    rw [mem_mk_line_iff_dotProduct ht₀, hdot]
  have hp₀l₀ : p₀ ∈ l₀ := by
    rw [hmem, polar_self_eq_two_mul, Projectivization.mem_projectiveQuadric_iff_rep.mp hp₀,
      mul_zero]
  refine ⟨l₀, hmem, hp₀l₀, fun p hp hpl₀ ↦ ?_⟩
  by_contra hne
  set w := p.rep
  have hpol : QuadraticMap.polar Q v₀ w = 0 := (hmem p).mp hpl₀
  have hsum_ne : v₀ + w ≠ 0 := by
    intro h0
    have hw_eq : (-1 : K) • v₀ = w := by
      rw [neg_smul, one_smul]
      exact (eq_neg_of_add_eq_zero_right h0).symm
    exact hne (eq_of_rep_eq_smul hw_eq)
  let p₁ : ℙ K (Fin 3 → K) := Projectivization.mk K (v₀ + w) hsum_ne
  have hp₁c : p₁ ∈ Projectivization.projectiveQuadric Q := by
    rw [Projectivization.mk_mem_projectiveQuadric_iff, QuadraticMap.map_add Q,
      Projectivization.mem_projectiveQuadric_iff_rep.mp hp₀,
      Projectivization.mem_projectiveQuadric_iff_rep.mp hp, hpol]
    simp
  have hp₁l₀ : p₁ ∈ l₀ := by
    rw [mk_mem_mk_iff_dotProduct hsum_ne ht₀, hdot, QuadraticMap.polar_add_right,
      polar_self_eq_two_mul, Projectivization.mem_projectiveQuadric_iff_rep.mp hp₀, hpol]
    simp
  have h₁₀ : p₁ ≠ p₀ := by
    intro h
    rw [← Projectivization.mk_rep p₀, Projectivization.mk_eq_mk_iff'] at h
    obtain ⟨c, hc⟩ := h
    have hw_eq : (c - 1) • v₀ = w := by
      rw [sub_smul, one_smul, hc]
      abel
    exact hne (eq_of_rep_eq_smul hw_eq)
  have h₁p : p₁ ≠ p := by
    intro h
    rw [← Projectivization.mk_rep p, Projectivization.mk_eq_mk_iff'] at h
    obtain ⟨c, hc⟩ := h
    have hv_eq : (c - 1) • w = v₀ := by
      rw [sub_smul, one_smul, hc]
      abel
    exact hne (eq_of_rep_eq_smul hv_eq).symm
  exact not_three_mem_projectiveQuadric_and_line hQ hp₀ hp hp₁c hp₀l₀ hpl₀ hp₁l₀
    (Ne.symm hne) (Ne.symm h₁₀) (Ne.symm h₁p)

private lemma exists_other_point_on_line {p₀ l : ℙ K (Fin 3 → K)} :
    ∃ q : ℙ K (Fin 3 → K), q ∈ l ∧ q ≠ p₀ := by
  set W : Submodule K (Fin 3 → K) := LinearMap.ker (dotLinear l.rep)
  have hfinW : Module.finrank K W = 2 := finrank_ker_dotLinear l.rep_ne_zero
  set L₀ : Submodule K (Fin 3 → K) := K ∙ p₀.rep
  have hfinL : Module.finrank K L₀ = 1 := finrank_span_singleton p₀.rep_ne_zero
  have hnotle : ¬ W ≤ L₀ := by
    intro hle
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨w, hwW, hwL⟩ := not_le_iff_exists_mem_notMem.mp hnotle
  have hw0 : w ≠ 0 := fun h ↦ hwL (h ▸ Submodule.zero_mem L₀)
  refine ⟨Projectivization.mk K w hw0,
    (mk_mem_line_iff_dotProduct hw0).mpr (LinearMap.mem_ker.mp hwW), ?_⟩
  intro h
  rw [← Projectivization.mk_rep p₀, Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨c, hc⟩ := h
  exact hwL (Submodule.mem_span_singleton.mpr ⟨c, hc⟩)

private lemma secant_line_exists_other_point {Q : QuadraticForm K (Fin 3 → K)}
    {p₀ l₀ l : ℙ K (Fin 3 → K)}
    (hp₀ : p₀ ∈ Projectivization.projectiveQuadric Q)
    (hl₀ : ∀ p : ℙ K (Fin 3 → K), p ∈ l₀ ↔ QuadraticMap.polar Q p₀.rep p.rep = 0)
    (hp₀l₀ : p₀ ∈ l₀) (hp₀l : p₀ ∈ l) (hne : l ≠ l₀) :
    ∃ p : ℙ K (Fin 3 → K), p ∈ Projectivization.projectiveQuadric Q ∧ p ∈ l ∧ p ≠ p₀ := by
  obtain ⟨q, hql, hqp₀⟩ := exists_other_point_on_line (p₀ := p₀) (l := l)
  set v₀ := p₀.rep
  set w := q.rep
  have hpol_ne : QuadraticMap.polar Q v₀ w ≠ 0 := by
    intro h0
    have hql₀ : q ∈ l₀ := (hl₀ q).mpr h0
    rcases Nondegenerate.eq_or_eq hp₀l hql hp₀l₀ hql₀ with heq | heq
    · exact hqp₀ heq.symm
    · exact hne heq
  set t : K := -(Q w) / QuadraticMap.polar Q v₀ w
  set u : Fin 3 → K := t • v₀ + w
  have hu0 : u ≠ 0 := by
    intro h0
    have hw_eq : (-t) • v₀ = w := by
      rw [neg_smul]
      exact (eq_neg_of_add_eq_zero_right h0).symm
    exact hqp₀ (eq_of_rep_eq_smul hw_eq)
  let p : ℙ K (Fin 3 → K) := Projectivization.mk K u hu0
  have hpc : p ∈ Projectivization.projectiveQuadric Q := by
    rw [Projectivization.mk_mem_projectiveQuadric_iff]
    have hu' : u = t • v₀ + (1 : K) • w := by simp [u]
    rw [hu', polar_add_smul, Projectivization.mem_projectiveQuadric_iff_rep.mp hp₀]
    simp only [mul_zero, zero_add, one_pow, one_mul, mul_one, t]
    field_simp [hpol_ne]
    ring
  have hpl : p ∈ l := by
    rw [mk_mem_line_iff_dotProduct hu0]
    have hv₀l : v₀ ⬝ᵥ l.rep = 0 := mem_line_iff_dotProduct.mp hp₀l
    have hwl : w ⬝ᵥ l.rep = 0 := mem_line_iff_dotProduct.mp hql
    simp [u, add_dotProduct, smul_dotProduct, hv₀l, hwl]
  have hpp₀ : p ≠ p₀ := by
    intro h
    rw [← Projectivization.mk_rep p₀, Projectivization.mk_eq_mk_iff'] at h
    obtain ⟨c, hc⟩ := h
    have hw_eq : (c - t) • v₀ = w := by
      rw [sub_smul, hc]
      simp [u]
    exact hqp₀ (eq_of_rep_eq_smul hw_eq)
  exact ⟨p, hpc, hpl, hpp₀⟩

/-- Every non-degenerate conic over a finite field `K` has exact cardinality `Fintype.card K + 1`.
-/
theorem card_conicFinset_eq [Fintype K] {Q : QuadraticForm K (Fin 3 → K)}
    (hQ : IsNondegenerateConic Q) :
    (conicFinset Q).card = Fintype.card K + 1 := by
  classical
  let this := ofField.projectivePlane K
  have : Fintype (ℙ K (Fin 3 → K)) := Fintype.ofFinite (ℙ K (Fin 3 → K))
  obtain ⟨p₀, hp₀⟩ := nonempty_projectiveQuadric_of_finite hQ
  obtain ⟨l₀, hl₀_mem, hp₀l₀, hl₀_uniq⟩ := tangent_line_exists hQ hp₀
  set P_other : Finset (ℙ K (Fin 3 → K)) := (conicFinset Q).erase p₀
  set L_p₀ : Finset (ℙ K (Fin 3 → K)) :=
    (Set.toFinite { l : ℙ K (Fin 3 → K) | p₀ ∈ l }).toFinset
  set L_sec : Finset (ℙ K (Fin 3 → K)) := L_p₀.erase l₀
  have hbij : P_other.card = L_sec.card := by
    refine Finset.card_bij
      (fun p (hp : p ∈ P_other) ↦
        HasLines.mkLine (L := ℙ K (Fin 3 → K)) (Finset.ne_of_mem_erase hp))
      ?_ ?_ ?_
    · intro p hp
      have hne : p ≠ p₀ := Finset.ne_of_mem_erase hp
      have hpc : p ∈ Projectivization.projectiveQuadric Q :=
        (mem_conicFinset_iff).mp (Finset.mem_of_mem_erase hp)
      have hax := HasLines.mkLine_ax (L := ℙ K (Fin 3 → K)) hne
      rw [Finset.mem_erase]
      refine ⟨?_, (Set.Finite.mem_toFinset _).mpr hax.2⟩
      intro heq
      rw [heq] at hax
      exact hne (hl₀_uniq p hpc hax.1)
    · intro p₁ hp₁ p₂ hp₂ heq
      have h₁ : p₁ ≠ p₀ := Finset.ne_of_mem_erase hp₁
      have h₂ : p₂ ≠ p₀ := Finset.ne_of_mem_erase hp₂
      have h₁c : p₁ ∈ Projectivization.projectiveQuadric Q :=
        (mem_conicFinset_iff).mp (Finset.mem_of_mem_erase hp₁)
      have h₂c : p₂ ∈ Projectivization.projectiveQuadric Q :=
        (mem_conicFinset_iff).mp (Finset.mem_of_mem_erase hp₂)
      have hax₁ := HasLines.mkLine_ax (L := ℙ K (Fin 3 → K)) h₁
      have hax₂ := HasLines.mkLine_ax (L := ℙ K (Fin 3 → K)) h₂
      rw [← heq] at hax₂
      by_contra h₁₂
      exact not_three_mem_projectiveQuadric_and_line hQ hp₀ h₁c h₂c hax₁.2 hax₁.1 hax₂.1
        (Ne.symm h₁) (Ne.symm h₂) h₁₂
    · intro l hl
      rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hl
      obtain ⟨p, hpc, hpl, hne⟩ :=
        secant_line_exists_other_point hp₀ hl₀_mem hp₀l₀ hl.2 hl.1
      have hp_mem : p ∈ P_other := Finset.mem_erase.mpr ⟨hne, (mem_conicFinset_iff).mpr hpc⟩
      refine ⟨p, hp_mem, ?_⟩
      have hax := HasLines.mkLine_ax (L := ℙ K (Fin 3 → K)) (Finset.ne_of_mem_erase hp_mem)
      rcases Nondegenerate.eq_or_eq hax.1 hax.2 hpl hl.2 with h0 | h0
      · exact (hne h0).elim
      · exact h0
  have hLp₀_card : L_p₀.card = Fintype.card K + 1 := by
    have hlc := ofField.lineCount_eq K p₀
    rw [Nat.card_eq_fintype_card] at hlc
    rw [← hlc]
    change L_p₀.card = Nat.card { l : ℙ K (Fin 3 → K) // p₀ ∈ l }
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext l
    simp [L_p₀]
  have hl₀_in : l₀ ∈ L_p₀ := (Set.Finite.mem_toFinset _).mpr hp₀l₀
  have hp₀_in : p₀ ∈ conicFinset Q := (mem_conicFinset_iff).mpr hp₀
  have hLsec : L_sec.card = Fintype.card K := by
    rw [Finset.card_erase_of_mem hl₀_in, hLp₀_card]
    omega
  have hPother : P_other.card + 1 = (conicFinset Q).card := by
    rw [Finset.card_erase_of_mem hp₀_in]
    have hpos : 1 ≤ (conicFinset Q).card := Finset.one_le_card.mpr ⟨p₀, hp₀_in⟩
    omega
  omega

end StereographicAndCardinality

section LineMultiplicities

variable {K : Type*} [Field K]

/-- Number of points of the conic `conicFinset Q` incident with a line `l` in `PG₂(K)`. -/
noncomputable def conicLineInterSize [Finite K] (Q : QuadraticForm K (Fin 3 → K))
    (l : ℙ K (Fin 3 → K)) : ℕ :=
  (@Finset.filter _ (· ∈ l) (Classical.decPred _) (conicFinset Q)).card

/-- Definitional unfolding of `Configuration.conicLineInterSize`. -/
lemma conicLineInterSize_def [Finite K] (Q : QuadraticForm K (Fin 3 → K))
    (l : ℙ K (Fin 3 → K)) :
    conicLineInterSize Q l =
      (@Finset.filter _ (· ∈ l) (Classical.decPred _) (conicFinset Q)).card := by rfl

/-- Number of lines in `PG₂(K)` intersecting the conic `conicFinset Q` in exactly `m` points. -/
noncomputable def conicLineMultiplicity [Finite K] (Q : QuadraticForm K (Fin 3 → K)) (m : ℕ) : ℕ :=
  (Set.toFinite { l : ℙ K (Fin 3 → K) | conicLineInterSize Q l = m }).toFinset.card

/-- Definitional unfolding of `Configuration.conicLineMultiplicity`. -/
lemma conicLineMultiplicity_def [Finite K] (Q : QuadraticForm K (Fin 3 → K)) (m : ℕ) :
    conicLineMultiplicity Q m =
      (Set.toFinite { l : ℙ K (Fin 3 → K) | conicLineInterSize Q l = m }).toFinset.card := by rfl

/-- Equivalence between `conicLineMultiplicity` and filtering `Finset.univ` for any explicit
`Fintype` instance on `ℙ K (Fin 3 → K)`. -/
lemma conicLineMultiplicity_eq_card_filter [Finite K] (inst : Fintype (ℙ K (Fin 3 → K)))
    (Q : QuadraticForm K (Fin 3 → K)) (m : ℕ) :
    conicLineMultiplicity Q m =
      ((@Finset.univ _ inst).filter
        (fun l : ℙ K (Fin 3 → K) ↦ conicLineInterSize Q l = m)).card := by
  let _ : Fintype (ℙ K (Fin 3 → K)) := inst
  rw [conicLineMultiplicity_def]
  congr 1
  ext l
  simp

/-- Every line meets a non-degenerate conic over a finite field in `0`, `1`, or `2` points. -/
theorem conicLineInterSize_mem_zero_one_two [Finite K] {Q : QuadraticForm K (Fin 3 → K)}
    (hQ : IsNondegenerateConic Q) (l : ℙ K (Fin 3 → K)) :
    conicLineInterSize Q l ∈ ({0, 1, 2} : Finset ℕ) := by
  have hle : conicLineInterSize Q l ≤ 2 := by
    rw [conicLineInterSize_def]
    exact @card_conicFinset_inter_line_le_two K _ _ Q hQ l (Classical.decPred _)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Number of secant lines (`conicLineInterSize Q l = 2`) to a non-degenerate conic over a finite
field `K` of cardinality `q` is `(q² + q) / 2`. -/
theorem conicLineMultiplicity_two [Fintype K] {Q : QuadraticForm K (Fin 3 → K)}
    (hQ : IsNondegenerateConic Q) :
    conicLineMultiplicity Q 2 = (Fintype.card K ^ 2 + Fintype.card K) / 2 := by
  classical
  let this := ofField.projectivePlane K
  set L₂ := (Set.toFinite { l : ℙ K (Fin 3 → K) | conicLineInterSize Q l = 2 }).toFinset
  have hbij : L₂.card = ((conicFinset Q).powersetCard 2).card := by
    refine Finset.card_bij
      (fun l _ ↦ (conicFinset Q).filter (· ∈ l))
      ?_ ?_ ?_
    · intro l hl
      rw [Set.Finite.mem_toFinset] at hl
      refine Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, ?_⟩
      simpa [conicLineInterSize_def] using hl
    · intro l₁ hl₁ l₂ hl₂ heq
      rw [Set.Finite.mem_toFinset] at hl₁
      have hcard₁ : ((conicFinset Q).filter (· ∈ l₁)).card = 2 := by
        simpa [conicLineInterSize_def] using hl₁
      obtain ⟨p₁, p₂, hne, hpair⟩ := Finset.card_eq_two.mp hcard₁
      have hp₁₁ : p₁ ∈ l₁ := (Finset.mem_filter.mp (hpair ▸ Finset.mem_insert_self p₁ {p₂})).2
      have hp₂₁ : p₂ ∈ l₁ := (Finset.mem_filter.mp
        (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂))).2
      have hpair₂ : (conicFinset Q).filter (· ∈ l₂) = {p₁, p₂} := heq.symm.trans hpair
      have hp₁₂ : p₁ ∈ l₂ := (Finset.mem_filter.mp (hpair₂ ▸ Finset.mem_insert_self p₁ {p₂})).2
      have hp₂₂ : p₂ ∈ l₂ := (Finset.mem_filter.mp
        (hpair₂ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂))).2
      exact (Nondegenerate.eq_or_eq hp₁₁ hp₂₁ hp₁₂ hp₂₂).resolve_left hne
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨p₁, p₂, hne, rfl⟩ := Finset.card_eq_two.mp hs.2
      let l := HasLines.mkLine (L := ℙ K (Fin 3 → K)) hne
      have hax := HasLines.mkLine_ax (L := ℙ K (Fin 3 → K)) hne
      have hsub : ({p₁, p₂} : Finset (ℙ K (Fin 3 → K))) ⊆ (conicFinset Q).filter (· ∈ l) := by
        intro p hp
        rw [Finset.mem_filter]
        refine ⟨hs.1 hp, ?_⟩
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact hax.1
        · rw [Finset.mem_singleton.mp hp']
          exact hax.2
      have hle := card_conicFinset_inter_line_le_two hQ l
      have hcard_pair : ({p₁, p₂} : Finset (ℙ K (Fin 3 → K))).card = 2 := Finset.card_pair hne
      have heq_set : (conicFinset Q).filter (· ∈ l) = {p₁, p₂} :=
        (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      refine ⟨l, (Set.Finite.mem_toFinset _).mpr ?_, heq_set⟩
      change conicLineInterSize Q l = 2
      rw [conicLineInterSize_def]
      convert hcard_pair using 1
      convert congr_arg Finset.card heq_set
  rw [conicLineMultiplicity_def, hbij, Finset.card_powersetCard, card_conicFinset_eq hQ]
  rw [Nat.choose_two_right]
  have hmul : (Fintype.card K + 1) * Fintype.card K = Fintype.card K ^ 2 + Fintype.card K := by
    ring
  simp [hmul]

private lemma conicLineMultiplicity_sum_equations [Fintype K] {Q : QuadraticForm K (Fin 3 → K)}
    (hQ : IsNondegenerateConic Q) :
    conicLineMultiplicity Q 0 + conicLineMultiplicity Q 1 + conicLineMultiplicity Q 2 =
      Fintype.card K ^ 2 + Fintype.card K + 1 ∧
    conicLineMultiplicity Q 1 + 2 * conicLineMultiplicity Q 2 =
      (Fintype.card K + 1) * (Fintype.card K + 1) := by
  classical
  let instF : Fintype (ℙ K (Fin 3 → K)) := Fintype.ofFinite (ℙ K (Fin 3 → K))
  let _ : Fintype (ℙ K (Fin 3 → K)) := instF
  have hcardP : Fintype.card (ℙ K (Fin 3 → K)) = Fintype.card K ^ 2 + Fintype.card K + 1 := by
    rw [← Nat.card_eq_fintype_card, ofField.card_points_eq K, Nat.card_eq_fintype_card]
  have hpart : Fintype.card (ℙ K (Fin 3 → K)) =
      ∑ m ∈ ({0, 1, 2} : Finset ℕ),
        (Finset.univ.filter (fun l : ℙ K (Fin 3 → K) ↦ conicLineInterSize Q l = m)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise
      (fun l _ ↦ conicLineInterSize_mem_zero_one_two hQ l)
  have h012 : ({0, 1, 2} : Finset ℕ) = Finset.image (fun i : Fin 3 ↦ (i : ℕ)) Finset.univ := by
    decide
  have heq1 : conicLineMultiplicity Q 0 + conicLineMultiplicity Q 1 + conicLineMultiplicity Q 2 =
      Fintype.card K ^ 2 + Fintype.card K + 1 := by
    rw [← hcardP, hpart, h012, Finset.sum_image (by decide), Fin.sum_univ_three]
    simp only [← conicLineMultiplicity_eq_card_filter instF]
    rfl
  have hsum_lines : ∑ l : ℙ K (Fin 3 → K), conicLineInterSize Q l =
      conicLineMultiplicity Q 1 + 2 * conicLineMultiplicity Q 2 := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (ℙ K (Fin 3 → K))))
      (t := ({0, 1, 2} : Finset ℕ))
      (g := conicLineInterSize Q)
      (fun l _ ↦ conicLineInterSize_mem_zero_one_two hQ l)
      (f := conicLineInterSize Q)
    rw [← hfib]
    have hconst : ∀ m ∈ ({0, 1, 2} : Finset ℕ),
        ∑ l ∈ Finset.univ.filter (fun l ↦ conicLineInterSize Q l = m), conicLineInterSize Q l =
          m * conicLineMultiplicity Q m := by
      intro m _
      rw [Finset.sum_congr rfl (fun l hl ↦ (Finset.mem_filter.mp hl).2)]
      rw [Finset.sum_const, smul_eq_mul, mul_comm, conicLineMultiplicity_eq_card_filter instF]
    rw [Finset.sum_congr rfl hconst, h012, Finset.sum_image (by decide), Fin.sum_univ_three]
    simp
  have hdouble : ∑ l : ℙ K (Fin 3 → K), conicLineInterSize Q l =
      ∑ p ∈ conicFinset Q, (Finset.univ.filter (fun l : ℙ K (Fin 3 → K) ↦ p ∈ l)).card := by
    have hstep : ∀ l : ℙ K (Fin 3 → K),
        conicLineInterSize Q l = ∑ p ∈ conicFinset Q, if p ∈ l then 1 else 0 := by
      intro l
      rw [conicLineInterSize_def, Finset.card_filter]
    simp only [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.card_filter]
  have hdeg : ∀ p ∈ conicFinset Q,
      (Finset.univ.filter (fun l : ℙ K (Fin 3 → K) ↦ p ∈ l)).card = Fintype.card K + 1 := by
    intro p _
    have hlc := ofField.lineCount_eq K p
    rw [Nat.card_eq_fintype_card] at hlc
    rw [← hlc]
    change (Finset.univ.filter (fun l : ℙ K (Fin 3 → K) ↦ p ∈ l)).card =
      Nat.card { l : ℙ K (Fin 3 → K) // p ∈ l }
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have heq2 : conicLineMultiplicity Q 1 + 2 * conicLineMultiplicity Q 2 =
      (Fintype.card K + 1) * (Fintype.card K + 1) := by
    rw [← hsum_lines, hdouble, Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul,
      card_conicFinset_eq hQ]
  exact ⟨heq1, heq2⟩

/-- Number of tangent lines (`conicLineInterSize Q l = 1`) to a non-degenerate conic over a finite
field `K` of cardinality `q` is `q + 1`. -/
theorem conicLineMultiplicity_one [Fintype K] {Q : QuadraticForm K (Fin 3 → K)}
    (hQ : IsNondegenerateConic Q) :
    conicLineMultiplicity Q 1 = Fintype.card K + 1 := by
  have ⟨_, heq2⟩ := conicLineMultiplicity_sum_equations hQ
  have hm2 := conicLineMultiplicity_two hQ
  have heven : 2 ∣ Fintype.card K ^ 2 + Fintype.card K := by
    have h := Nat.even_mul_succ_self (Fintype.card K)
    rw [even_iff_two_dvd] at h
    convert h using 1
    ring
  have h2m2 : 2 * conicLineMultiplicity Q 2 = Fintype.card K ^ 2 + Fintype.card K := by
    rw [hm2, Nat.mul_div_cancel' heven]
  nlinarith

/-- Number of external lines (`conicLineInterSize Q l = 0`) to a non-degenerate conic over a finite
field `K` of cardinality `q` is `(q² - q) / 2`. -/
theorem conicLineMultiplicity_zero [Fintype K] {Q : QuadraticForm K (Fin 3 → K)}
    (hQ : IsNondegenerateConic Q) :
    conicLineMultiplicity Q 0 = (Fintype.card K ^ 2 - Fintype.card K) / 2 := by
  have ⟨heq1, _⟩ := conicLineMultiplicity_sum_equations hQ
  have hm1 := conicLineMultiplicity_one hQ
  have hm2 := conicLineMultiplicity_two hQ
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have heven : 2 ∣ Fintype.card K ^ 2 + Fintype.card K := by
    have h := Nat.even_mul_succ_self (Fintype.card K)
    rw [even_iff_two_dvd] at h
    convert h using 1
    ring
  have h2m2 : 2 * conicLineMultiplicity Q 2 = Fintype.card K ^ 2 + Fintype.card K := by
    rw [hm2, Nat.mul_div_cancel' heven]
  have h2m0 : 2 * conicLineMultiplicity Q 0 = Fintype.card K ^ 2 - Fintype.card K := by
    have hsq : Fintype.card K ≤ Fintype.card K ^ 2 := by nlinarith
    omega
  omega

end LineMultiplicities

section StandardConicAndWitnesses

/-- The canonical ternary quadratic form `v 0 * v 2 - v 1 ^ 2` defining the standard conic in
`PG₂(K)` over any field `K`. -/
def stdConic (K : Type*) [Field K] : QuadraticForm K (Fin 3 → K) where
  toFun v := v 0 * v 2 - v 1 ^ 2
  toFun_smul a v := by simp; ring
  exists_companion' :=
    ⟨{ toFun := fun u ↦
        { toFun := fun v ↦ u 0 * v 2 + u 2 * v 0 - 2 * (u 1 * v 1)
          map_add' := fun v w ↦ by simp; ring
          map_smul' := fun a v ↦ by simp; ring }
       map_add' := fun u w ↦ by ext v; simp; ring
       map_smul' := fun a u ↦ by ext v; simp; ring },
     fun u v ↦ by simp; ring⟩

/-- Definitional evaluation formula for `Configuration.stdConic`. -/
lemma stdConic_def (K : Type*) [Field K] :
    (stdConic K : (Fin 3 → K) → K) = fun v ↦ v 0 * v 2 - v 1 ^ 2 := by rfl

/-- Pointwise evaluation formula for `Configuration.stdConic`. -/
@[simp, grind =] lemma stdConic_apply {K : Type*} [Field K] (v : Fin 3 → K) :
    stdConic K v = v 0 * v 2 - v 1 ^ 2 := by rfl

/-- Explicit polar bilinear form of `Configuration.stdConic`. -/
@[simp, grind =] lemma polar_stdConic {K : Type*} [Field K] (u v : Fin 3 → K) :
    QuadraticMap.polar (stdConic K) u v = u 0 * v 2 + u 2 * v 0 - 2 * (u 1 * v 1) := by
  simp only [QuadraticMap.polar, stdConic_apply, Pi.add_apply]
  ring

/-- The standard conic `v 0 * v 2 - v 1 ^ 2` is non-degenerate over every field `K` (including
characteristic `2`). -/
theorem isNondegenerateConic_stdConic (K : Type*) [Field K] :
    IsNondegenerateConic (stdConic K) := by
  rw [isNondegenerateConic_iff]
  refine ⟨?_, fun v hv hQv ↦ ?_⟩
  · intro h0
    have h1 := (polarBilin_eq_zero_iff (stdConic K)).mp h0 ![1, 0, 0] ![0, 0, 1]
    simp at h1
  · have hv0 : v 0 = 0 := by simpa using hv ![0, 0, 1]
    have hv2 : v 2 = 0 := by simpa using hv ![1, 0, 0]
    have hv1 : v 1 = 0 := by
      simp only [stdConic_apply, hv0, hv2, mul_zero, zero_sub, neg_eq_zero] at hQv
      exact eq_zero_of_pow_eq_zero hQv
    ext i
    fin_cases i <;> assumption

/-- Concrete witness over `ZMod 2`: the standard conic in `PG₂(𝔽₂)` has `3` points, `1` external
line, `3` tangent lines, and `3` secant lines. -/
theorem stdConic_zmod_two_witness :
    (conicFinset (stdConic (ZMod 2))).card = 3 ∧
      conicLineMultiplicity (stdConic (ZMod 2)) 0 = 1 ∧
      conicLineMultiplicity (stdConic (ZMod 2)) 1 = 3 ∧
      conicLineMultiplicity (stdConic (ZMod 2)) 2 = 3 := by
  have hQ := isNondegenerateConic_stdConic (ZMod 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [card_conicFinset_eq hQ, ZMod.card]
  · rw [conicLineMultiplicity_zero hQ, ZMod.card]; norm_num
  · rw [conicLineMultiplicity_one hQ, ZMod.card]
  · rw [conicLineMultiplicity_two hQ, ZMod.card]; norm_num

/-- Concrete witness over `ZMod 3`: the standard conic in `PG₂(𝔽₃)` has `4` points, `3` external
lines, `4` tangent lines, and `6` secant lines. -/
theorem stdConic_zmod_three_witness :
    (conicFinset (stdConic (ZMod 3))).card = 4 ∧
      conicLineMultiplicity (stdConic (ZMod 3)) 0 = 3 ∧
      conicLineMultiplicity (stdConic (ZMod 3)) 1 = 4 ∧
      conicLineMultiplicity (stdConic (ZMod 3)) 2 = 6 := by
  have hQ := isNondegenerateConic_stdConic (ZMod 3)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [card_conicFinset_eq hQ, ZMod.card]
  · rw [conicLineMultiplicity_zero hQ, ZMod.card]; norm_num
  · rw [conicLineMultiplicity_one hQ, ZMod.card]
  · rw [conicLineMultiplicity_two hQ, ZMod.card]; norm_num

end StandardConicAndWitnesses

end Configuration
