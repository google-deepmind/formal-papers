module

public import PaperLib.Algebra.Hyperstructure.TriangularHyperfield
public import PaperLib.Combinatorics.Matroid.Rank
public import PaperLib.Combinatorics.MatroidHodge.LorentzianSupport
public import PaperLib.Geometry.Metric.PtolemaicNegativeType
public import Mathlib.GroupTheory.Perm.Sign

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# Weak Grassmannians Over Triangular Hyperfields and Lorentzian Thresholds

This module develops weak Grassmann–Plücker functions and the weak Grassmannian of a matroid over
an arbitrary Krasner hyperfield, specializes to Viro's triangular hyperfields `T_q` (`q > 0`),
introduces the projective Lorentzian space `P L_M` and triangular Lorentzian threshold `q(M)` (and
`q(n) = q(U_{2,n})`), and proves the exact equivalence between the triangular inclusion threshold
for `U_{2,n}` (`4 ≤ n`) and the universal Ptolemaic negative-type exponent `P(n - 1)`, together
with `q(4) = 2`, complete-split upper bounds (`q(n) → 0`), and the open Baker–Huh–Kummer–Lorscheid
threshold conjecture.

## Main declarations

- `Matroid.pluckerTuple`, `Matroid.WeakGrassmannPlucker`, `Matroid.weakGrassmannian`,
  `Matroid.WeakGrassmannPlucker.basisWeights`: alternating weak Grassmann–Plücker functions,
  projective quotient, and canonical multiaffine basis weights over `TriangularHyperfield q hq`.
- `Matroid.multiaffineGenPoly`, `Matroid.IsInProjectiveLorentzianSpace`,
  `Matroid.HasTriangularLorentzianInclusion`, `Matroid.triangularThreshold`,
  `Matroid.unifTwoThreshold`: multiaffine basis-weighted generating polynomials, projective
  Lorentzian locus, and triangular Lorentzian thresholds.
- `Matroid.hasTriangularLorentzianInclusion_unifTwo_iff`,
  `Matroid.unifTwoThreshold_eq_universalPtolemaicNegTypeExp`, `Matroid.unifTwoThreshold_four`,
  `Matroid.unifTwoThreshold_le_bhklBound`, `Matroid.tendsto_unifTwoThreshold_atTop`:
  exact correspondence `q(n) = P(n - 1)` for `4 ≤ n`, evaluation `q(4) = 2`, and asymptotic decay.
- `Matroid.BHKLUniformThresholdConjecture`, `Matroid.bhklUniformThresholdConjecture_at_four`:
  statement of the open uniform rank-`2` threshold conjecture and verification at `n = 4`.

## References

* Eren Ercan, *Ptolemaic negative type and the values q(6) and q(7)*, arXiv:2608.20606 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace Matroid

open Finset MvPolynomial

/-! ### 1. Weak Grassmann–Plücker Functions and the Weak Grassmannian -/

section WeakGrassmannian

/-- Concatenates `a` at index `0`, `b` at index `1`, and `z` at indices `≥ 2` into a tuple in
`Fin r → E` whenever `2 ≤ r`. -/
def pluckerTuple {E : Type*} {r : ℕ} (h2 : 2 ≤ r) (a b : E) (z : Fin (r - 2) → E) :
    Fin r → E :=
  fun i ↦
    if _ : (i : ℕ) = 0 then a
    else if _ : (i : ℕ) = 1 then b
    else z ⟨(i : ℕ) - 2, by omega⟩

/-- Definitional unfolding of `Matroid.pluckerTuple`. -/
theorem pluckerTuple_def {E : Type*} {r : ℕ} (h2 : 2 ≤ r) (a b : E) (z : Fin (r - 2) → E) :
    pluckerTuple h2 a b z = fun i : Fin r ↦
      if _ : (i : ℕ) = 0 then a
      else if _ : (i : ℕ) = 1 then b
      else z ⟨(i : ℕ) - 2, by omega⟩ := by rfl

/-- Evaluation of `Matroid.pluckerTuple` at index `0`. -/
theorem pluckerTuple_apply_zero {E : Type*} {r : ℕ} (h2 : 2 ≤ r) (a b : E)
    (z : Fin (r - 2) → E) :
    pluckerTuple h2 a b z ⟨0, by omega⟩ = a := by
  simp [pluckerTuple_def]

/-- Evaluation of `Matroid.pluckerTuple` at index `1`. -/
theorem pluckerTuple_apply_one {E : Type*} {r : ℕ} (h2 : 2 ≤ r) (a b : E)
    (z : Fin (r - 2) → E) :
    pluckerTuple h2 a b z ⟨1, by omega⟩ = b := by
  simp [pluckerTuple_def]

/-- Evaluation of `Matroid.pluckerTuple` at shifted index `k + 2`. -/
theorem pluckerTuple_apply_add_two {E : Type*} {r : ℕ} (h2 : 2 ≤ r) (a b : E)
    (z : Fin (r - 2) → E) (k : Fin (r - 2)) :
    pluckerTuple h2 a b z ⟨(k : ℕ) + 2, by omega⟩ = z k := by
  simp [pluckerTuple_def]

/-- When `r = 2`, `Matroid.pluckerTuple` reduces to the pair `![a, b]`. -/
@[simp, grind =]
theorem pluckerTuple_fin_two {E : Type*} (h2 : 2 ≤ 2) (a b : E) (z : Fin (2 - 2) → E) :
    pluckerTuple h2 a b z = ![a, b] := by
  ext i; fin_cases i <;> simp [pluckerTuple_def]

/-- A weak Grassmann–Plücker function of a matroid `M : Matroid E` over a Krasner hyperfield `F`:
an alternating map `(Fin M.rank → E) → F` whose support consists of the injective tuples spanning
bases of `M` and which satisfies all three-term Plücker hyperaddition relations. -/
structure WeakGrassmannPlucker {E : Type*} (M : Matroid E) (F : Type*) [KrasnerHyperfield F]
    where
  /-- Underlying function on `M.rank`-tuples in `E`. -/
  toFun : (Fin M.rank → E) → F
  /-- Vanishing on tuples with repeated coordinates. -/
  alt_not_inj' : ∀ x : Fin M.rank → E, ¬ Function.Injective x → toFun x = 0
  /-- Alternating symmetry under coordinate permutations. -/
  alt_perm' : ∀ (σ : Equiv.Perm (Fin M.rank)) (x : Fin M.rank → E),
    toFun (x ∘ σ) = (if Equiv.Perm.sign σ = 1 then (1 : F) else (-1 : F)) * toFun x
  /-- Support characterization on injective tuples via `M.IsBase`. -/
  support_eq_isBase' : ∀ x : Fin M.rank → E, Function.Injective x →
    (toFun x ≠ 0 ↔ M.IsBase (Set.range x))
  /-- Three-term Grassmann–Plücker hyperaddition relations when `2 ≤ M.rank`. -/
  plucker' : ∀ (h2 : 2 ≤ M.rank) (y : Fin 4 → E) (z : Fin (M.rank - 2) → E),
    (0 : F) ∈ haddList
      [ toFun (pluckerTuple h2 (y 0) (y 1) z) * toFun (pluckerTuple h2 (y 2) (y 3) z),
        -(toFun (pluckerTuple h2 (y 0) (y 2) z) * toFun (pluckerTuple h2 (y 1) (y 3) z)),
        toFun (pluckerTuple h2 (y 0) (y 3) z) * toFun (pluckerTuple h2 (y 1) (y 2) z) ]

namespace WeakGrassmannPlucker

section Basic
variable {E F : Type*} {M : Matroid E} [KrasnerHyperfield F]

/-- `FunLike` instance for `Matroid.WeakGrassmannPlucker`. -/
instance instFunLike : FunLike (WeakGrassmannPlucker M F) (Fin M.rank → E) F where
  coe Δ := Δ.toFun
  coe_injective := by rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h; congr

/-- Extensionality for `Matroid.WeakGrassmannPlucker`. -/
@[ext]
theorem ext {Δ₁ Δ₂ : WeakGrassmannPlucker M F} (h : ∀ x, Δ₁ x = Δ₂ x) : Δ₁ = Δ₂ :=
  DFunLike.ext Δ₁ Δ₂ h

/-- Evaluating a `WeakGrassmannPlucker` constructed by `mk`. -/
@[simp]
theorem coe_mk (toFun : (Fin M.rank → E) → F) (h1 h2 h3 h4) :
    ((⟨toFun, h1, h2, h3, h4⟩ : WeakGrassmannPlucker M F) : (Fin M.rank → E) → F) = toFun := rfl

/-- A weak Grassmann–Plücker function vanishes on non-injective tuples. -/
theorem alt_not_inj (Δ : WeakGrassmannPlucker M F) {x : Fin M.rank → E}
    (hx : ¬ Function.Injective x) : Δ x = 0 :=
  Δ.alt_not_inj' x hx

/-- Alternating permutation rule for a weak Grassmann–Plücker function. -/
theorem alt_perm (Δ : WeakGrassmannPlucker M F) (σ : Equiv.Perm (Fin M.rank))
    (x : Fin M.rank → E) :
    Δ (x ∘ σ) = (if Equiv.Perm.sign σ = 1 then (1 : F) else (-1 : F)) * Δ x :=
  Δ.alt_perm' σ x

/-- On injective tuples, `Δ x ≠ 0` holds iff `Set.range x` is a base of `M`. -/
theorem support_eq_isBase (Δ : WeakGrassmannPlucker M F) {x : Fin M.rank → E}
    (hx : Function.Injective x) : Δ x ≠ 0 ↔ M.IsBase (Set.range x) :=
  Δ.support_eq_isBase' x hx

/-- For any matroid `M`, `Δ x ≠ 0` holds iff `x` is injective and spans a base of `M`. -/
theorem ne_zero_iff (Δ : WeakGrassmannPlucker M F) (x : Fin M.rank → E) :
    Δ x ≠ 0 ↔ Function.Injective x ∧ M.IsBase (Set.range x) := by
  by_cases hx : Function.Injective x
  · simp [hx, Δ.support_eq_isBase hx]
  · simp [hx, Δ.alt_not_inj hx]

/-- Three-term Grassmann–Plücker hyperaddition relation for `Δ`. -/
theorem plucker (Δ : WeakGrassmannPlucker M F) (h2 : 2 ≤ M.rank) (y : Fin 4 → E)
    (z : Fin (M.rank - 2) → E) :
    (0 : F) ∈ haddList
      [ Δ (pluckerTuple h2 (y 0) (y 1) z) * Δ (pluckerTuple h2 (y 2) (y 3) z),
        -(Δ (pluckerTuple h2 (y 0) (y 2) z) * Δ (pluckerTuple h2 (y 1) (y 3) z)),
        Δ (pluckerTuple h2 (y 0) (y 3) z) * Δ (pluckerTuple h2 (y 1) (y 2) z) ] :=
  Δ.plucker' h2 y z

/-- Scaling a weak Grassmann–Plücker function by a nonzero scalar `c : F`. -/
def scale (c : F) (hc : c ≠ 0) (Δ : WeakGrassmannPlucker M F) : WeakGrassmannPlucker M F where
  toFun x := c * Δ x
  alt_not_inj' x hx := by rw [Δ.alt_not_inj hx, mul_zero]
  alt_perm' σ x := by rw [Δ.alt_perm σ x, mul_left_comm]
  support_eq_isBase' x hx := by
    rw [mul_ne_zero_iff, and_iff_right hc, Δ.support_eq_isBase hx]
  plucker' h2 y z := by
    have h0 : (c * c) * (0 : F) ∈ (c * c * ·) '' haddList
        [ Δ (pluckerTuple h2 (y 0) (y 1) z) * Δ (pluckerTuple h2 (y 2) (y 3) z),
          -(Δ (pluckerTuple h2 (y 0) (y 2) z) * Δ (pluckerTuple h2 (y 1) (y 3) z)),
          Δ (pluckerTuple h2 (y 0) (y 3) z) * Δ (pluckerTuple h2 (y 1) (y 2) z) ] :=
      ⟨0, Δ.plucker h2 y z, rfl⟩
    rw [mul_zero, NonUnitalKrasnerHyperring.image_mul_left_haddList] at h0
    simpa only [List.map_cons, List.map_nil, NonUnitalKrasnerHyperring.mul_neg,
      show ∀ a b : F, c * c * (a * b) = c * a * (c * b)
        from fun a b ↦ mul_mul_mul_comm c c a b] using h0

/-- Evaluation of `WeakGrassmannPlucker.scale`. -/
@[simp, grind =]
theorem scale_apply (c : F) (hc : c ≠ 0) (Δ : WeakGrassmannPlucker M F) (x : Fin M.rank → E) :
    Δ.scale c hc x = c * Δ x := by rfl

/-- Unit scaling action of `Fˣ` on `WeakGrassmannPlucker M F`. -/
instance instSMulUnits : SMul Fˣ (WeakGrassmannPlucker M F) where
  smul u Δ := Δ.scale u u.ne_zero

/-- Evaluation of unit scaling `(u • Δ) x = (u : F) * Δ x`. -/
@[simp, grind =]
theorem smul_apply (u : Fˣ) (Δ : WeakGrassmannPlucker M F) (x : Fin M.rank → E) :
    (u • Δ) x = (u : F) * Δ x := by rfl

/-- Projective scaling equivalence on weak Grassmann–Plücker functions. -/
def ProjectiveEquiv (Δ₁ Δ₂ : WeakGrassmannPlucker M F) : Prop :=
  ∃ c : F, c ≠ 0 ∧ ∀ x, Δ₂ x = c * Δ₁ x

/-- Definitional unfolding of `WeakGrassmannPlucker.ProjectiveEquiv`. -/
theorem projectiveEquiv_def (Δ₁ Δ₂ : WeakGrassmannPlucker M F) :
    ProjectiveEquiv Δ₁ Δ₂ = (∃ c : F, c ≠ 0 ∧ ∀ x, Δ₂ x = c * Δ₁ x) := by rfl

/-- `ProjectiveEquiv` is an equivalence relation. -/
theorem equivalence_projectiveEquiv : Equivalence (ProjectiveEquiv (M := M) (F := F)) where
  refl Δ := ⟨1, one_ne_zero, fun x ↦ (one_mul (Δ x)).symm⟩
  symm := by
    rintro Δ₁ Δ₂ ⟨c, hc, h⟩
    refine ⟨c⁻¹, inv_ne_zero hc, fun x ↦ ?_⟩
    rw [h x, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  trans := by
    rintro Δ₁ Δ₂ Δ₃ ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩
    refine ⟨c₂ * c₁, mul_ne_zero hc₂ hc₁, fun x ↦ ?_⟩
    rw [h₂ x, h₁ x, mul_assoc]

end Basic
end WeakGrassmannPlucker

/-- Setoid of projective equivalence on `Matroid.WeakGrassmannPlucker M F`. -/
@[expose] def weakGrassmannPluckerSetoid {E : Type*} (M : Matroid E) (F : Type*)
    [KrasnerHyperfield F] : Setoid (WeakGrassmannPlucker M F) where
  r := WeakGrassmannPlucker.ProjectiveEquiv
  iseqv := WeakGrassmannPlucker.equivalence_projectiveEquiv

/-- The weak Grassmannian `Gr_M(F)` of a matroid `M` over a Krasner hyperfield `F`, defined as
the projective quotient of weak Grassmann–Plücker functions modulo nonzero scalar multiples. -/
@[expose] def weakGrassmannian {E : Type*} (M : Matroid E) (F : Type*)
    [KrasnerHyperfield F] : Type _ :=
  Quotient (weakGrassmannPluckerSetoid M F)

/-- Definitional unfolding of `Matroid.weakGrassmannian`. -/
theorem weakGrassmannian_def {E : Type*} (M : Matroid E) (F : Type*) [KrasnerHyperfield F] :
    weakGrassmannian M F = Quotient (weakGrassmannPluckerSetoid M F) := by rfl

namespace WeakGrassmannPlucker

/-- Canonical quotient map from `WeakGrassmannPlucker M F` to `weakGrassmannian M F`. -/
def toWeakGrassmannian {E F : Type*} {M : Matroid E} [KrasnerHyperfield F]
    (Δ : WeakGrassmannPlucker M F) : weakGrassmannian M F :=
  Quotient.mk (weakGrassmannPluckerSetoid M F) Δ

/-- Definitional unfolding of `WeakGrassmannPlucker.toWeakGrassmannian`. -/
theorem toWeakGrassmannian_def {E F : Type*} {M : Matroid E} [KrasnerHyperfield F]
    (Δ : WeakGrassmannPlucker M F) :
    Δ.toWeakGrassmannian = Quotient.mk (weakGrassmannPluckerSetoid M F) Δ := by rfl

/-- Equality in `weakGrassmannian M F` characterizes projective scaling. -/
theorem toWeakGrassmannian_eq_iff {E F : Type*} {M : Matroid E} [KrasnerHyperfield F]
    {Δ₁ Δ₂ : WeakGrassmannPlucker M F} :
    Δ₁.toWeakGrassmannian = Δ₂.toWeakGrassmannian ↔
      ∃ c : F, c ≠ 0 ∧ ∀ x, Δ₂ x = c * Δ₁ x :=
  Quotient.eq (r := weakGrassmannPluckerSetoid M F)

/-- Scaling by a nonzero scalar preserves the class in `weakGrassmannian M F`. -/
@[simp]
theorem toWeakGrassmannian_scale {E F : Type*} {M : Matroid E} [KrasnerHyperfield F]
    (c : F) (hc : c ≠ 0) (Δ : WeakGrassmannPlucker M F) :
    (Δ.scale c hc).toWeakGrassmannian = Δ.toWeakGrassmannian :=
  (toWeakGrassmannian_eq_iff.mpr ⟨c, hc, fun _ ↦ rfl⟩).symm

section TriangularBasisWeights
variable {E : Type*} {M : Matroid E} {q : ℝ} {hq : 0 < q}

/-- Over `TriangularHyperfield q hq`, `-1 = 1` makes every weak Grassmann–Plücker function
fully symmetric under coordinate permutations. -/
theorem alt_perm_triangular (Δ : WeakGrassmannPlucker M (TriangularHyperfield q hq))
    (σ : Equiv.Perm (Fin M.rank)) (x : Fin M.rank → E) :
    Δ (x ∘ σ) = Δ x := by
  rw [Δ.alt_perm σ x, TriangularHyperfield.neg_one_eq_one, ite_self, one_mul]

/-- Canonical extraction of basis weights `Finset E → ℝ` from a weak Grassmann–Plücker function
over `TriangularHyperfield q hq`. Since `-1 = 1`, the value depends only on `Set.range x`. -/
noncomputable def basisWeights
    (Δ : WeakGrassmannPlucker M (TriangularHyperfield q hq)) (B : Finset E) : ℝ :=
  @dite ℝ (∃ x : Fin M.rank → E, Function.Injective x ∧ Set.range x = (B : Set E))
    (Classical.propDecidable _)
    (fun h ↦ ((Δ h.choose).toNNReal : ℝ))
    (fun _ ↦ 0)

/-- Definitional unfolding of `WeakGrassmannPlucker.basisWeights`. -/
theorem basisWeights_def
    (Δ : WeakGrassmannPlucker M (TriangularHyperfield q hq)) (B : Finset E) :
    Δ.basisWeights B =
      @dite ℝ (∃ x : Fin M.rank → E, Function.Injective x ∧ Set.range x = (B : Set E))
        (Classical.propDecidable _)
        (fun h ↦ ((Δ h.choose).toNNReal : ℝ))
        (fun _ ↦ 0) := by rfl

private lemma perm_comp_eq_of_range_eq {α : Type*} {n : ℕ} {x y : Fin n → α}
    (hy : Function.Injective y) (hxy : Set.range x = Set.range y) :
    ∃ σ : Equiv.Perm (Fin n), x ∘ σ = y := by
  classical
  have hex : ∀ i : Fin n, ∃ j : Fin n, x j = y i := fun i ↦
    Set.mem_range.mp (by rw [hxy]; exact Set.mem_range_self i)
  let f : Fin n → Fin n := fun i ↦ (hex i).choose
  have hf_spec : ∀ i : Fin n, x (f i) = y i := fun i ↦ (hex i).choose_spec
  have hf_inj : Function.Injective f := fun i₁ i₂ h ↦
    hy (by rw [← hf_spec i₁, ← hf_spec i₂, h])
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
  exact ⟨Equiv.ofBijective f hf_bij, funext hf_spec⟩

/-- On any `B : Finset E` realized as `Set.range x` for an injective tuple `x : Fin M.rank → E`,
`Δ.basisWeights B` equals `(Δ x).toNNReal`. -/
theorem basisWeights_eq_of_range_eq
    (Δ : WeakGrassmannPlucker M (TriangularHyperfield q hq)) {B : Finset E}
    {x : Fin M.rank → E} (hx_inj : Function.Injective x)
    (hx_range : Set.range x = (B : Set E)) :
    Δ.basisWeights B = ((Δ x).toNNReal : ℝ) := by
  have hex : ∃ y : Fin M.rank → E, Function.Injective y ∧ Set.range y = (B : Set E) :=
    ⟨x, hx_inj, hx_range⟩
  rw [basisWeights_def]
  split_ifs
  obtain ⟨σ, hσ⟩ := perm_comp_eq_of_range_eq hex.choose_spec.1
    (hx_range.trans hex.choose_spec.2.symm)
  rw [← hσ, Δ.alt_perm_triangular σ x]

/-- Every basis weight extracted from a `TriangularHyperfield` Grassmann–Plücker function is
nonnegative. -/
theorem basisWeights_nonneg (Δ : WeakGrassmannPlucker M (TriangularHyperfield q hq))
    (B : Finset E) : 0 ≤ Δ.basisWeights B := by
  rw [basisWeights_def]
  split_ifs with h
  · exact NNReal.coe_nonneg _
  · exact le_rfl

/-- `Δ.basisWeights B` vanishes whenever `B.card ≠ M.rank`. -/
theorem basisWeights_eq_zero_of_card_ne
    (Δ : WeakGrassmannPlucker M (TriangularHyperfield q hq)) {B : Finset E}
    (hB : B.card ≠ M.rank) : Δ.basisWeights B = 0 := by
  rw [basisWeights_def]
  split_ifs with h
  · rcases h with ⟨x, hx_inj, hx_range⟩
    exfalso
    apply hB
    have hcard : (B : Set E).ncard = M.rank := by
      rw [← hx_range, Set.ncard_range_of_injective hx_inj, Nat.card_fin]
    simpa using hcard
  · rfl

private lemma exists_inj_range_eq_of_card_eq {α : Type*} {r : ℕ} {B : Finset α}
    (hB : B.card = r) :
    ∃ x : Fin r → α, Function.Injective x ∧ Set.range x = (B : Set α) := by
  classical
  let e : B ≃ Fin r := B.equivFinOfCardEq hB
  refine ⟨fun i ↦ (e.symm i).val, Subtype.coe_injective.comp e.symm.injective, ?_⟩
  ext a
  simp only [Set.mem_range, Finset.mem_coe]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e.symm i).property, fun ha ↦ ⟨e ⟨a, ha⟩, by simp⟩⟩

/-- For any matroid `M`, `Δ.basisWeights B ≠ 0` iff `(B : Set E)` is a base of `M`. -/
theorem basisWeights_ne_zero_iff
    (Δ : WeakGrassmannPlucker M (TriangularHyperfield q hq)) (B : Finset E) :
    Δ.basisWeights B ≠ 0 ↔ M.IsBase (B : Set E) := by
  constructor
  · intro hne
    by_cases hcard : B.card = M.rank
    · obtain ⟨x, hx_inj, hx_range⟩ := exists_inj_range_eq_of_card_eq hcard
      rw [Δ.basisWeights_eq_of_range_eq hx_inj hx_range] at hne
      rw [← hx_range]
      exact (Δ.support_eq_isBase hx_inj).mp (fun h0 ↦ hne (by simp [h0]))
    · exact absurd (Δ.basisWeights_eq_zero_of_card_ne hcard) hne
  · intro hB
    obtain ⟨x, hx_inj, hx_range⟩ :=
      exists_inj_range_eq_of_card_eq (by simpa using hB.ncard_eq_rank)
    rw [Δ.basisWeights_eq_of_range_eq hx_inj hx_range]
    have hx0 : Δ x ≠ 0 := (Δ.support_eq_isBase hx_inj).mpr (hx_range.symm ▸ hB)
    exact fun hcoe ↦ hx0 (TriangularHyperfield.toNNReal_inj.mp (NNReal.coe_eq_zero.mp hcoe))

/-- For any matroid `M`, `0 < Δ.basisWeights B` iff `(B : Set E)` is a base of `M`. -/
theorem basisWeights_pos_iff
    (Δ : WeakGrassmannPlucker M (TriangularHyperfield q hq)) (B : Finset E) :
    0 < Δ.basisWeights B ↔ M.IsBase (B : Set E) :=
  ⟨fun h ↦ (Δ.basisWeights_ne_zero_iff B).mp h.ne',
    fun h ↦ lt_of_le_of_ne (Δ.basisWeights_nonneg B) ((Δ.basisWeights_ne_zero_iff B).mpr h).symm⟩

/-- Scaling `Δ` by `c ≠ 0` in `TriangularHyperfield q hq` scales `Δ.basisWeights` by `c`. -/
@[simp, grind =]
theorem basisWeights_scale
    (Δ : WeakGrassmannPlucker M (TriangularHyperfield q hq))
    (c : TriangularHyperfield q hq) (hc : c ≠ 0) (B : Finset E) :
    (Δ.scale c hc).basisWeights B = (c.toNNReal : ℝ) * Δ.basisWeights B := by
  by_cases h : ∃ x : Fin M.rank → E, Function.Injective x ∧ Set.range x = (B : Set E)
  · obtain ⟨x, hx_inj, hx_range⟩ := h
    rw [(Δ.scale c hc).basisWeights_eq_of_range_eq hx_inj hx_range,
      Δ.basisWeights_eq_of_range_eq hx_inj hx_range, scale_apply,
      TriangularHyperfield.toNNReal_mul, NNReal.coe_mul]
  · rw [basisWeights_def, basisWeights_def]
    split_ifs; simp

end TriangularBasisWeights

end WeakGrassmannPlucker
end WeakGrassmannian

/-! ### 2. Projective Lorentzian Space and Triangular Thresholds -/

section ProjectiveLorentzian

/-- The multiaffine generating polynomial `∑ B : Finset E, w B * ∏ i ∈ B, X i` associated with
basis-weight function `w : Finset E → ℝ`. -/
noncomputable def multiaffineGenPoly {E : Type*} [Fintype E] (w : Finset E → ℝ) :
    MvPolynomial E ℝ :=
  ∑ B : Finset E, MvPolynomial.C (w B) * ∏ i ∈ B, MvPolynomial.X i

/-- Definitional unfolding of `Matroid.multiaffineGenPoly`. -/
theorem multiaffineGenPoly_def {E : Type*} [Fintype E] (w : Finset E → ℝ) :
    multiaffineGenPoly w =
      ∑ B : Finset E, MvPolynomial.C (w B) * ∏ i ∈ B, MvPolynomial.X i := by rfl

/-- Evaluation of `Matroid.multiaffineGenPoly w` at `x : E → ℝ`. -/
@[simp, grind =]
theorem eval_multiaffineGenPoly {E : Type*} [Fintype E] (w : Finset E → ℝ) (x : E → ℝ) :
    MvPolynomial.eval x (multiaffineGenPoly w) = ∑ B : Finset E, w B * ∏ i ∈ B, x i := by
  simp [multiaffineGenPoly_def, map_sum, map_mul, map_prod]

/-- Scaling the weights scales `Matroid.multiaffineGenPoly`. -/
@[simp]
theorem multiaffineGenPoly_smul {E : Type*} [Fintype E] (c : ℝ) (w : Finset E → ℝ) :
    multiaffineGenPoly (c • w) = c • multiaffineGenPoly w := by
  simp only [multiaffineGenPoly_def, Pi.smul_apply, smul_eq_mul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun B _ ↦ by rw [map_mul, mul_assoc, ← smul_eq_C_mul]

private lemma finset_prod_X_eq_monomial {E : Type*} (B : Finset E) :
    (∏ i ∈ B, (MvPolynomial.X i : MvPolynomial E ℝ)) =
      MvPolynomial.monomial (∑ i ∈ B, Finsupp.single i 1) 1 := by
  classical
  induction B using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.prod_cons, Finset.sum_cons, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      mul_one]

private lemma sum_single_one_eq_iff {E : Type*} (B : Finset E) (m : E →₀ ℕ) :
    (∑ i ∈ B, Finsupp.single i (1 : ℕ)) = m ↔ B = m.support ∧ ∀ i, m i ≤ 1 := by
  classical
  have happ : ∀ i : E, (∑ e ∈ B, Finsupp.single e (1 : ℕ)) i = if i ∈ B then 1 else 0 := by
    intro i; rw [sum_apply]; simp [Finsupp.single_apply]
  constructor
  · rintro rfl
    refine ⟨?_, fun i ↦ by rw [happ]; split_ifs <;> omega⟩
    ext i; simp only [Finsupp.mem_support_iff, happ]; split_ifs <;> simp_all
  · rintro ⟨rfl, hle⟩
    ext i; rw [happ]; have hm := hle i
    by_cases hi : i ∈ m.support
    · simp only [hi, ↓reduceIte]
      have hpos : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
      omega
    · simp only [hi, ↓reduceIte]; exact (Finsupp.notMem_support_iff.mp hi).symm

/-- Coefficient formula for `Matroid.multiaffineGenPoly w`. -/
theorem coeff_multiaffineGenPoly {E : Type*} [Fintype E] (w : Finset E → ℝ) (m : E →₀ ℕ) :
    (multiaffineGenPoly w).coeff m = if ∀ i, m i ≤ 1 then w m.support else 0 := by
  classical
  rw [multiaffineGenPoly_def, MvPolynomial.coeff_sum]
  have hterm : ∀ B : Finset E,
      (MvPolynomial.C (w B) * ∏ i ∈ B, (MvPolynomial.X i : MvPolynomial E ℝ)).coeff m =
        if B = m.support ∧ ∀ i, m i ≤ 1 then w B else 0 := fun B ↦ by
    rw [finset_prod_X_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]
    simp_rw [eq_comm (a := m), sum_single_one_eq_iff]
  simp_rw [hterm]
  by_cases hle : ∀ i, m i ≤ 1
  · simp only [hle]
    exact (Finset.sum_eq_single m.support
      (fun B _ hB ↦ by simp [hB])
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp)
  · simp only [hle, and_false, ↓reduceIte]
    exact Finset.sum_eq_zero fun B _ ↦ rfl

/-- Support characterization for `Matroid.multiaffineGenPoly w`. -/
theorem mem_support_multiaffineGenPoly_iff {E : Type*} [Fintype E] (w : Finset E → ℝ)
    (m : E →₀ ℕ) :
    m ∈ (multiaffineGenPoly w).support ↔ w m.support ≠ 0 ∧ ∀ i, m i ≤ 1 := by
  rw [MvPolynomial.mem_support_iff, coeff_multiaffineGenPoly]
  split_ifs with h <;> simp [h]

/-- If `w B ≠ 0 → B.card = r`, then `Matroid.multiaffineGenPoly w` is homogeneous of degree `r`. -/
theorem multiaffineGenPoly_isHomogeneous {E : Type*} [Fintype E] {w : Finset E → ℝ} {r : ℕ}
    (hw : ∀ B : Finset E, w B ≠ 0 → B.card = r) :
    (multiaffineGenPoly w).IsHomogeneous r := by
  intro m hm
  obtain ⟨hwm, hle⟩ := (mem_support_multiaffineGenPoly_iff w m).mp (mem_support_iff.mpr hm)
  have hm_eq : m = ∑ i ∈ m.support, Finsupp.single i (1 : ℕ) :=
    ((sum_single_one_eq_iff m.support m).mpr ⟨rfl, hle⟩).symm
  have hdeg : m.degree = r := by
    conv_lhs => rw [hm_eq]
    rw [map_sum]
    simp only [Finsupp.degree_single, Finset.sum_const, smul_eq_mul, mul_one]
    exact hw m.support hwm
  simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree_apply] using hdeg

/-- If `w B ≠ 0 ↔ M.IsBase (B : Set E)`, then the support of `multiaffineGenPoly w` is
M-convex (identical to the support of `M.basisGenPoly ℝ`). -/
theorem isMConvex_support_multiaffineGenPoly {E : Type*} [Fintype E] {M : Matroid E}
    {w : Finset E → ℝ} (hw : ∀ B : Finset E, w B ≠ 0 ↔ M.IsBase (B : Set E)) :
    IsMConvex ((multiaffineGenPoly w).support : Set (E →₀ ℕ)) := by
  have _ : M.Finite := ⟨Set.toFinite M.E⟩
  have hsupp : (multiaffineGenPoly w).support = (M.basisGenPoly ℝ).support := by
    ext m
    rw [mem_support_multiaffineGenPoly_iff, mem_support_basisGenPoly_iff, hw m.support]
  rw [hsupp]
  exact Matroid.isMConvex_support_basisGenPoly M

/-- Entrywise scalar Hessian formula for a rank-`2` multiaffine polynomial:
`scalarHessian (multiaffineGenPoly w) i j = if i = j then 0 else w {i, j}`. -/
theorem scalarHessian_multiaffineGenPoly_of_card_two {E : Type*} [Fintype E] [DecidableEq E]
    {w : Finset E → ℝ} (hw : ∀ B : Finset E, w B ≠ 0 → B.card = 2) (i j : E) :
    MvPolynomial.scalarHessian (multiaffineGenPoly w) i j = if i = j then 0 else w {i, j} := by
  rw [MvPolynomial.scalarHessian_apply, multiaffineGenPoly_def, map_sum, map_sum, map_sum]
  have hiter : ∀ B : Finset E,
      MvPolynomial.constantCoeff
        (MvPolynomial.pderiv i (MvPolynomial.pderiv j
          (MvPolynomial.C (w B) * ∏ k ∈ B, MvPolynomial.X k))) =
        w B * MvPolynomial.constantCoeff
          (MvPolynomial.iterPDeriv (Finsupp.single i 1 + Finsupp.single j 1)
            (MvPolynomial.monomial (∑ k ∈ B, Finsupp.single k 1) (1 : ℝ))) := fun B ↦ by
    rw [finset_prod_X_eq_monomial, ← smul_eq_C_mul, Derivation.map_smul, Derivation.map_smul,
      MvPolynomial.constantCoeff_smul, smul_eq_mul]
    congr 1
    rw [MvPolynomial.iterPDeriv_add, mul_apply_eq_comp, MvPolynomial.iterPDeriv_single,
      MvPolynomial.iterPDeriv_single, pow_one, pow_one]
    rfl
  simp_rw [hiter]
  have hsingle : ∀ B : Finset E,
      w B * MvPolynomial.constantCoeff
        (MvPolynomial.iterPDeriv (Finsupp.single i 1 + Finsupp.single j 1)
          (MvPolynomial.monomial (∑ k ∈ B, Finsupp.single k 1) (1 : ℝ))) =
        if i ≠ j ∧ B = {i, j} then w B else 0 := fun B ↦ by
    by_cases hwB : w B = 0
    · simp [hwB]
    have hcard : B.card = 2 := hw B hwB
    let mB : E →₀ ℕ := ∑ k ∈ B, Finsupp.single k 1
    have hmB_val : ∀ k, mB k = if k ∈ B then 1 else 0 := fun k ↦ by
      simp [mB, sum_apply, Finsupp.single_apply]
    rw [MvPolynomial.iterPDeriv_monomial, MvPolynomial.constantCoeff_monomial]
    by_cases hij : i = j
    · subst hij
      have hα : Finsupp.single i 1 + Finsupp.single i 1 = Finsupp.single i 2 :=
        (Finsupp.single_add i 1 1).symm
      have hdesc : (mB i).descFactorial 2 = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (by have := hmB_val i; split_ifs at this <;> omega)
      have hzero_prod :
          ((Finsupp.single i 1 + Finsupp.single i 1).prod fun k e ↦
            (((∑ k ∈ B, Finsupp.single k 1) k).descFactorial e : ℝ)) = 0 := by
        rw [hα, Finsupp.prod_single_index (by simp)]
        exact_mod_cast hdesc
      simp only [hzero_prod, mul_zero, ite_self, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    · have hdisj : Disjoint (Finsupp.single i 1).support (Finsupp.single j 1).support :=
        Finset.disjoint_left.mpr fun k hk1 hk2 ↦ hij <|
          (Finset.mem_singleton.mp (Finsupp.support_single_subset hk1)).symm.trans
            (Finset.mem_singleton.mp (Finsupp.support_single_subset hk2))
      by_cases hB : B = {i, j}
      · subst hB
        have hm_eq : ∑ k ∈ ({i, j} : Finset E), Finsupp.single k 1 =
            Finsupp.single i 1 + Finsupp.single j 1 := Finset.sum_pair hij
        simp [hm_eq, hij, Ne.symm hij, Finsupp.prod_add_index_of_disjoint hdisj,
          Finsupp.single_apply]
      · have hnot : ¬ ({i, j} ⊆ B) := fun hsub ↦
          hB (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair hij])).symm
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hnot
        have hzero_prod :
            ((Finsupp.single i 1 + Finsupp.single j 1).prod fun k e ↦
              (((∑ k ∈ B, Finsupp.single k 1) k).descFactorial e : ℝ)) = 0 := by
          rw [Finsupp.prod_add_index_of_disjoint hdisj, Finsupp.prod_single_index (by simp),
            Finsupp.prod_single_index (by simp)]
          by_cases hi : i ∈ B
          · have hj : j ∉ B := fun hj ↦ hnot ⟨hi, hj⟩
            have h0 : (∑ k ∈ B, Finsupp.single k 1) j = 0 := by
              simpa [mB, hj] using hmB_val j
            simp [h0]
          · have h0 : (∑ k ∈ B, Finsupp.single k 1) i = 0 := by
              simpa [mB, hi] using hmB_val i
            simp [h0]
        simp only [hzero_prod, mul_zero, ite_self, hB, and_false, ↓reduceIte]
  simp_rw [hsingle]
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte]
    exact (Finset.sum_eq_single {i, j}
      (fun B _ hB ↦ ite_eq_right_iff.mpr fun ⟨_, hEq⟩ ↦ absurd hEq hB)
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)).trans (by simp [hij])

/-- Quadratic form expansion of `scalarHessian (multiaffineGenPoly w)` when all nonzero weights
have cardinality `2`. -/
theorem toQuadraticForm'_scalarHessian_multiaffineGenPoly_of_card_two
    {E : Type*} [Fintype E] [DecidableEq E] {w : Finset E → ℝ}
    (hw : ∀ B : Finset E, w B ≠ 0 → B.card = 2) (x : E → ℝ) :
    (MvPolynomial.scalarHessian (multiaffineGenPoly w)).toQuadraticForm' x =
      ∑ i : E, ∑ j : E, x i * x j * (if i = j then 0 else w {i, j}) := by
  rw [Matrix.toQuadraticForm'_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [scalarHessian_multiaffineGenPoly_of_card_two hw i j]
  ring

/-- A weight vector `w : Finset E → ℝ` lies in the projective Lorentzian space `P L_M` of a
finite matroid `M` if `w ≥ 0`, `w B ≠ 0 ↔ M.IsBase B`, and `multiaffineGenPoly w` is Lorentzian
of degree `M.rank`. -/
def IsInProjectiveLorentzianSpace {E : Type*} [Fintype E] (M : Matroid E)
    (w : Finset E → ℝ) : Prop :=
  (∀ B : Finset E, 0 ≤ w B) ∧
    (∀ B : Finset E, w B ≠ 0 ↔ M.IsBase (B : Set E)) ∧
    (multiaffineGenPoly w).IsLorentzian M.rank

/-- Definitional unfolding of `Matroid.IsInProjectiveLorentzianSpace`. -/
theorem isInProjectiveLorentzianSpace_def {E : Type*} [Fintype E] (M : Matroid E)
    (w : Finset E → ℝ) :
    IsInProjectiveLorentzianSpace M w =
      ((∀ B : Finset E, 0 ≤ w B) ∧
        (∀ B : Finset E, w B ≠ 0 ↔ M.IsBase (B : Set E)) ∧
        (multiaffineGenPoly w).IsLorentzian M.rank) := by rfl

/-- Characterization of `Matroid.IsInProjectiveLorentzianSpace`. -/
theorem isInProjectiveLorentzianSpace_iff {E : Type*} [Fintype E] {M : Matroid E}
    {w : Finset E → ℝ} :
    IsInProjectiveLorentzianSpace M w ↔
      (∀ B : Finset E, 0 ≤ w B) ∧
        (∀ B : Finset E, w B ≠ 0 ↔ M.IsBase (B : Set E)) ∧
        (multiaffineGenPoly w).IsLorentzian M.rank := by rfl

/-- Positive scaling preserves membership in `P L_M`. -/
theorem IsInProjectiveLorentzianSpace.smul_of_pos {E : Type*} [Fintype E] {M : Matroid E}
    {w : Finset E → ℝ} (hw : IsInProjectiveLorentzianSpace M w) {c : ℝ} (hc : 0 < c) :
    IsInProjectiveLorentzianSpace M (c • w) := by
  refine ⟨fun B ↦ mul_nonneg hc.le (hw.1 B), fun B ↦ ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff, and_iff_right hc.ne', hw.2.1 B]
  · rw [multiaffineGenPoly_smul]
    exact hw.2.2.smul_of_nonneg hc.le

/-- Invariance of `Matroid.IsInProjectiveLorentzianSpace` under positive scaling. -/
theorem isInProjectiveLorentzianSpace_smul_iff {E : Type*} [Fintype E] {M : Matroid E}
    {w : Finset E → ℝ} {c : ℝ} (hc : 0 < c) :
    IsInProjectiveLorentzianSpace M (c • w) ↔ IsInProjectiveLorentzianSpace M w :=
  ⟨fun h ↦ by
    have h1 := h.smul_of_pos (inv_pos.mpr hc)
    rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h1,
    fun h ↦ h.smul_of_pos hc⟩

/-- The indicator weights of bases of any finite matroid `M` lie in `P L_M`. -/
theorem isInProjectiveLorentzianSpace_basisIndicator {E : Type*} [Fintype E] (M : Matroid E) :
    IsInProjectiveLorentzianSpace M
      (fun B : Finset E ↦ @ite ℝ (M.IsBase (B : Set E)) (Classical.propDecidable _) 1 0) := by
  classical
  have _ : M.Finite := ⟨Set.toFinite M.E⟩
  refine ⟨fun B ↦ by dsimp only; split_ifs <;> norm_num,
    fun B ↦ by dsimp only; split_ifs <;> simp_all, ?_⟩
  have hpoly : multiaffineGenPoly
      (fun B : Finset E ↦ @ite ℝ (M.IsBase (B : Set E)) (Classical.propDecidable _) 1 0) =
      M.basisGenPoly ℝ := by
    ext m
    rw [coeff_multiaffineGenPoly, coeff_basisGenPoly_eq]
    split_ifs <;> simp_all
  rw [hpoly]
  exact Matroid.isLorentzian_basisGenPoly M

/-- `HasTriangularLorentzianInclusion M q` holds when the image of every weak Grassmann–Plücker
function of `M` over `TriangularHyperfield q hq` lies in `P L_M`. -/
def HasTriangularLorentzianInclusion {E : Type*} [Fintype E] (M : Matroid E) (q : ℝ) : Prop :=
  ∀ (hq : 0 < q) (Δ : WeakGrassmannPlucker M (TriangularHyperfield q hq)),
    IsInProjectiveLorentzianSpace M Δ.basisWeights

/-- Definitional unfolding of `Matroid.HasTriangularLorentzianInclusion`. -/
theorem hasTriangularLorentzianInclusion_def {E : Type*} [Fintype E] (M : Matroid E) (q : ℝ) :
    HasTriangularLorentzianInclusion M q =
      (∀ (hq : 0 < q) (Δ : WeakGrassmannPlucker M (TriangularHyperfield q hq)),
        IsInProjectiveLorentzianSpace M Δ.basisWeights) := by rfl

/-- Characterization of `Matroid.HasTriangularLorentzianInclusion`. -/
theorem hasTriangularLorentzianInclusion_iff {E : Type*} [Fintype E] {M : Matroid E}
    {q : ℝ} :
    HasTriangularLorentzianInclusion M q ↔
      ∀ (hq : 0 < q) (Δ : WeakGrassmannPlucker M (TriangularHyperfield q hq)),
        IsInProjectiveLorentzianSpace M Δ.basisWeights := by rfl

/-- Applying `HasTriangularLorentzianInclusion M q` to a specific weak Grassmann–Plücker
function over `TriangularHyperfield q hq`. -/
theorem HasTriangularLorentzianInclusion.isInProjectiveLorentzianSpace {E : Type*} [Fintype E]
    {M : Matroid E} {q : ℝ} (h : HasTriangularLorentzianInclusion M q) (hq : 0 < q)
    (Δ : WeakGrassmannPlucker M (TriangularHyperfield q hq)) :
    IsInProjectiveLorentzianSpace M Δ.basisWeights :=
  h hq Δ

/-- The triangular Lorentzian threshold `q(M)` of a finite matroid `M`: the supremum of all
`q > 0` for which `Gr_M(T_q) ⊆ P L_M`. -/
noncomputable def triangularThreshold {E : Type*} [Fintype E] (M : Matroid E) : ℝ :=
  sSup { q : ℝ | 0 < q ∧ HasTriangularLorentzianInclusion M q }

/-- Definitional unfolding of `Matroid.triangularThreshold`. -/
theorem triangularThreshold_def {E : Type*} [Fintype E] (M : Matroid E) :
    triangularThreshold M =
      sSup { q : ℝ | 0 < q ∧ HasTriangularLorentzianInclusion M q } := by rfl

/-- Nonnegativity of `Matroid.triangularThreshold`. -/
theorem triangularThreshold_nonneg {E : Type*} [Fintype E] (M : Matroid E) :
    0 ≤ triangularThreshold M := by
  let S : Set ℝ := { q : ℝ | 0 < q ∧ HasTriangularLorentzianInclusion M q }
  change 0 ≤ sSup S
  by_cases hne : S.Nonempty
  · by_cases hbdd : BddAbove S
    · obtain ⟨q, hq⟩ := hne
      exact hq.1.le.trans (le_csSup hbdd hq)
    · simp [Real.sSup_of_not_bddAbove hbdd]
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

/-- The triangular Lorentzian threshold `q(n) = q(U_{2,n})` of the rank-`2` uniform matroid on
`n` elements. -/
noncomputable def unifTwoThreshold (n : ℕ) : ℝ :=
  triangularThreshold (Matroid.unif 2 n)

/-- Definitional unfolding of `Matroid.unifTwoThreshold`. -/
theorem unifTwoThreshold_def (n : ℕ) :
    unifTwoThreshold n = triangularThreshold (Matroid.unif 2 n) := by rfl

end ProjectiveLorentzian

/-! ### 3. Equivalence Between `q(n)` and `P(n - 1)` for `n ≥ 4` -/

section UniformTwoCorrespondence

private lemma isInProjectiveLorentzianSpace_unifTwo_iff {n : ℕ} (hn : 2 ≤ n)
    {w : Finset (Fin n) → ℝ} (hnn : ∀ B, 0 ≤ w B)
    (hsupp : ∀ B : Finset (Fin n), w B ≠ 0 ↔ (Matroid.unif 2 n).IsBase (B : Set (Fin n))) :
    IsInProjectiveLorentzianSpace (Matroid.unif 2 n) w ↔
      (MvPolynomial.scalarHessian (multiaffineGenPoly w)).HasLorentzianSignature := by
  have hrank : (Matroid.unif 2 n).rank = 2 := by rw [unif_rank_eq]; omega
  have hcard : ∀ B : Finset (Fin n), w B ≠ 0 → B.card = 2 := fun B hB ↦ by
    have hbase := (hsupp B).mp hB
    rw [unif_isBase_iff hn] at hbase
    exact Nat.cast_injective (by simpa using hbase)
  rw [isInProjectiveLorentzianSpace_iff, and_iff_right hnn, and_iff_right hsupp, hrank,
    MvPolynomial.isLorentzian_two_iff]
  have hhom : (multiaffineGenPoly w).IsHomogeneous 2 := multiaffineGenPoly_isHomogeneous hcard
  have hcoeff : ∀ m : Fin n →₀ ℕ, 0 ≤ (multiaffineGenPoly w).coeff m := fun m ↦ by
    rw [coeff_multiaffineGenPoly]; split_ifs <;> [exact hnn _; exact le_rfl]
  exact ⟨fun ⟨_, _, hsig, _⟩ ↦ hsig,
    fun hsig ↦ ⟨hhom, hcoeff, hsig, isMConvex_support_multiaffineGenPoly hsupp⟩⟩

private lemma unifTwo_hessian_quad_split {m : ℕ} (w : Finset (Fin (m + 1)) → ℝ)
    (hw : ∀ B : Finset (Fin (m + 1)), w B ≠ 0 → B.card = 2) (u : Fin (m + 1) → ℝ) :
    (MvPolynomial.scalarHessian (multiaffineGenPoly w)).toQuadraticForm' u =
      (∑ i : Fin m, ∑ j : Fin m, u i.castSucc * u j.castSucc *
          (if i = j then 0 else w {i.castSucc, j.castSucc})) +
        2 * u (Fin.last m) * ∑ i : Fin m, u i.castSucc * w {i.castSucc, Fin.last m} := by
  rw [toQuadraticForm'_scalarHessian_multiaffineGenPoly_of_card_two hw u, Fin.sum_univ_castSucc]
  simp_rw [Fin.sum_univ_castSucc, Finset.sum_add_distrib]
  have h11 :
      (∑ i : Fin m, ∑ j : Fin m, u i.castSucc * u j.castSucc *
          if i.castSucc = j.castSucc then 0 else w {i.castSucc, j.castSucc}) =
        ∑ i : Fin m, ∑ j : Fin m, u i.castSucc * u j.castSucc *
          if i = j then 0 else w {i.castSucc, j.castSucc} :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [Fin.castSucc_inj]
  have h12 :
      (∑ i : Fin m, u i.castSucc * u (Fin.last m) *
          if i.castSucc = Fin.last m then 0 else w {i.castSucc, Fin.last m}) =
        u (Fin.last m) * ∑ i : Fin m, u i.castSucc * w {i.castSucc, Fin.last m} := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Fin.castSucc_ne_last i, ↓reduceIte]; ring
  have h21 :
      (∑ j : Fin m, u (Fin.last m) * u j.castSucc *
          if Fin.last m = j.castSucc then 0 else w {Fin.last m, j.castSucc}) =
        u (Fin.last m) * ∑ i : Fin m, u i.castSucc * w {i.castSucc, Fin.last m} := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [(Fin.castSucc_ne_last j).symm, ↓reduceIte, Finset.pair_comm]; ring
  rw [h11, h12, h21]
  simp only [↓reduceIte, mul_zero, add_zero]
  ring

private noncomputable def invertedKernel {m : ℕ} (w : Finset (Fin (m + 1)) → ℝ) (q : ℝ)
    (i j : Fin m) : ℝ :=
  if i = j then 0
  else (w {i.castSucc, j.castSucc} /
    (w {i.castSucc, Fin.last m} * w {j.castSucc, Fin.last m})) ^ (1 / q)

private lemma basisWeights_pair_of_ne {m : ℕ} (hm : 1 ≤ m) {q : ℝ} {hq : 0 < q}
    (Δ : WeakGrassmannPlucker (Matroid.unif 2 (m + 1)) (TriangularHyperfield q hq))
    {a b : Fin (m + 1)} (hab : a ≠ b)
    (z : Fin ((Matroid.unif 2 (m + 1)).rank - 2) → Fin (m + 1)) :
    ((Δ (pluckerTuple (by rw [unif_rank_eq]; omega : 2 ≤ (Matroid.unif 2 (m + 1)).rank)
      a b z)).toNNReal : ℝ) = Δ.basisWeights {a, b} := by
  have hrank : (Matroid.unif 2 (m + 1)).rank = 2 := by rw [unif_rank_eq]; omega
  have h2 : 2 ≤ (Matroid.unif 2 (m + 1)).rank := by omega
  let x : Fin (Matroid.unif 2 (m + 1)).rank → Fin (m + 1) := pluckerTuple h2 a b z
  have hx_inj : Function.Injective x := by
    intro u v huv
    have hu : (u : ℕ) = 0 ∨ (u : ℕ) = 1 := by omega
    have hv : (v : ℕ) = 0 ∨ (v : ℕ) = 1 := by omega
    rcases hu with hu0 | hu1 <;> rcases hv with hv0 | hv1
    · exact Fin.ext (hu0.trans hv0.symm)
    · exact absurd (by rw [← show x u = a by simp [x, pluckerTuple_def, hu0], huv,
        show x v = b by simp [x, pluckerTuple_def, hv1]]) hab
    · exact absurd (by rw [← show x v = a by simp [x, pluckerTuple_def, hv0], ← huv,
        show x u = b by simp [x, pluckerTuple_def, hu1]]) hab
    · exact Fin.ext (hu1.trans hv1.symm)
  have hx_range : Set.range x = (({a, b} : Finset (Fin (m + 1))) : Set (Fin (m + 1))) := by
    ext y
    simp only [Set.mem_range, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, rfl⟩
      have hu : (u : ℕ) = 0 ∨ (u : ℕ) = 1 := by omega
      rcases hu with hu0 | hu1
      · exact Or.inl (by simp [x, pluckerTuple_def, hu0])
      · exact Or.inr (by simp [x, pluckerTuple_def, hu1])
    · rintro (hy | hy)
      · rw [hy]; exact ⟨⟨0, by omega⟩, pluckerTuple_apply_zero h2 a b z⟩
      · rw [hy]; exact ⟨⟨1, by omega⟩, pluckerTuple_apply_one h2 a b z⟩
  exact (Δ.basisWeights_eq_of_range_eq hx_inj hx_range).symm

private lemma plucker_three_ineq {m : ℕ} (hm : 1 ≤ m) {q : ℝ} {hq : 0 < q}
    (Δ : WeakGrassmannPlucker (Matroid.unif 2 (m + 1)) (TriangularHyperfield q hq))
    (a b c d : Fin (m + 1)) (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (hbd : b ≠ d) (had : a ≠ d) (hbc : b ≠ c) :
    (Δ.basisWeights {a, b} * Δ.basisWeights {c, d}) ^ (1 / q) ≤
      (Δ.basisWeights {a, c} * Δ.basisWeights {b, d}) ^ (1 / q) +
        (Δ.basisWeights {a, d} * Δ.basisWeights {b, c}) ^ (1 / q) := by
  have hrank : (Matroid.unif 2 (m + 1)).rank = 2 := by rw [unif_rank_eq]; omega
  have h2 : 2 ≤ (Matroid.unif 2 (m + 1)).rank := by omega
  let z : Fin ((Matroid.unif 2 (m + 1)).rank - 2) → Fin (m + 1) :=
    fun k ↦ Fin.elim0 ⟨k.val, by omega⟩
  have hp := (TriangularHyperfield.zero_mem_haddList_three_iff.mp
    (Δ.plucker h2 ![a, b, c, d] z)).1
  have h0 : ![a, b, c, d] 0 = a := rfl
  have h1 : ![a, b, c, d] 1 = b := rfl
  have h2' : ![a, b, c, d] 2 = c := rfl
  have h3 : ![a, b, c, d] 3 = d := rfl
  simp only [TriangularHyperfield.neg_eq_self, TriangularHyperfield.toNNReal_mul,
    NNReal.coe_mul, h0, h1, h2', h3] at hp
  rw [basisWeights_pair_of_ne hm Δ hab z, basisWeights_pair_of_ne hm Δ hcd z,
    basisWeights_pair_of_ne hm Δ hac z, basisWeights_pair_of_ne hm Δ hbd z,
    basisWeights_pair_of_ne hm Δ had z, basisWeights_pair_of_ne hm Δ hbc z] at hp
  exact hp

private lemma hasTriangularLorentzianInclusion_of_mem_ptolemaicNegTypeExpSet {m : ℕ} (hm : 1 ≤ m)
    {q : ℝ} (hq_mem : q ∈ Metric.ptolemaicNegTypeExpSet m) :
    HasTriangularLorentzianInclusion (Matroid.unif 2 (m + 1)) q := by
  intro hq Δ
  let w := Δ.basisWeights
  have hw_pos : ∀ B : Finset (Fin (m + 1)), B.card = 2 → 0 < w B := fun B hB ↦ by
    rw [show w B = Δ.basisWeights B from rfl, Δ.basisWeights_pos_iff, unif_isBase_iff (by omega)]
    exact_mod_cast hB
  have hnn : ∀ B, 0 ≤ w B := Δ.basisWeights_nonneg
  have hsupp : ∀ B : Finset (Fin (m + 1)),
      w B ≠ 0 ↔ (Matroid.unif 2 (m + 1)).IsBase (B : Set (Fin (m + 1))) :=
    Δ.basisWeights_ne_zero_iff
  rw [isInProjectiveLorentzianSpace_unifTwo_iff (by omega) hnn hsupp,
    Matrix.hasLorentzianSignature_iff, ← QuadraticForm.hasLorentzianBound_iff,
    QuadraticForm.hasLorentzianBound_iff_exists_ker]
  have hcard_fn : ∀ B : Finset (Fin (m + 1)), w B ≠ 0 → B.card = 2 := fun B hB ↦ by
    have hb := (hsupp B).mp hB; rw [unif_isBase_iff (by omega)] at hb
    exact Nat.cast_injective (by simpa using hb)
  let c : Fin m → ℝ := fun i ↦ w {i.castSucc, Fin.last m}
  have hc_pos : ∀ i : Fin m, 0 < c i := fun i ↦
    hw_pos _ (Finset.card_pair (Fin.castSucc_ne_last i))
  let φ : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ := ∑ i : Fin m, c i • LinearMap.proj i.castSucc
  refine ⟨φ, fun x hx ↦ ?_⟩
  have hker : ∑ i : Fin m, c i * x i.castSucc = 0 := by simpa [φ, LinearMap.sum_apply] using hx
  let u : Fin m → ℝ := fun i ↦ c i * x i.castSucc
  have hx_eq : ∀ i : Fin m, x i.castSucc = u i / c i := fun i ↦ by
    dsimp [u]; field_simp [(hc_pos i).ne']
  rw [unifTwo_hessian_quad_split w hcard_fn x]
  have hcross : ∑ i : Fin m, x i.castSucc * w {i.castSucc, Fin.last m} = 0 := by
    convert hker using 2 with i; dsimp [u, c]; ring
  rw [hcross, mul_zero, add_zero]
  have hd_term : ∀ a b c' d : Fin m, a ≠ b → c' ≠ d →
      (w {a.castSucc, b.castSucc} * w {c'.castSucc, d.castSucc}) ^ (1 / q) /
          (c a * c b * c c' * c d) ^ (1 / q) =
        invertedKernel w q a b * invertedKernel w q c' d := fun a b c' d hab hcd' ↦ by
    simp only [invertedKernel, hab, hcd', ↓reduceIte, c]
    have hwa := hw_pos _ (Finset.card_pair (Fin.castSucc_inj.ne.mpr hab))
    have hwc := hw_pos _ (Finset.card_pair (Fin.castSucc_inj.ne.mpr hcd'))
    rw [← Real.mul_rpow (div_nonneg hwa.le (mul_pos (hc_pos a) (hc_pos b)).le)
        (div_nonneg hwc.le (mul_pos (hc_pos c') (hc_pos d)).le),
      ← Real.div_rpow (mul_pos hwa hwc).le
        (mul_pos (mul_pos (mul_pos (hc_pos a) (hc_pos b)) (hc_pos c')) (hc_pos d)).le]
    congr 1; field_simp [(hc_pos a).ne', (hc_pos b).ne', (hc_pos c').ne', (hc_pos d).ne']
  have hinv_nn : ∀ u v : Fin m, 0 ≤ invertedKernel w q u v := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; simp [invertedKernel]
    · simp only [invertedKernel, huv, ↓reduceIte]
      exact Real.rpow_nonneg (div_nonneg
        (hw_pos _ (Finset.card_pair (Fin.castSucc_inj.ne.mpr huv))).le
        (mul_pos (hc_pos u) (hc_pos v)).le) _
  let inst : MetricSpace (Fin m) :=
    { dist := invertedKernel w q
      dist_self := fun i ↦ by simp [invertedKernel]
      dist_comm := fun i j ↦ by
        by_cases hij : i = j
        · subst hij; rfl
        · simp [invertedKernel, hij, Ne.symm hij, Finset.pair_comm i.castSucc, mul_comm]
      dist_triangle := fun i j k ↦ by
        by_cases hik : i = k
        · subst hik; simp only [invertedKernel, ↓reduceIte]
          exact add_nonneg (hinv_nn i j) (hinv_nn j i)
        by_cases hij : i = j
        · subst hij; simp [invertedKernel]
        by_cases hjk : j = k
        · subst hjk; simp [invertedKernel]
        have hp := plucker_three_ineq hm Δ i.castSucc k.castSucc j.castSucc (Fin.last m)
          (Fin.castSucc_inj.ne.mpr hik) (Fin.castSucc_ne_last j)
          (Fin.castSucc_inj.ne.mpr hij) (Fin.castSucc_ne_last k)
          (Fin.castSucc_ne_last i) (Fin.castSucc_inj.ne.mpr hjk).symm
        have hden : 0 < (c i * c j * c k) ^ (1 / q) :=
          Real.rpow_pos_of_pos (mul_pos (mul_pos (hc_pos i) (hc_pos j)) (hc_pos k)) _
        have hsc := div_le_div_of_nonneg_right hp hden.le
        rw [add_div] at hsc
        have hrw : ∀ a b d : Fin m, a ≠ b → c a * c b * c d = c i * c j * c k →
            (w {a.castSucc, b.castSucc} * c d) ^ (1 / q) / (c i * c j * c k) ^ (1 / q) =
              invertedKernel w q a b := fun a b d hab heq ↦ by
          rw [← heq]
          simp only [invertedKernel, hab, ↓reduceIte]
          rw [← Real.div_rpow
            (mul_pos (hw_pos _ (Finset.card_pair (Fin.castSucc_inj.ne.mpr hab))) (hc_pos d)).le
            (mul_pos (mul_pos (hc_pos a) (hc_pos b)) (hc_pos d)).le]
          congr 1
          dsimp only [c]
          field_simp [(hw_pos _ (Finset.card_pair (Fin.castSucc_ne_last a))).ne',
            (hw_pos _ (Finset.card_pair (Fin.castSucc_ne_last b))).ne',
            (hw_pos _ (Finset.card_pair (Fin.castSucc_ne_last d))).ne']
        have hrw3 :
            (c i * w {j.castSucc, k.castSucc}) ^ (1 / q) / (c i * c j * c k) ^ (1 / q) =
              invertedKernel w q j k := by
          simp only [invertedKernel, hjk, ↓reduceIte]
          rw [← Real.div_rpow
            (mul_pos (hc_pos i) (hw_pos _ (Finset.card_pair (Fin.castSucc_inj.ne.mpr hjk)))).le
            (mul_pos (mul_pos (hc_pos i) (hc_pos j)) (hc_pos k)).le]
          congr 1
          dsimp only [c]
          field_simp [(hw_pos _ (Finset.card_pair (Fin.castSucc_ne_last i))).ne',
            (hw_pos _ (Finset.card_pair (Fin.castSucc_ne_last j))).ne',
            (hw_pos _ (Finset.card_pair (Fin.castSucc_ne_last k))).ne']
        have h1 := hrw i k j hik (by ring)
        have h2 := hrw i j k hij (by ring)
        dsimp only [c] at h1 h2 hrw3
        rw [Finset.pair_comm k.castSucc j.castSucc] at hsc
        rwa [h1, h2, hrw3] at hsc
      eq_of_dist_eq_zero := fun {i j} hij ↦ by
        by_contra hne
        simp only [invertedKernel, hne, ↓reduceIte] at hij
        exact (Real.rpow_pos_of_pos (div_pos (hw_pos _ (Finset.card_pair
          (Fin.castSucc_inj.ne.mpr hne))) (mul_pos (hc_pos i) (hc_pos j))) _).ne' hij }
  have hptol : @Metric.IsPtolemaic (Fin m) inst.toPseudoMetricSpace := by
    refine @Metric.IsPtolemaic.mk (Fin m) inst.toPseudoMetricSpace fun i j k l ↦ ?_
    by_cases hdeg : ¬ (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l)
    · exact @Metric.degenerate_ptolemy (Fin m) inst.toPseudoMetricSpace i j k l hdeg
    push Not at hdeg
    obtain ⟨hij, hik, hil, hjk, hjl, hkl⟩ := hdeg
    have hp := plucker_three_ineq hm Δ i.castSucc j.castSucc k.castSucc l.castSucc
      (Fin.castSucc_inj.ne.mpr hij) (Fin.castSucc_inj.ne.mpr hkl)
      (Fin.castSucc_inj.ne.mpr hik) (Fin.castSucc_inj.ne.mpr hjl)
      (Fin.castSucc_inj.ne.mpr hil) (Fin.castSucc_inj.ne.mpr hjk)
    have hden : 0 < (c i * c j * c k * c l) ^ (1 / q) :=
      Real.rpow_pos_of_pos (mul_pos (mul_pos (mul_pos (hc_pos i) (hc_pos j)) (hc_pos k))
        (hc_pos l)) _
    have hsc := div_le_div_of_nonneg_right hp hden.le
    rw [add_div] at hsc
    have h1 := hd_term i j k l hij hkl
    have h2 := hd_term i k j l hik hjl
    have h3 := hd_term i l j k hil hjk
    rw [show c i * c k * c j * c l = c i * c j * c k * c l by ring] at h2
    rw [show c i * c l * c j * c k = c i * c j * c k * c l by ring] at h3
    change invertedKernel w q i j * invertedKernel w q k l ≤
      invertedKernel w q i k * invertedKernel w q j l +
        invertedKernel w q i l * invertedKernel w q j k
    rwa [h1, h2, h3] at hsc
  have hneg : @Metric.HasNegType (Fin m) inst.toPseudoMetricSpace q :=
    (Metric.mem_ptolemaicNegTypeExpSet_iff.mp hq_mem).2 (Fin m) (Fintype.card_fin m)
  have hnonpos := @Metric.HasNegType.negTypeForm_nonpos (Fin m) (Fin m)
    inst.toPseudoMetricSpace _ q hneg id u hker
  have hform :
      (∑ i : Fin m, ∑ j : Fin m, x i.castSucc * x j.castSucc *
          if i = j then 0 else w {i.castSucc, j.castSucc}) =
        @Metric.negTypeForm (Fin m) (Fin m) _ (@dist (Fin m) inst.toDist) q id u := by
    simp only [Metric.negTypeForm_def, id_eq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change _ = u i * u j * invertedKernel w q i j ^ q
    by_cases hij : i = j
    · subst hij; simp [invertedKernel, Real.zero_rpow hq.ne']
    · have hrp : invertedKernel w q i j ^ q = w {i.castSucc, j.castSucc} / (c i * c j) := by
        simp only [invertedKernel, hij, ↓reduceIte, c, one_div]
        exact Real.rpow_inv_rpow (div_nonneg (hw_pos _ (Finset.card_pair
          (Fin.castSucc_inj.ne.mpr hij))).le (mul_pos (hc_pos i) (hc_pos j)).le) hq.ne'
      simp only [hrp, hij, ↓reduceIte, hx_eq i, hx_eq j]
      field_simp [(hc_pos i).ne', (hc_pos j).ne']
  rwa [hform]

private noncomputable def extendedDelta {X : Type*} [MetricSpace X]
    {q : ℝ} (hq : 0 < q) (a b : Option X) : TriangularHyperfield q hq :=
  match a, b with
  | some x, some y => TriangularHyperfield.ofNNReal (Real.toNNReal (dist x y ^ q))
  | some _, none => 1
  | none, some _ => 1
  | none, none => 0

private lemma extendedDelta_some_some {X : Type*} [MetricSpace X] {q : ℝ} (hq : 0 < q)
    (x y : X) : ((extendedDelta hq (some x) (some y)).toNNReal : ℝ) = dist x y ^ q := by
  dsimp only [extendedDelta]
  rw [TriangularHyperfield.toNNReal_ofNNReal, Real.coe_toNNReal _ (Real.rpow_nonneg dist_nonneg q)]

private lemma extendedDelta_some_none {X : Type*} [MetricSpace X] {q : ℝ} (hq : 0 < q) (x : X) :
    ((extendedDelta hq (some x) none).toNNReal : ℝ) = 1 := by
  dsimp only [extendedDelta]; rw [TriangularHyperfield.toNNReal_one]; rfl

private lemma extendedDelta_self {X : Type*} [MetricSpace X] {q : ℝ} (hq : 0 < q)
    (a : Option X) : extendedDelta hq a a = 0 := by
  cases a with
  | none => rfl
  | some x =>
    apply TriangularHyperfield.toNNReal_inj.mp
    rw [← NNReal.coe_inj, extendedDelta_some_some hq x x, TriangularHyperfield.toNNReal_zero,
      NNReal.coe_zero, dist_self, Real.zero_rpow hq.ne']

private lemma extendedDelta_symm {X : Type*} [MetricSpace X] {q : ℝ} (hq : 0 < q)
    (a b : Option X) : extendedDelta hq a b = extendedDelta hq b a := by
  cases a <;> cases b <;> simp [extendedDelta, dist_comm]

private lemma extendedDelta_ne_zero_iff {X : Type*} [MetricSpace X] {q : ℝ} (hq : 0 < q)
    (a b : Option X) : extendedDelta hq a b ≠ 0 ↔ a ≠ b := by
  cases a with
  | none => cases b <;> simp [extendedDelta]
  | some x =>
    cases b with
    | none => simp [extendedDelta]
    | some y =>
      simp only [ne_eq, Option.some.injEq]
      rw [← TriangularHyperfield.toNNReal_inj, ← NNReal.coe_inj, extendedDelta_some_some hq x y,
        TriangularHyperfield.toNNReal_zero, NNReal.coe_zero,
        (Real.rpow_eq_zero_iff_of_nonneg dist_nonneg).trans (and_iff_left hq.ne'), dist_eq_zero]

private noncomputable def extendedDist {X : Type*} [MetricSpace X] (a b : Option X) : ℝ :=
  match a, b with
  | some x, some y => dist x y
  | some _, none => 1
  | none, some _ => 1
  | none, none => 0

private lemma extendedDist_self {X : Type*} [MetricSpace X] (a : Option X) :
    extendedDist a a = 0 := by cases a <;> simp [extendedDist]

private lemma extendedDist_symm {X : Type*} [MetricSpace X] (a b : Option X) :
    extendedDist a b = extendedDist b a := by cases a <;> cases b <;> simp [extendedDist, dist_comm]

private lemma extendedDist_nonneg {X : Type*} [MetricSpace X] (a b : Option X) :
    0 ≤ extendedDist a b := by cases a <;> cases b <;> simp [extendedDist, dist_nonneg]

private lemma extendedDelta_rpow_inv {X : Type*} [MetricSpace X] {q : ℝ} (hq : 0 < q)
    (a b : Option X) : ((extendedDelta hq a b).toNNReal : ℝ) ^ (1 / q) = extendedDist a b := by
  cases a with
  | none =>
    cases b <;> simp [extendedDelta, extendedDist, one_div, Real.zero_rpow (inv_ne_zero hq.ne')]
  | some x =>
    cases b with
    | none => simp [extendedDelta, extendedDist]
    | some y =>
      rw [extendedDelta_some_some hq x y, extendedDist, one_div,
        Real.rpow_rpow_inv dist_nonneg hq.ne']

private lemma extendedDist_ptolemy {X : Type*} [MetricSpace X] [Metric.IsPtolemaic X]
    (a b c d : Option X) :
    extendedDist a b * extendedDist c d ≤
      extendedDist a c * extendedDist b d + extendedDist a d * extendedDist b c := by
  by_cases hdeg : ¬ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
  · rcases not_and_or.mp hdeg with h | hdeg
    · rw [not_ne_iff.mp h, extendedDist_self, zero_mul]
      exact add_nonneg (mul_nonneg (extendedDist_nonneg _ _) (extendedDist_nonneg _ _))
        (mul_nonneg (extendedDist_nonneg _ _) (extendedDist_nonneg _ _))
    rcases not_and_or.mp hdeg with h | hdeg
    · rw [not_ne_iff.mp h, extendedDist_self, zero_mul, zero_add, extendedDist_symm c b,
        mul_comm (extendedDist c d)]
    rcases not_and_or.mp hdeg with h | hdeg
    · rw [not_ne_iff.mp h, extendedDist_self, zero_mul, add_zero, extendedDist_symm d b,
        extendedDist_symm d c, mul_comm (extendedDist c d)]
    rcases not_and_or.mp hdeg with h | hdeg
    · rw [not_ne_iff.mp h, extendedDist_self, mul_zero, add_zero]
    rcases not_and_or.mp hdeg with h | hcd
    · rw [not_ne_iff.mp h, extendedDist_self, mul_zero, zero_add, extendedDist_symm d c]
    · rw [not_ne_iff.mp hcd, extendedDist_self, mul_zero]
      exact add_nonneg (mul_nonneg (extendedDist_nonneg _ _) (extendedDist_nonneg _ _))
        (mul_nonneg (extendedDist_nonneg _ _) (extendedDist_nonneg _ _))
  push Not at hdeg
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hdeg
  cases a with
  | none =>
    cases b with
    | none => exact absurd rfl hab
    | some y =>
      cases c with
      | none => exact absurd rfl hac
      | some z =>
        cases d with
        | none => exact absurd rfl had
        | some w =>
          simp only [extendedDist, one_mul]
          linarith [dist_triangle z y w, dist_comm z y]
  | some x =>
    cases b with
    | none =>
      cases c with
      | none => exact absurd rfl hbc
      | some z =>
        cases d with
        | none => exact absurd rfl hbd
        | some w =>
          simp only [extendedDist, one_mul, mul_one]
          linarith [dist_triangle z x w, dist_comm z x]
    | some y =>
      cases c with
      | none =>
        cases d with
        | none => exact absurd rfl hcd
        | some w =>
          simp only [extendedDist, mul_one, one_mul]
          linarith [dist_triangle x w y, dist_comm w y]
      | some z =>
        cases d with
        | none =>
          simp only [extendedDist, mul_one, one_mul]
          linarith [dist_triangle x z y, dist_comm z y]
        | some w =>
          simp only [extendedDist]; exact Metric.ptolemy_ineq x y z w

private noncomputable def ptolemaicWeakGP {X : Type*} [MetricSpace X] [Metric.IsPtolemaic X]
    (m : ℕ) (hm : 1 ≤ m) (eOpt : Fin (m + 1) ≃ Option X) {q : ℝ} (hq : 0 < q) :
    WeakGrassmannPlucker (Matroid.unif 2 (m + 1)) (TriangularHyperfield q hq) :=
  let hrank : (Matroid.unif 2 (m + 1)).rank = 2 := by rw [unif_rank_eq]; omega
  let i₀ : Fin (Matroid.unif 2 (m + 1)).rank := ⟨0, by omega⟩
  let i₁ : Fin (Matroid.unif 2 (m + 1)).rank := ⟨1, by omega⟩
  { toFun := fun x ↦ extendedDelta hq (eOpt (x i₀)) (eOpt (x i₁))
    alt_not_inj' := fun x hx ↦ by
      have hsame : x i₀ = x i₁ := by
        by_contra hne
        apply hx
        intro a b hab
        have ha : (a : ℕ) = 0 ∨ (a : ℕ) = 1 := by omega
        have hb : (b : ℕ) = 0 ∨ (b : ℕ) = 1 := by omega
        rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1
        · exact Fin.ext (ha0.trans hb0.symm)
        · exact absurd (by rw [← show a = i₀ from Fin.ext ha0, hab,
            show b = i₁ from Fin.ext hb1]) hne
        · exact absurd (by rw [← show b = i₀ from Fin.ext hb0, ← hab,
            show a = i₁ from Fin.ext ha1]) hne
        · exact Fin.ext (ha1.trans hb1.symm)
      rw [hsame]; exact extendedDelta_self hq _
    alt_perm' := fun σ x ↦ by
      rw [TriangularHyperfield.neg_one_eq_one, ite_self, one_mul]
      have h0 : σ i₀ = i₀ ∨ σ i₀ = i₁ := by
        rcases (by omega : (σ i₀ : ℕ) = 0 ∨ (σ i₀ : ℕ) = 1) with h | h <;>
          [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
      have h1 : σ i₁ = i₀ ∨ σ i₁ = i₁ := by
        rcases (by omega : (σ i₁ : ℕ) = 0 ∨ (σ i₁ : ℕ) = 1) with h | h <;>
          [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
      have hne : σ i₀ ≠ σ i₁ := σ.injective.ne (Fin.ne_of_val_ne (by simp [i₀, i₁]))
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · exact absurd (h0.trans h1.symm) hne
      · simp [Function.comp_apply, h0, h1]
      · simp [Function.comp_apply, h0, h1, extendedDelta_symm]
      · exact absurd (h0.trans h1.symm) hne
    support_eq_isBase' := fun x hx ↦ by
      rw [extendedDelta_ne_zero_iff, ne_eq, eOpt.injective.eq_iff]
      have hx01 : x i₀ ≠ x i₁ := hx.ne (Fin.ne_of_val_ne (by simp [i₀, i₁]))
      have hrange : Set.range x = {x i₀, x i₁} := by
        ext z; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨a, rfl⟩
          rcases (by omega : (a : ℕ) = 0 ∨ (a : ℕ) = 1) with ha0 | ha1
          · exact Or.inl (congrArg x (Fin.ext ha0))
          · exact Or.inr (congrArg x (Fin.ext ha1))
        · rintro (rfl | rfl) <;> [exact ⟨i₀, rfl⟩; exact ⟨i₁, rfl⟩]
      rw [hrange, unif_isBase_iff (by omega), Set.encard_pair hx01]
      simp [hx01]
    plucker' := fun h2 y z ↦ by
      rw [TriangularHyperfield.zero_mem_haddList_three_iff]
      have hpt : ∀ a b : Fin (m + 1),
          (pluckerTuple h2 a b z) i₀ = a ∧ (pluckerTuple h2 a b z) i₁ = b := fun a b ↦
        ⟨pluckerTuple_apply_zero h2 a b z, pluckerTuple_apply_one h2 a b z⟩
      simp only [TriangularHyperfield.neg_eq_self, TriangularHyperfield.toNNReal_mul,
        NNReal.coe_mul, (hpt _ _).1, (hpt _ _).2]
      have hprod : ∀ a b c d : Option X,
          (((extendedDelta hq a b).toNNReal : ℝ) * ((extendedDelta hq c d).toNNReal : ℝ)) ^
              (1 / q) =
            extendedDist a b * extendedDist c d := fun a b c d ↦ by
        rw [Real.mul_rpow (NNReal.coe_nonneg _) (NNReal.coe_nonneg _),
          extendedDelta_rpow_inv, extendedDelta_rpow_inv]
      rw [hprod, hprod, hprod]
      refine ⟨extendedDist_ptolemy _ _ _ _, ?_, ?_⟩
      · simpa only [extendedDist_symm (eOpt (y 2)) (eOpt (y 1)), add_comm] using
          extendedDist_ptolemy (eOpt (y 0)) (eOpt (y 2)) (eOpt (y 1)) (eOpt (y 3))
      · simpa only [extendedDist_symm (eOpt (y 3)) (eOpt (y 1)),
          extendedDist_symm (eOpt (y 3)) (eOpt (y 2)), add_comm] using
          extendedDist_ptolemy (eOpt (y 0)) (eOpt (y 3)) (eOpt (y 1)) (eOpt (y 2)) }

private lemma mem_ptolemaicNegTypeExpSet_of_hasTriangularLorentzianInclusion {m : ℕ} (hm : 1 ≤ m)
    {q : ℝ} (hq : 0 < q) (hinc : HasTriangularLorentzianInclusion (Matroid.unif 2 (m + 1)) q) :
    q ∈ Metric.ptolemaicNegTypeExpSet m := by
  refine Metric.mem_ptolemaicNegTypeExpSet_iff.mpr ⟨hq, fun X _ _ _ hcard ↦ ?_⟩
  rw [Metric.hasNegType_iff_forall_fintype]
  intro v_X hv_X
  let eX : Fin m ≃ X := ((Fintype.equivFin X).trans (finCongr hcard)).symm
  let v : Fin m → ℝ := v_X ∘ eX
  have hv_sum : ∑ i : Fin m, v i = 0 := by
    change ∑ i : Fin m, v_X (eX i) = 0
    rwa [Fintype.sum_equiv eX (fun i ↦ v_X (eX i)) v_X fun _ ↦ rfl]
  have hform_eq : Metric.negTypeFormSelf X q v_X = Metric.negTypeForm dist q eX v := by
    simp only [Metric.negTypeFormSelf_def, Metric.negTypeForm_def, v, Function.comp_apply]
    refine (Fintype.sum_equiv eX _ (fun a ↦ ∑ b, v_X a * v_X b * dist a b ^ q) fun i ↦ ?_).symm
    exact Fintype.sum_equiv eX _ (fun b ↦ v_X (eX i) * v_X b * dist (eX i) b ^ q) fun _ ↦ rfl
  rw [hform_eq]
  let eOpt : Fin (m + 1) ≃ Option X :=
    { toFun := Fin.lastCases none (fun i ↦ some (eX i))
      invFun := fun o ↦ match o with | none => Fin.last m | some x => (eX.symm x).castSucc
      left_inv := fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
      right_inv := fun o ↦ by cases o with | none => simp | some x => simp }
  let Δ := ptolemaicWeakGP m hm eOpt hq
  have hlor := hinc.isInProjectiveLorentzianSpace hq Δ
  let w : Finset (Fin (m + 1)) → ℝ := Δ.basisWeights
  have hsig := (isInProjectiveLorentzianSpace_unifTwo_iff (by omega) hlor.1 hlor.2.1).mp hlor
  rw [Matrix.hasLorentzianSignature_iff] at hsig
  have hcard_fn : ∀ B : Finset (Fin (m + 1)), w B ≠ 0 → B.card = 2 := fun B hB ↦ by
    have hb := (hlor.2.1 B).mp hB; rw [unif_isBase_iff (by omega)] at hb
    exact Nat.cast_injective (by simpa using hb)
  have hrank : (Matroid.unif 2 (m + 1)).rank = 2 := by rw [unif_rank_eq]; omega
  let z0 : Fin ((Matroid.unif 2 (m + 1)).rank - 2) → Fin (m + 1) := fun k ↦
    False.elim (by have := k.isLt; omega)
  have hw_ij : ∀ i j : Fin m, i ≠ j → w {i.castSucc, j.castSucc} = dist (eX i) (eX j) ^ q :=
    fun i j hij ↦ by
      rw [show w {i.castSucc, j.castSucc} = Δ.basisWeights {i.castSucc, j.castSucc} from rfl,
        ← basisWeights_pair_of_ne hm Δ (Fin.castSucc_inj.ne.mpr hij) z0]
      dsimp only [Δ, ptolemaicWeakGP, WeakGrassmannPlucker.coe_mk]
      rw [pluckerTuple_apply_zero, pluckerTuple_apply_one]
      simp only [eOpt, Equiv.coe_fn_mk, Fin.lastCases_castSucc, extendedDelta_some_some]
  have hw_ie : ∀ i : Fin m, w {i.castSucc, Fin.last m} = 1 := fun i ↦ by
    rw [show w {i.castSucc, Fin.last m} = Δ.basisWeights {i.castSucc, Fin.last m} from rfl,
      ← basisWeights_pair_of_ne hm Δ (Fin.castSucc_ne_last i) z0]
    dsimp only [Δ, ptolemaicWeakGP, WeakGrassmannPlucker.coe_mk]
    rw [pluckerTuple_apply_zero, pluckerTuple_apply_one]
    simp only [eOpt, Equiv.coe_fn_mk, Fin.lastCases_castSucc, Fin.lastCases_last,
      extendedDelta_some_none]
  let Q := (MvPolynomial.scalarHessian (multiaffineGenPoly w)).toQuadraticForm'
  have hQ_eval : ∀ u : Fin (m + 1) → ℝ,
      Q u = Metric.negTypeForm dist q eX (fun i ↦ u i.castSucc) +
        2 * u (Fin.last m) * ∑ i : Fin m, u i.castSucc := fun u ↦ by
    dsimp only [Q]; rw [unifTwo_hessian_quad_split w hcard_fn u]
    have h1 :
        (∑ i : Fin m, ∑ j : Fin m, u i.castSucc * u j.castSucc *
            if i = j then 0 else w {i.castSucc, j.castSucc}) =
          Metric.negTypeForm dist q eX (fun i ↦ u i.castSucc) := by
      simp only [Metric.negTypeForm_def]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp [Real.zero_rpow hq.ne']
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), hw_ij i j hij]
    rw [h1, Finset.sum_congr rfl fun i _ ↦ by rw [hw_ie i, mul_one]]
  by_contra hpos; push Not at hpos
  let A : ℝ := Metric.negTypeForm dist q eX v
  have hA : 0 < A := hpos
  let ones : Fin m → ℝ := fun _ ↦ 1
  let B : ℝ := ∑ i : Fin m, ∑ j : Fin m, v i * ones j * dist (eX i) (eX j) ^ q
  let C : ℝ := Metric.negTypeForm dist q eX ones
  have hm_pos : (0 : ℝ) < m := by positivity
  let t : ℝ := (|C| + B ^ 2 / A + 1) / (2 * (m : ℝ))
  have ht_pos : 0 < t := div_pos (by positivity) (by positivity)
  let w₁ : Fin (m + 1) → ℝ := Fin.lastCases 0 v
  let w₂ : Fin (m + 1) → ℝ := Fin.lastCases t ones
  have hw1_Q : Q w₁ = A := by
    rw [hQ_eval]
    simp [w₁, A]
  have hw_lin : LinearIndependent ℝ ![w₁, w₂] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have hlast := congrFun hg (Fin.last m)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
      Pi.add_apply, Pi.zero_apply, smul_eq_mul, w₁, w₂, Fin.lastCases_last, mul_zero,
      zero_add] at hlast
    have hg1 : g 1 = 0 := (mul_eq_zero.mp hlast).resolve_right ht_pos.ne'
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hg1, zero_smul,
      add_zero] at hg
    have hg0 : g 0 = 0 := by
      have hQ0 : Q (g 0 • w₁) = 0 := by rw [hg, map_zero]
      rw [Q.map_smul, smul_eq_mul, hw1_Q] at hQ0
      have hQ0' : g 0 ^ 2 * A = 0 := by simpa [sq] using hQ0
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hQ0').resolve_right hA.ne')
    fin_cases i <;> [exact hg0; exact hg1]
  let W : Submodule ℝ (Fin (m + 1) → ℝ) := Submodule.span ℝ (Set.range ![w₁, w₂])
  have hposDef : (Q.restrict W).PosDef := by
    rintro ⟨x, hx⟩ hx0
    have hW : W = Submodule.span ℝ {w₁, w₂} := by simp [W, Matrix.range_cons, Set.pair_comm]
    obtain ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.mp (hW ▸ hx)
    rw [QuadraticMap.restrict_apply]
    change 0 < Q x
    rw [← hc]
    have hc_ne : ¬ (c₁ = 0 ∧ c₂ = 0) := by
      rintro ⟨rfl, rfl⟩; apply hx0; apply Subtype.ext; simpa using hc.symm
    have hsum_m : (∑ i : Fin m, (c₁ • w₁ + c₂ • w₂) i.castSucc) = (m : ℝ) * c₂ := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w₁, w₂, Fin.lastCases_castSucc,
        Finset.sum_add_distrib, ← Finset.mul_sum, hv_sum, mul_zero, zero_add]
      simp [ones, mul_comm]
    have hneg_exp :
        Metric.negTypeForm dist q eX (fun i ↦ (c₁ • w₁ + c₂ • w₂) i.castSucc) =
          c₁ ^ 2 * A + 2 * c₁ * c₂ * B + c₂ ^ 2 * C := by
      simp only [Metric.negTypeForm_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, w₁, w₂,
        Fin.lastCases_castSucc]
      have hexp : ∀ i j : Fin m,
          (c₁ * v i + c₂ * ones i) * (c₁ * v j + c₂ * ones j) * dist (eX i) (eX j) ^ q =
            c₁ ^ 2 * (v i * v j * dist (eX i) (eX j) ^ q) +
              c₁ * c₂ * (v i * ones j * dist (eX i) (eX j) ^ q) +
              c₁ * c₂ * (v j * ones i * dist (eX j) (eX i) ^ q) +
              c₂ ^ 2 * (ones i * ones j * dist (eX i) (eX j) ^ q) := fun i j ↦ by
        rw [dist_comm (eX j) (eX i)]; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hswap : (∑ i : Fin m, ∑ j : Fin m, v j * ones i * dist (eX j) (eX i) ^ q) = B := by
        rw [Finset.sum_comm]
      dsimp only [A, B, C]
      simp only [Metric.negTypeForm_def] at hswap ⊢
      rw [hswap]; ring
    rw [hQ_eval, hneg_exp, hsum_m, show (c₁ • w₁ + c₂ • w₂) (Fin.last m) = c₂ * t by simp [w₁, w₂]]
    rw [show c₁ ^ 2 * A + 2 * c₁ * c₂ * B + c₂ ^ 2 * C + 2 * (c₂ * t) * ((m : ℝ) * c₂) =
        c₁ ^ 2 * A + 2 * c₁ * c₂ * B + (C + 2 * (m : ℝ) * t) * c₂ ^ 2 by ring]
    by_cases hc2 : c₂ = 0
    · subst hc2; simpa using mul_pos (sq_pos_of_ne_zero fun h ↦ hc_ne ⟨h, rfl⟩) hA
    · refine pos_of_mul_pos_right ?_ hA.le
      rw [show A * (c₁ ^ 2 * A + 2 * c₁ * c₂ * B + (C + 2 * (m : ℝ) * t) * c₂ ^ 2) =
          (A * c₁ + B * c₂) ^ 2 + A * (C + 2 * (m : ℝ) * t - B ^ 2 / A) * c₂ ^ 2 by
        field_simp [hA.ne']; ring]
      have hrem : 1 ≤ C + 2 * (m : ℝ) * t - B ^ 2 / A := by
        have h2mt : 2 * (m : ℝ) * t = |C| + B ^ 2 / A + 1 := by dsimp [t]; field_simp [hm_pos.ne']
        linarith [neg_abs_le C]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (mul_pos (mul_pos hA (zero_lt_one.trans_le hrem)) (sq_pos_of_ne_zero hc2))
  change _root_.sigPos Q ≤ 1 at hsig
  have hle := le_sigPos_of_posDef Q hposDef
  rw [finrank_span_eq_card hw_lin, Fintype.card_fin] at hle; omega

/-- **BHKL Proposition 7.5 Correspondence**: for every `n ≥ 4` and `q > 0`, the weak Grassmannian
`Gr_{U_{2,n}}(T_q)` embeds into the projective Lorentzian space `P L_{U_{2,n}}` if and only if
every `(n - 1)`-point Ptolemaic metric space has `q`-negative type. -/
theorem hasTriangularLorentzianInclusion_unifTwo_iff {n : ℕ} (hn : 4 ≤ n) {q : ℝ} (hq : 0 < q) :
    HasTriangularLorentzianInclusion (Matroid.unif 2 n) q ↔
      q ∈ Metric.ptolemaicNegTypeExpSet (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  simp only [Nat.add_sub_cancel]
  exact ⟨fun h ↦ mem_ptolemaicNegTypeExpSet_of_hasTriangularLorentzianInclusion hm hq h,
    fun h ↦ hasTriangularLorentzianInclusion_of_mem_ptolemaicNegTypeExpSet hm h⟩

/-- For every `n ≥ 4`, the triangular Lorentzian threshold `q(n)` of `U_{2,n}` equals the
universal Ptolemaic negative-type exponent `P(n - 1)`. -/
theorem unifTwoThreshold_eq_universalPtolemaicNegTypeExp {n : ℕ} (hn : 4 ≤ n) :
    unifTwoThreshold n = Metric.universalPtolemaicNegTypeExp (n - 1) := by
  rw [unifTwoThreshold_def, triangularThreshold_def, Metric.universalPtolemaicNegTypeExp_def]
  congr 1; ext q; constructor
  · rintro ⟨hq, hinc⟩; exact (hasTriangularLorentzianInclusion_unifTwo_iff hn hq).mp hinc
  · intro hmem
    have hq : 0 < q := (Metric.mem_ptolemaicNegTypeExpSet_iff.mp hmem).1
    exact ⟨hq, (hasTriangularLorentzianInclusion_unifTwo_iff hn hq).mpr hmem⟩

/-- Exact evaluation at `n = 4`: `q(4) = 2`. -/
theorem unifTwoThreshold_four : unifTwoThreshold 4 = 2 := by
  rw [unifTwoThreshold_eq_universalPtolemaicNegTypeExp le_rfl]
  simpa using Metric.universalPtolemaicNegTypeExp_three

/-- Complete-split upper bound on `q(n)` for all `n ≥ 4`:
`q(n) ≤ 2 log_2(n / (n - 2))` for even `n`, and `q(n) ≤ log_2((n + 1) / (n - 3))` for odd `n`. -/
theorem unifTwoThreshold_le_bhklBound {n : ℕ} (hn : 4 ≤ n) :
    unifTwoThreshold n ≤
      if Even n then 2 * Real.logb 2 ((n : ℝ) / ((n : ℝ) - 2))
      else Real.logb 2 (((n : ℝ) + 1) / ((n : ℝ) - 3)) := by
  rw [unifTwoThreshold_eq_universalPtolemaicNegTypeExp hn]
  by_cases hev : Even n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]
    obtain ⟨k, hk_eq⟩ := hev; have hk : 2 ≤ k := by omega
    have hcs := Metric.universalPtolemaicNegTypeExp_le_logb_completeSplit
      (p := k - 1) (r := k) (by omega) hk
    rw [show (k - 1) + k = n - 1 by omega] at hcs
    have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hn_cast : (n : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (by omega : n = 2 * k)
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have hk1_ne : (k : ℝ) - 1 ≠ 0 := by
      have h2k : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hrhs :
        Real.logb 2 ((((k - 1 : ℕ) : ℝ) + 1) * (k : ℝ) / (((k - 1 : ℕ) : ℝ) * ((k : ℝ) - 1))) =
          2 * Real.logb 2 ((n : ℝ) / ((n : ℝ) - 2)) := by
      rw [hk_sub, hn_cast, show ((k : ℝ) - 1 + 1) * (k : ℝ) / (((k : ℝ) - 1) * ((k : ℝ) - 1)) =
          (2 * (k : ℝ) / (2 * (k : ℝ) - 2)) ^ (2 : ℕ) by field_simp [hk_ne, hk1_ne]; ring,
        Real.logb_pow]
      norm_num
    rwa [hrhs] at hcs
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hev)]
    obtain ⟨k, hk_eq⟩ := Nat.not_even_iff_odd.mp hev; have hk : 2 ≤ k := by omega
    have hcs := Metric.universalPtolemaicNegTypeExp_le_logb_completeSplit
      (p := k) (r := k) (by omega) hk
    rw [show k + k = n - 1 by omega] at hcs
    have hn_cast : (n : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk_eq
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have hk1_ne : (k : ℝ) - 1 ≠ 0 := by
      have h2k : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hrhs : (((k : ℝ) + 1) * (k : ℝ)) / ((k : ℝ) * ((k : ℝ) - 1)) =
        ((n : ℝ) + 1) / ((n : ℝ) - 3) := by
      rw [hn_cast, show 2 * (k : ℝ) + 1 - 3 = 2 * ((k : ℝ) - 1) by ring]
      field_simp [hk_ne, hk1_ne]; ring
    rwa [hrhs] at hcs

/-- Asymptotic decay of the uniform rank-`2` triangular threshold: `lim_{n → ∞} q(n) = 0`. -/
theorem tendsto_unifTwoThreshold_atTop :
    Filter.Tendsto unifTwoThreshold Filter.atTop (nhds 0) := by
  have htend := Metric.tendsto_universalPtolemaicNegTypeExp_atTop.comp
    (Filter.tendsto_sub_atTop_nat 1)
  refine htend.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 4] with n hn
  exact (unifTwoThreshold_eq_universalPtolemaicNegTypeExp hn).symm

end UniformTwoCorrespondence

/-! ### 4. Open Uniform Threshold Conjecture -/
section Conjecture

/-- Open Baker–Huh–Kummer–Lorscheid conjecture for the triangular Lorentzian threshold of rank-`2`
uniform matroids: for all `n ≥ 4`,
`q(U_{2,n}) = 2 log_2(n / (n - 2))` if `n` is even, and `log_2((n + 1) / (n - 3))` if `n` is
odd. -/
def BHKLUniformThresholdConjecture : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    unifTwoThreshold n =
      if Even n then 2 * Real.logb 2 ((n : ℝ) / ((n : ℝ) - 2))
      else Real.logb 2 (((n : ℝ) + 1) / ((n : ℝ) - 3))

/-- Definitional unfolding of `Matroid.BHKLUniformThresholdConjecture`. -/
theorem bhklUniformThresholdConjecture_def :
    BHKLUniformThresholdConjecture =
      (∀ n : ℕ, 4 ≤ n →
        unifTwoThreshold n =
          if Even n then 2 * Real.logb 2 ((n : ℝ) / ((n : ℝ) - 2))
          else Real.logb 2 (((n : ℝ) + 1) / ((n : ℝ) - 3))) := by rfl

/-- Characterization of `Matroid.BHKLUniformThresholdConjecture`. -/
theorem bhklUniformThresholdConjecture_iff :
    BHKLUniformThresholdConjecture ↔
      ∀ n : ℕ, 4 ≤ n →
        unifTwoThreshold n =
          if Even n then 2 * Real.logb 2 ((n : ℝ) / ((n : ℝ) - 2))
          else Real.logb 2 (((n : ℝ) + 1) / ((n : ℝ) - 3)) := by rfl

/-- Verification of `Matroid.BHKLUniformThresholdConjecture` at `n = 4`. -/
theorem bhklUniformThresholdConjecture_at_four :
    unifTwoThreshold 4 =
      if Even 4 then 2 * Real.logb 2 ((4 : ℝ) / ((4 : ℝ) - 2))
      else Real.logb 2 (((4 : ℝ) + 1) / ((4 : ℝ) - 3)) := by
  have h4 : Even 4 := ⟨2, rfl⟩
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd h4 h), unifTwoThreshold_four]
  norm_num [Real.logb_self_eq_one one_lt_two]

end Conjecture
end Matroid
end
