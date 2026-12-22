module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.GroupTheory.Complement
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

import Mathlib.Data.Set.Card

/-!
# Spectral Sets and Character Bases on Discrete Abelian Groups

Develops the Hilbert-space theory of discrete spectral sets and translational tilings on arbitrary
additive commutative groups `G` paired with unitary characters `AddChar G Circle`:

1. **Normalized character systems (`PaperLib.AddChar.normalizedCharLp`)**: unit-norm vectors
   $e_{\Omega, \chi}(x) = |\Omega|^{-1/2} \chi(x)$ in $\ell^2(\Omega)$ (`lp (fun _ : Ω ↦ ℂ) 2`),
   discrete spectral pairs (`PaperLib.AddChar.IsDiscreteSpectralPair`), and discrete spectral sets
   (`PaperLib.AddChar.IsDiscreteSpectralSet`).
2. **Orthogonality and complex Hadamard matrix criteria**: finite-dimensional character-sum
   characterization (`PaperLib.AddChar.isDiscreteSpectralPair_iff_ncard_and_sum_eq_zero`) and
   equivalence with `Matrix.IsHadamard` (`PaperLib.AddChar.isHadamard_charEvalMatrix_iff`).
3. **Structural invariances and subgroup descent**: invariance under spatial translation and
   character modulation, subgroup restriction descent
   (`PaperLib.AddChar.IsDiscreteSpectralPair.restrict`), additive isomorphism transport
   (`PaperLib.AddChar.IsDiscreteSpectralPair.map_addEquiv`), and direct-sum zero-padding
   (`PaperLib.AddChar.IsDiscreteSpectralPair.prod_singleton_zero`).
4. **Lagrange cardinality obstruction and finite-torus benchmarks**: divisibility necessity
   `Ω.ncard ∣ Nat.card G` for finite-group tilings, canonical characters
   `PaperLib.ZMod.piCircleAddChar` on `ι → ZMod q`, `[Nontrivial]` witnesses, full-torus
   spectrality, and two-point non-spectrality in `ZMod 3`.

## Main definitions

* `PaperLib.AddChar.normalizedCharLp`: normalized unitary character vector in $\ell^2(\Omega)$.
* `PaperLib.AddChar.IsDiscreteSpectralPair`: orthonormal `HilbertBasis` spectral-pair predicate.
* `PaperLib.AddChar.IsDiscreteSpectralSet`: existence of a unitary character spectrum.
* `PaperLib.AddChar.charEvalMatrix`: complex character evaluation matrix $M_{j, k} = c_j(p_k)$.
* `PaperLib.AddChar.restrictSubgroup`: restriction of unitary characters to an additive subgroup.
* `PaperLib.AddChar.mapAddEquiv`: pushforward of unitary characters along an additive equivalence.
* `PaperLib.AddChar.inlCircle`: zero-extension of unitary characters to a product group.
* `PaperLib.ZMod.piCircleAddChar`: canonical unitary characters on finite discrete tori
  $\iota \to \mathbb{Z}/q\mathbb{Z}$.

## Main results

* `PaperLib.AddChar.inner_normalizedCharLp`, `PaperLib.AddChar.norm_normalizedCharLp_eq_one`.
* `PaperLib.AddChar.isDiscreteSpectralPair_iff_ncard_and_sum_eq_zero`,
  `PaperLib.AddChar.isHadamard_charEvalMatrix_iff`.
* `PaperLib.AddChar.IsDiscreteSpectralPair.vadd_left`,
  `PaperLib.AddChar.isDiscreteSpectralPair_vadd_left_iff`,
  `PaperLib.AddChar.IsDiscreteSpectralSet.vadd`,
  `PaperLib.AddChar.isDiscreteSpectralSet_vadd_iff`,
  `PaperLib.AddChar.IsDiscreteSpectralPair.smul_right`,
  `PaperLib.AddChar.isDiscreteSpectralPair_smul_right_iff`,
  `PaperLib.AddChar.IsDiscreteSpectralPair.restrict`,
  `PaperLib.AddChar.IsDiscreteSpectralPair.map_addEquiv`,
  `PaperLib.AddChar.IsDiscreteSpectralPair.prod_singleton_zero`.
* `PaperLib.AddSubgroup.isComplement_vadd_right_iff`,
  `PaperLib.AddSubgroup.isComplement_image_addEquiv_iff`,
  `PaperLib.AddSubgroup.ncard_dvd_card_of_isComplement`,
  `PaperLib.AddChar.not_exists_isComplement_of_not_ncard_dvd`.
* `PaperLib.ZMod.piCircleAddChar_injective`, `PaperLib.ZMod.piCircleAddChar_surjective`,
  `PaperLib.ZMod.piCircleAddChar_coe_eq_exp`,
  `PaperLib.ZMod.instNontrivialAddCharPiCircle`,
  `PaperLib.ZMod.isDiscreteSpectralPair_univ_pi`,
  `PaperLib.ZMod.not_exists_isComplement_pair_zmod3`,
  `PaperLib.ZMod.not_isDiscreteSpectralSet_pair_zmod3`.

## References

* B. Fuglede, *Commuting self-adjoint partial differential operators and a group theoretic
  problem*, Journal of Functional Analysis 16 (1974), 101–121,
  DOI: `10.1016/0022-1236(74)90072-X`.
* J. C. Lagarias and Y. Wang, *Spectral sets and factorizations of finite abelian groups*,
  Journal of Functional Analysis 145 (1997), 73–98, DOI: `10.1006/jfan.1996.3008`.
* A. Iosevich, A. Mayeli, and J. Pakianathan, *The Fuglede conjecture holds in
  $\mathbb{Z}_p \times \mathbb{Z}_p$*, Analysis & PDE 10 (2017), 757–764,
  DOI: `10.2140/apde.2017.10.757`.
* W. Rudin, *Fourier Analysis on Groups*, John Wiley & Sons (1990),
  DOI: `10.1002/9781118165621`, ISBN `978-0-471-52364-2`.
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, CRC Press (2015),
  DOI: `10.1201/b19172`.
-/

public section
noncomputable section

open Function Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Matrix Pointwise lp

namespace PaperLib.AddChar

/-! ### 1. Normalized unitary character vectors in $\ell^2(\Omega)$ -/

section NormalizedCharLp

variable {G : Type*} [AddCommGroup G]

private lemma circle_mul_star_self (z : Circle) : (z : ℂ) * star (z : ℂ) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]

private lemma star_circle_mul_self (z : Circle) : star (z : ℂ) * (z : ℂ) = 1 := by
  rw [mul_comm, circle_mul_star_self]

private lemma star_circle_mul (z w : Circle) :
    star (z : ℂ) * (w : ℂ) = ((z⁻¹ * w : Circle) : ℂ) := by
  apply mul_left_cancel₀ (Circle.coe_ne_zero z)
  calc
    (z : ℂ) * (star (z : ℂ) * (w : ℂ))
      = ((z : ℂ) * star (z : ℂ)) * (w : ℂ) := by ring
    _ = 1 * (w : ℂ) := by rw [circle_mul_star_self]
    _ = ((z * (z⁻¹ * w) : Circle) : ℂ) := by rw [mul_inv_cancel_left, one_mul]
    _ = (z : ℂ) * ((z⁻¹ * w : Circle) : ℂ) := Circle.coe_mul z (z⁻¹ * w)

private lemma circle_coe_prod {α : Type*} (s : Finset α) (f : α → Circle) :
    ((∏ i ∈ s, f i : Circle) : ℂ) = ∏ i ∈ s, (f i : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Circle.coe_one
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Circle.coe_mul, ih]

/-- The normalized unitary character vector $e_{\Omega, \chi}(x) = |\Omega|^{-1/2} \chi(x)$ in
$\ell^2(\Omega)$ (`lp (fun _ : Ω ↦ ℂ) 2`) for a finite subset $\Omega \subseteq G$. -/
def normalizedCharLp (Ω : Set G) (hΩ : Ω.Finite) (χ : AddChar G Circle) :
    lp (fun _ : Ω ↦ ℂ) 2 :=
  have : Fintype Ω := hΩ.fintype
  ⟨fun x : Ω ↦ ((Ω.ncard : ℝ).sqrt : ℂ)⁻¹ * (χ x.val : ℂ),
    memℓp_gen (E := fun _ : Ω ↦ ℂ)
      (hasSum_fintype fun x : Ω ↦
        ‖((Ω.ncard : ℝ).sqrt : ℂ)⁻¹ * (χ x.val : ℂ)‖ ^ (2 : ℝ≥0∞).toReal).summable⟩

theorem normalizedCharLp_def (Ω : Set G) (hΩ : Ω.Finite) (χ : AddChar G Circle) :
    (normalizedCharLp Ω hΩ χ : ∀ _ : Ω, ℂ) =
      fun x : Ω ↦ ((Ω.ncard : ℝ).sqrt : ℂ)⁻¹ * (χ x.val : ℂ) := by
  rfl

@[simp, grind =]
theorem normalizedCharLp_apply (Ω : Set G) (hΩ : Ω.Finite) (χ : AddChar G Circle) (x : Ω) :
    (normalizedCharLp Ω hΩ χ : ∀ _ : Ω, ℂ) x =
      ((Ω.ncard : ℝ).sqrt : ℂ)⁻¹ * (χ x.val : ℂ) := by
  rfl

private lemma inv_sqrt_mul_conj (n : ℕ) :
    star (((n : ℝ).sqrt : ℂ)⁻¹) * (((n : ℝ).sqrt : ℂ)⁻¹) = (n : ℂ)⁻¹ := by
  rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]

/-- The $\ell^2(\Omega)$ inner product of two normalized unitary characters equals
$|\Omega|^{-1} \sum_{x \in \Omega} \overline{\chi_1(x)}\,\chi_2(x)$. -/
theorem inner_normalizedCharLp (Ω : Set G) (hΩ : Ω.Finite) (χ₁ χ₂ : AddChar G Circle) :
    ⟪normalizedCharLp Ω hΩ χ₁, normalizedCharLp Ω hΩ χ₂⟫_ℂ =
      (Ω.ncard : ℂ)⁻¹ * ∑ x ∈ hΩ.toFinset, star (χ₁ x : ℂ) * (χ₂ x : ℂ) := by
  classical
  have : Finite Ω := hΩ.to_subtype
  cases nonempty_fintype Ω
  rw [lp.inner_eq_tsum, tsum_fintype, Finset.mul_sum]
  have heq : hΩ.toFinset = (Finset.univ : Finset Ω).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext g; simp
  rw [heq, Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  dsimp only [Function.Embedding.coeFn_mk]
  rw [RCLike.inner_apply, normalizedCharLp_apply, normalizedCharLp_apply, ← Complex.star_def,
    star_mul]
  calc
    (((Ω.ncard : ℝ).sqrt : ℂ)⁻¹ * (χ₂ x.val : ℂ)) *
        (star (χ₁ x.val : ℂ) * star (((Ω.ncard : ℝ).sqrt : ℂ)⁻¹))
      = (star (((Ω.ncard : ℝ).sqrt : ℂ)⁻¹) * (((Ω.ncard : ℝ).sqrt : ℂ)⁻¹)) *
          (star (χ₁ x.val : ℂ) * (χ₂ x.val : ℂ)) := by ring
    _ = (Ω.ncard : ℂ)⁻¹ * (star (χ₁ x.val : ℂ) * (χ₂ x.val : ℂ)) := by rw [inv_sqrt_mul_conj]

/-- Every normalized unitary character has unit $\ell^2(\Omega)$ norm on any nonempty finite set
$\Omega \subseteq G$. -/
@[simp]
theorem norm_normalizedCharLp_eq_one {Ω : Set G} (hΩ : Ω.Finite) (hne : Ω.Nonempty)
    (χ : AddChar G Circle) :
    ‖normalizedCharLp Ω hΩ χ‖ = 1 := by
  have hpos : 0 < Ω.ncard := (Set.ncard_pos hΩ).mpr hne
  have hcard_ne : (Ω.ncard : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hinner : ⟪normalizedCharLp Ω hΩ χ, normalizedCharLp Ω hΩ χ⟫_ℂ = 1 := by
    rw [inner_normalizedCharLp]
    have hunit : ∀ x ∈ hΩ.toFinset, star (χ x : ℂ) * (χ x : ℂ) = 1 :=
      fun x _ ↦ star_circle_mul_self (χ x)
    rw [Finset.sum_congr rfl hunit, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Set.ncard_eq_toFinset_card Ω hΩ, inv_mul_cancel₀ hcard_ne]
  have hsq : ‖normalizedCharLp Ω hΩ χ‖ ^ 2 = 1 := by
    have hre := congrArg RCLike.re hinner
    rwa [← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.one_re] at hre
  nlinarith [norm_nonneg (normalizedCharLp Ω hΩ χ)]

/-! ### 2. Discrete spectral pairs, spectral sets, and Hadamard criteria -/

/-- A subset $\Lambda \subseteq \widehat{G}_{\mathrm{u}}$ forms a **discrete spectral pair** with
$\Omega \subseteq G$ if $\Omega$ is finite and nonempty, $\Lambda$ is finite, and the normalized
unitary characters $\{e_{\Omega, \chi}\}_{\chi \in \Lambda}$ form an orthonormal `HilbertBasis` of
$\ell^2(\Omega)$. -/
def IsDiscreteSpectralPair (Ω : Set G) (Λ : Set (AddChar G Circle)) : Prop :=
  ∃ hΩ : Ω.Finite, Ω.Nonempty ∧ Λ.Finite ∧
    ∃ b : HilbertBasis Λ ℂ (lp (fun _ : Ω ↦ ℂ) 2),
      ∀ χ : Λ, b χ = normalizedCharLp Ω hΩ χ.val

theorem isDiscreteSpectralPair_def (Ω : Set G) (Λ : Set (AddChar G Circle)) :
    IsDiscreteSpectralPair Ω Λ =
      (∃ hΩ : Ω.Finite, Ω.Nonempty ∧ Λ.Finite ∧
        ∃ b : HilbertBasis Λ ℂ (lp (fun _ : Ω ↦ ℂ) 2),
          ∀ χ : Λ, b χ = normalizedCharLp Ω hΩ χ.val) := by
  rfl

@[grind =]
theorem isDiscreteSpectralPair_iff {Ω : Set G} {Λ : Set (AddChar G Circle)} :
    IsDiscreteSpectralPair Ω Λ ↔
      ∃ hΩ : Ω.Finite, Ω.Nonempty ∧ Λ.Finite ∧
        ∃ b : HilbertBasis Λ ℂ (lp (fun _ : Ω ↦ ℂ) 2),
          ∀ χ : Λ, b χ = normalizedCharLp Ω hΩ χ.val :=
  Iff.rfl

/-- The spatial support $\Omega$ of a discrete spectral pair is finite. -/
theorem IsDiscreteSpectralPair.finite_left {Ω : Set G} {Λ : Set (AddChar G Circle)}
    (h : IsDiscreteSpectralPair Ω Λ) : Ω.Finite :=
  h.1

/-- The spatial support $\Omega$ of a discrete spectral pair is nonempty. -/
theorem IsDiscreteSpectralPair.nonempty {Ω : Set G} {Λ : Set (AddChar G Circle)}
    (h : IsDiscreteSpectralPair Ω Λ) : Ω.Nonempty :=
  h.2.1

/-- The character spectrum $\Lambda$ of a discrete spectral pair is finite. -/
theorem IsDiscreteSpectralPair.finite_right {Ω : Set G} {Λ : Set (AddChar G Circle)}
    (h : IsDiscreteSpectralPair Ω Λ) : Λ.Finite :=
  h.2.2.1

/-- A nonempty finite subset $\Omega \subseteq G$ is a **discrete spectral set** if it admits a
unitary character spectrum $\Lambda \subseteq \widehat{G}_{\mathrm{u}}$. -/
def IsDiscreteSpectralSet (Ω : Set G) : Prop :=
  ∃ Λ : Set (AddChar G Circle), IsDiscreteSpectralPair Ω Λ

theorem isDiscreteSpectralSet_def (Ω : Set G) :
    IsDiscreteSpectralSet Ω = ∃ Λ : Set (AddChar G Circle), IsDiscreteSpectralPair Ω Λ := by
  rfl

@[grind =]
theorem isDiscreteSpectralSet_iff {Ω : Set G} :
    IsDiscreteSpectralSet Ω ↔ ∃ Λ : Set (AddChar G Circle), IsDiscreteSpectralPair Ω Λ :=
  Iff.rfl

private lemma norm_inner_normalizedCharLp_single_sq [DecidableEq G] (Ω : Set G) (hΩ : Ω.Finite)
    (hne : Ω.Nonempty) (χ : AddChar G Circle) (x : Ω) :
    ‖⟪normalizedCharLp Ω hΩ χ, lp.single 2 x (1 : ℂ)⟫_ℂ‖ ^ 2 = (Ω.ncard : ℝ)⁻¹ := by
  have : Finite Ω := hΩ.to_subtype
  cases nonempty_fintype Ω
  have hpos : (0 : ℝ) < Ω.ncard := Nat.cast_pos.mpr ((Set.ncard_pos hΩ).mpr hne)
  rw [lp.inner_eq_tsum, tsum_fintype]
  have hsum : (∑ y : Ω, ⟪(normalizedCharLp Ω hΩ χ : ∀ _ : Ω, ℂ) y,
      (lp.single 2 x (1 : ℂ) : ∀ _ : Ω, ℂ) y⟫_ℂ) =
      star ((normalizedCharLp Ω hΩ χ : ∀ _ : Ω, ℂ) x) := by
    rw [Finset.sum_eq_single x]
    · simp [RCLike.inner_apply]
    · intro y _ hyx; simp [lp.single_apply, hyx]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  rw [hsum, norm_star, normalizedCharLp_apply, norm_mul, Circle.norm_coe, mul_one, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hpos.le]

private lemma norm_sum_smul_sq_of_orthonormal {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {v : ι → H} (horth : Orthonormal ℂ v) (s : Finset ι) (c : ι → ℂ) :
    ‖∑ i ∈ s, c i • v i‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hperp : ⟪c a • v a, ∑ i ∈ s, c i • v i⟫_ℂ = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
      have ho := orthonormal_iff_ite.mp horth a i
      simp only [hne, ↓reduceIte] at ho
      rw [inner_smul_left, inner_smul_right, ho, mul_zero, mul_zero]
    rw [norm_add_sq (𝕜 := ℂ), hperp, map_zero, mul_zero, add_zero, ih, norm_smul,
      horth.1 a, mul_one]

/-- **Finite-dimensional orthogonality criterion**: for a nonempty finite set $\Omega \subseteq G$
and a finite set $\Lambda \subseteq \widehat{G}_{\mathrm{u}}$, $(\Omega, \Lambda)$ is a discrete
spectral pair if and only if $|\Lambda| = |\Omega|$ and distinct characters in $\Lambda$ are
orthogonal on $\Omega$. -/
theorem isDiscreteSpectralPair_iff_ncard_and_sum_eq_zero {Ω : Set G} (hΩ : Ω.Finite)
    (hne : Ω.Nonempty) {Λ : Set (AddChar G Circle)} (hΛ : Λ.Finite) :
    IsDiscreteSpectralPair Ω Λ ↔
      Λ.ncard = Ω.ncard ∧
        ∀ χ₁ ∈ Λ, ∀ χ₂ ∈ Λ, χ₁ ≠ χ₂ →
          ∑ x ∈ hΩ.toFinset, star (χ₁ x : ℂ) * (χ₂ x : ℂ) = 0 := by
  classical
  have : Finite Ω := hΩ.to_subtype
  have : Finite Λ := hΛ.to_subtype
  cases nonempty_fintype Ω
  cases nonempty_fintype Λ
  have hpos : 0 < Ω.ncard := (Set.ncard_pos hΩ).mpr hne
  have hcardΛ : (Finset.univ : Finset Λ).card = Λ.ncard := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  refine ⟨fun ⟨_, _, _, b, hb⟩ ↦ ?_, fun ⟨hncard, horth_sum⟩ ↦ ?_⟩
  · constructor
    · have hparseval : ∀ x : Ω,
          ∑ χ : Λ, ‖⟪b χ, lp.single 2 x (1 : ℂ)⟫_ℂ‖ ^ 2 = 1 := fun x ↦ by
        have hrepr := b.repr.norm_map (lp.single 2 x (1 : ℂ))
        have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
        have hn : ‖b.repr (lp.single 2 x (1 : ℂ))‖ ^ 2 =
            ∑ χ : Λ,
              ‖(b.repr (lp.single 2 x (1 : ℂ)) : ∀ _ : Λ, ℂ) χ‖ ^ 2 := by
          have ht := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity)
            (b.repr (lp.single 2 x (1 : ℂ)))
          rw [h2, tsum_fintype] at ht
          simpa [Real.rpow_two] using ht
        have hs : ‖(lp.single 2 x (1 : ℂ) : lp (fun _ : Ω ↦ ℂ) 2)‖ = 1 := by
          rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
        simp_rw [b.repr_apply_apply] at hn
        rw [← hn, hrepr, hs, one_pow]
      have hconst : ∀ (x : Ω) (χ : Λ), ‖⟪b χ, lp.single 2 x (1 : ℂ)⟫_ℂ‖ ^ 2 = (Ω.ncard : ℝ)⁻¹ :=
        fun x χ ↦ by rw [hb χ, norm_inner_normalizedCharLp_single_sq Ω hΩ hne χ.val x]
      have h1 := hparseval ⟨hne.some, hne.some_mem⟩
      simp_rw [hconst] at h1
      rw [Finset.sum_const, hcardΛ, nsmul_eq_mul] at h1
      have hposR : (0 : ℝ) < Ω.ncard := Nat.cast_pos.mpr hpos
      have heqR : (Λ.ncard : ℝ) = (Ω.ncard : ℝ) := by
        calc (Λ.ncard : ℝ) = ((Λ.ncard : ℝ) * (Ω.ncard : ℝ)⁻¹) * Ω.ncard := by
              rw [mul_assoc, inv_mul_cancel₀ hposR.ne', mul_one]
          _ = 1 * Ω.ncard := by rw [h1]
          _ = Ω.ncard := one_mul _
      exact_mod_cast heqR
    · intro χ₁ hχ₁ χ₂ hχ₂ hneχ
      have hsub : (⟨χ₁, hχ₁⟩ : Λ) ≠ ⟨χ₂, hχ₂⟩ := fun h ↦ hneχ (congrArg Subtype.val h)
      have ho := orthonormal_iff_ite.mp b.orthonormal ⟨χ₁, hχ₁⟩ ⟨χ₂, hχ₂⟩
      simp only [hsub, ↓reduceIte, hb ⟨χ₁, hχ₁⟩, hb ⟨χ₂, hχ₂⟩, inner_normalizedCharLp] at ho
      exact (mul_eq_zero.mp ho).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr hpos.ne'))
  · let v : Λ → lp (fun _ : Ω ↦ ℂ) 2 := fun χ ↦ normalizedCharLp Ω hΩ χ.val
    have horth : Orthonormal ℂ v := by
      rw [orthonormal_iff_ite]
      intro χ₁ χ₂
      by_cases h : χ₁ = χ₂
      · subst h
        simp only [↓reduceIte, v]
        rw [inner_self_eq_norm_sq_to_K, norm_normalizedCharLp_eq_one hΩ hne]
        simp
      · simp only [h, ↓reduceIte, v]
        rw [inner_normalizedCharLp,
          horth_sum χ₁.val χ₁.property χ₂.val χ₂.property (fun hv ↦ h (Subtype.ext hv)),
          mul_zero]
    have hbot : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro f hf
      have hsingle_mem : ∀ x : Ω, lp.single 2 x (1 : ℂ) ∈ Submodule.span ℂ (Set.range v) := by
        intro x
        let u : lp (fun _ : Ω ↦ ℂ) 2 := lp.single 2 x (1 : ℂ)
        let w : lp (fun _ : Ω ↦ ℂ) 2 := ∑ χ : Λ, ⟪v χ, u⟫_ℂ • v χ
        have hw_mem : w ∈ Submodule.span ℂ (Set.range v) :=
          Submodule.sum_mem _ fun χ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨χ, rfl⟩)
        have hperp : ⟪w, u - w⟫_ℂ = 0 := by
          dsimp only [w]
          rw [sum_inner]
          refine Finset.sum_eq_zero fun χ _ ↦ ?_
          rw [inner_smul_left, inner_sub_right]
          have hvw : ⟪v χ, w⟫_ℂ = ⟪v χ, u⟫_ℂ := by
            dsimp only [w]
            rw [inner_sum]
            rw [Finset.sum_eq_single χ]
            · have ho := orthonormal_iff_ite.mp horth χ χ
              simp only [↓reduceIte] at ho
              rw [inner_smul_right, ho, mul_one]
            · intro ψ _ hψ
              have ho := orthonormal_iff_ite.mp horth χ ψ
              simp only [hψ.symm, ↓reduceIte] at ho
              rw [inner_smul_right, ho, mul_zero]
            · intro habs; exact absurd (Finset.mem_univ χ) habs
          rw [hvw, sub_self, mul_zero]
        have hpyth : ‖u‖ ^ 2 = ‖w‖ ^ 2 + ‖u - w‖ ^ 2 := by
          have heq : u = w + (u - w) := by abel
          conv_lhs => rw [heq]
          rw [norm_add_sq (𝕜 := ℂ), hperp, map_zero, mul_zero, add_zero]
        have hwnorm : ‖w‖ ^ 2 = 1 := by
          dsimp only [w]
          rw [norm_sum_smul_sq_of_orthonormal horth]
          have hc : ∀ χ : Λ, ‖⟪v χ, u⟫_ℂ‖ ^ 2 = (Ω.ncard : ℝ)⁻¹ :=
            fun χ ↦ norm_inner_normalizedCharLp_single_sq Ω hΩ hne χ.val x
          simp_rw [hc]
          rw [Finset.sum_const, hcardΛ, hncard, nsmul_eq_mul,
            mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne')]
        have hunorm : ‖u‖ ^ 2 = 1 := by
          dsimp only [u]
          rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, one_pow]
        have hdiff0 : u - w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
        have huw : lp.single 2 x (1 : ℂ) = w := sub_eq_zero.mp hdiff0
        rwa [huw]
      ext x
      have hfx : ⟪lp.single 2 x (1 : ℂ), f⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ _).mp hf _ (hsingle_mem x)
      rw [lp.inner_eq_tsum, tsum_fintype, Finset.sum_eq_single x] at hfx
      · simpa [RCLike.inner_apply] using hfx
      · intro y _ hyx; simp [lp.single_apply, hyx]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    let b := HilbertBasis.mkOfOrthogonalEqBot horth hbot
    exact ⟨hΩ, hne, hΛ, b, fun χ ↦ congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot horth hbot) χ⟩

/-- The complex character evaluation matrix $M_{j, k} = c_j(p_k) \in \mathbb{C}$ associated to
families $p : \iota \to G$ and $c : \iota \to \widehat{G}_{\mathrm{u}}$. -/
def charEvalMatrix {ι : Type*} (c : ι → AddChar G Circle) (p : ι → G) : Matrix ι ι ℂ :=
  Matrix.of fun j k ↦ (c j (p k) : ℂ)

theorem charEvalMatrix_def {ι : Type*} (c : ι → AddChar G Circle) (p : ι → G) :
    charEvalMatrix c p = Matrix.of fun j k ↦ (c j (p k) : ℂ) := by
  rfl

@[simp, grind =]
theorem charEvalMatrix_apply {ι : Type*} (c : ι → AddChar G Circle) (p : ι → G) (j k : ι) :
    charEvalMatrix c p j k = (c j (p k) : ℂ) := by
  rfl

/-- **Complex Hadamard matrix characterization**: for a nonempty finite index type $\iota$,
injective $p : \iota \to G$, and $c : \iota \to \widehat{G}_{\mathrm{u}}$, `charEvalMatrix c p`
is a complex Hadamard matrix (`Matrix.IsHadamard`) if and only if $c$ is injective and
$(\mathrm{range}\,p, \mathrm{range}\,c)$ is a discrete spectral pair. -/
theorem isHadamard_charEvalMatrix_iff {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {p : ι → G} (hp : Injective p) (c : ι → AddChar G Circle) :
    (charEvalMatrix c p).IsHadamard ↔
      Injective c ∧ IsDiscreteSpectralPair (Set.range p) (Set.range c) := by
  classical
  have hΩ : (Set.range p).Finite := Set.finite_range p
  have hne : (Set.range p).Nonempty := Set.range_nonempty p
  have hΛ : (Set.range c).Finite := Set.finite_range c
  have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos
  have hreg : IsRegular (Fintype.card ι : ℂ) :=
    IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr hcard_pos.ne')
  have hncard_p : (Set.range p).ncard = Fintype.card ι := by
    rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hp, Nat.card_eq_fintype_card]
  have hsum_range : ∀ χ₁ χ₂ : AddChar G Circle,
      ∑ x ∈ hΩ.toFinset, star (χ₁ x : ℂ) * (χ₂ x : ℂ) =
        ∑ k : ι, star (χ₁ (p k) : ℂ) * (χ₂ (p k) : ℂ) := fun χ₁ χ₂ ↦ by
    have htf : hΩ.toFinset = Finset.univ.image p := by ext g; simp
    rw [htf, Finset.sum_image (fun _ _ _ _ h ↦ hp h)]
  rw [Matrix.isHadamard_iff_mul_conjTranspose hreg,
    isDiscreteSpectralPair_iff_ncard_and_sum_eq_zero hΩ hne hΛ]
  refine ⟨fun ⟨_, hmul⟩ ↦ ?_, fun ⟨hc_inj, _, horth⟩ ↦ ?_⟩
  · have entry_eq : ∀ j₁ j₂ : ι,
        ∑ k : ι, (c j₁ (p k) : ℂ) * star (c j₂ (p k) : ℂ) =
          if j₁ = j₂ then (Fintype.card ι : ℂ) else 0 := fun j₁ j₂ ↦ by
      have hm := congrArg (fun M : Matrix ι ι ℂ ↦ M j₁ j₂) hmul
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hm
    have hc_inj : Injective c := fun j₁ j₂ hcj ↦ by
      by_contra hne_j
      have h0 := entry_eq j₁ j₂
      simp only [hne_j, ↓reduceIte] at h0
      have hself : ∑ k : ι, (c j₁ (p k) : ℂ) * star (c j₂ (p k) : ℂ) = (Fintype.card ι : ℂ) := by
        simp_rw [hcj, circle_mul_star_self]
        simp
      exact Nat.cast_ne_zero.mpr hcard_pos.ne' (hself.symm.trans h0)
    have hncard_c : (Set.range c).ncard = Fintype.card ι := by
      rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hc_inj, Nat.card_eq_fintype_card]
    refine ⟨hc_inj, hncard_c.trans hncard_p.symm, ?_⟩
    rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩ hne_c
    have hne_j : j₂ ≠ j₁ := fun h ↦ hne_c (congrArg c h.symm)
    rw [hsum_range]
    have h0 := entry_eq j₂ j₁
    simp only [hne_j, ↓reduceIte] at h0
    simpa [mul_comm] using h0
  · refine ⟨fun j k ↦ ?_, ?_⟩
    · rw [charEvalMatrix_apply, Unitary.mem_iff]
      exact ⟨star_circle_mul_self (c j (p k)), circle_mul_star_self (c j (p k))⟩
    ext j₁ j₂
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    simp_rw [charEvalMatrix_apply, Matrix.conjTranspose_apply, charEvalMatrix_apply]
    by_cases hj : j₁ = j₂
    · subst hj
      simp only [↓reduceIte]
      simp_rw [circle_mul_star_self]
      simp
    · simp only [hj, ↓reduceIte]
      have hne_c : c j₂ ≠ c j₁ := fun h ↦ hj (hc_inj h.symm)
      have ho := horth (c j₂) ⟨j₂, rfl⟩ (c j₁) ⟨j₁, rfl⟩ hne_c
      rw [hsum_range] at ho
      simpa [mul_comm] using ho

/-! ### 3. Translation invariance, subgroup descent, isomorphism transport, and zero-padding -/

/-- Translating $\Omega$ by $a \in G$ preserves discrete spectral pairs. -/
theorem IsDiscreteSpectralPair.vadd_left {Ω : Set G} {Λ : Set (AddChar G Circle)}
    (h : IsDiscreteSpectralPair Ω Λ) (a : G) :
    IsDiscreteSpectralPair (a +ᵥ Ω) Λ := by
  classical
  have hΩ := h.finite_left
  have hne := h.nonempty
  have hΛ := h.finite_right
  obtain ⟨hncard, horth⟩ := (isDiscreteSpectralPair_iff_ncard_and_sum_eq_zero hΩ hne hΛ).mp h
  have hΩa : (a +ᵥ Ω).Finite := hΩ.map (a +ᵥ ·)
  have hnea : (a +ᵥ Ω).Nonempty := hne.vadd_set
  have hncarda : (a +ᵥ Ω).ncard = Ω.ncard :=
    Set.ncard_image_of_injective Ω (add_right_injective a)
  refine (isDiscreteSpectralPair_iff_ncard_and_sum_eq_zero hΩa hnea hΛ).mpr
    ⟨hncard.trans hncarda.symm, ?_⟩
  intro χ₁ hχ₁ χ₂ hχ₂ hneχ
  have htf : hΩa.toFinset = hΩ.toFinset.map ⟨(a + ·), add_right_injective a⟩ := by
    ext g; simp [Set.mem_vadd_set]
  rw [htf, Finset.sum_map]
  have hfactor : ∀ x ∈ hΩ.toFinset,
      star (χ₁ (({ toFun := (a + ·), inj' := add_right_injective a } : G ↪ G) x) : ℂ) *
          (χ₂ (({ toFun := (a + ·), inj' := add_right_injective a } : G ↪ G) x) : ℂ) =
        (star (χ₁ a : ℂ) * (χ₂ a : ℂ)) * (star (χ₁ x : ℂ) * (χ₂ x : ℂ)) := fun x _ ↦ by
    dsimp only [Function.Embedding.coeFn_mk]
    rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, Circle.coe_mul, Circle.coe_mul,
      star_mul']
    ring
  rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum, horth χ₁ hχ₁ χ₂ hχ₂ hneχ, mul_zero]

/-- $(\Omega, \Lambda)$ is a discrete spectral pair iff $(a + \Omega, \Lambda)$ is. -/
@[simp]
theorem isDiscreteSpectralPair_vadd_left_iff {Ω : Set G} {Λ : Set (AddChar G Circle)} (a : G) :
    IsDiscreteSpectralPair (a +ᵥ Ω) Λ ↔ IsDiscreteSpectralPair Ω Λ :=
  ⟨fun h ↦ by simpa [vadd_vadd] using h.vadd_left (-a), fun h ↦ h.vadd_left a⟩

/-- Translating a discrete spectral set preserves discrete spectrality. -/
theorem IsDiscreteSpectralSet.vadd {Ω : Set G} (h : IsDiscreteSpectralSet Ω) (a : G) :
    IsDiscreteSpectralSet (a +ᵥ Ω) :=
  let ⟨Λ, hΛ⟩ := h; ⟨Λ, hΛ.vadd_left a⟩

/-- $a + \Omega$ is a discrete spectral set iff $\Omega$ is. -/
@[simp]
theorem isDiscreteSpectralSet_vadd_iff {Ω : Set G} (a : G) :
    IsDiscreteSpectralSet (a +ᵥ Ω) ↔ IsDiscreteSpectralSet Ω :=
  ⟨fun h ↦ by simpa [vadd_vadd] using h.vadd (-a), fun h ↦ h.vadd a⟩

/-- Multiplying $\Lambda$ pointwise by a unitary character $\psi$ preserves discrete spectral
pairs. -/
theorem IsDiscreteSpectralPair.smul_right {Ω : Set G} {Λ : Set (AddChar G Circle)}
    (h : IsDiscreteSpectralPair Ω Λ) (ψ : AddChar G Circle) :
    IsDiscreteSpectralPair Ω (ψ • Λ) := by
  classical
  have hΩ := h.finite_left
  have hne := h.nonempty
  have hΛ := h.finite_right
  obtain ⟨hncard, horth⟩ := (isDiscreteSpectralPair_iff_ncard_and_sum_eq_zero hΩ hne hΛ).mp h
  have hΛψ : (ψ • Λ).Finite := hΛ.map (ψ • ·)
  have hncardψ : (ψ • Λ).ncard = Λ.ncard :=
    Set.ncard_image_of_injective Λ (mul_right_injective ψ)
  refine (isDiscreteSpectralPair_iff_ncard_and_sum_eq_zero hΩ hne hΛψ).mpr
    ⟨hncardψ.trans hncard, ?_⟩
  rintro _ ⟨χ₁, hχ₁, rfl⟩ _ ⟨χ₂, hχ₂, rfl⟩ hneχ
  have hne₀ : χ₁ ≠ χ₂ := fun heq ↦ hneχ (congrArg (ψ • ·) heq)
  have hcongr : ∀ x ∈ hΩ.toFinset,
      star (((ψ • χ₁) x : Circle) : ℂ) * (((ψ • χ₂) x : Circle) : ℂ) =
        star (χ₁ x : ℂ) * (χ₂ x : ℂ) := fun x _ ↦ by
    change star ((ψ x * χ₁ x : Circle) : ℂ) * ((ψ x * χ₂ x : Circle) : ℂ) = _
    rw [Circle.coe_mul, Circle.coe_mul, star_mul']
    calc
      (star (ψ x : ℂ) * star (χ₁ x : ℂ)) * ((ψ x : ℂ) * (χ₂ x : ℂ))
        = (star (ψ x : ℂ) * (ψ x : ℂ)) * (star (χ₁ x : ℂ) * (χ₂ x : ℂ)) := by ring
      _ = 1 * (star (χ₁ x : ℂ) * (χ₂ x : ℂ)) := by rw [star_circle_mul_self]
      _ = star (χ₁ x : ℂ) * (χ₂ x : ℂ) := one_mul _
  rw [Finset.sum_congr rfl hcongr, horth χ₁ hχ₁ χ₂ hχ₂ hne₀]

/-- $(\Omega, \psi \cdot \Lambda)$ is a discrete spectral pair iff $(\Omega, \Lambda)$ is. -/
@[simp]
theorem isDiscreteSpectralPair_smul_right_iff {Ω : Set G} {Λ : Set (AddChar G Circle)}
    (ψ : AddChar G Circle) :
    IsDiscreteSpectralPair Ω (ψ • Λ) ↔ IsDiscreteSpectralPair Ω Λ :=
  ⟨fun h ↦ by simpa [smul_smul] using h.smul_right ψ⁻¹, fun h ↦ h.smul_right ψ⟩

/-- Restriction of unitary characters from $G$ to an additive subgroup $H \le G$. -/
def restrictSubgroup (H : AddSubgroup G) : AddChar G Circle →* AddChar H Circle where
  toFun χ := χ.compAddMonoidHom H.subtype
  map_one' := by ext h; simp
  map_mul' χ₁ χ₂ := by ext h; simp

theorem restrictSubgroup_def (H : AddSubgroup G) (χ : AddChar G Circle) :
    restrictSubgroup H χ = χ.compAddMonoidHom H.subtype := by
  rfl

@[simp, grind =]
theorem restrictSubgroup_apply (H : AddSubgroup G) (χ : AddChar G Circle) (h : H) :
    restrictSubgroup H χ h = χ h.val := by
  rfl

/-- **Subgroup descent**: if $(\Omega, \Lambda)$ is a discrete spectral pair in $G$ and
$\Omega \subseteq H$ for an additive subgroup $H \le G$, then character restriction to $H$ is
injective on $\Lambda$ and $(\mathrm{val}^{-1}(\Omega), \mathrm{res}_H(\Lambda))$ is a discrete
spectral pair in $H$ of the same cardinality $|\Omega|$. -/
theorem IsDiscreteSpectralPair.restrict {Ω : Set G} {Λ : Set (AddChar G Circle)}
    (h : IsDiscreteSpectralPair Ω Λ) (H : AddSubgroup G) (hsub : Ω ⊆ (H : Set G)) :
    Set.InjOn (restrictSubgroup H) Λ ∧
      (Subtype.val ⁻¹' Ω : Set H).ncard = Ω.ncard ∧
      IsDiscreteSpectralPair (Subtype.val ⁻¹' Ω : Set H) (restrictSubgroup H '' Λ) := by
  classical
  have hΩ := h.finite_left
  have hne := h.nonempty
  have hΛ := h.finite_right
  have hpos : 0 < Ω.ncard := (Set.ncard_pos hΩ).mpr hne
  obtain ⟨hncard, horth⟩ := (isDiscreteSpectralPair_iff_ncard_and_sum_eq_zero hΩ hne hΛ).mp h
  have hrange : Ω ⊆ Set.range (Subtype.val : H → G) := by simpa using hsub
  have himg : Subtype.val '' (Subtype.val ⁻¹' Ω : Set H) = Ω :=
    Set.image_preimage_eq_iff.mpr hrange
  have hΩH : (Subtype.val ⁻¹' Ω : Set H).Finite :=
    hΩ.preimage Subtype.val_injective.injOn
  have hncardH : (Subtype.val ⁻¹' Ω : Set H).ncard = Ω.ncard := by
    have hc := Set.ncard_image_of_injective (Subtype.val ⁻¹' Ω : Set H) Subtype.val_injective
    rw [himg] at hc
    exact hc.symm
  have hneH : (Subtype.val ⁻¹' Ω : Set H).Nonempty := by
    obtain ⟨g, hg⟩ := hne
    exact ⟨⟨g, hsub hg⟩, hg⟩
  have htf : hΩ.toFinset = hΩH.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext g
    simp only [Set.Finite.mem_toFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun hg ↦ ⟨⟨g, hsub hg⟩, hg, rfl⟩, fun ⟨_, hy, hyg⟩ ↦ hyg ▸ hy⟩
  have hinj : Set.InjOn (restrictSubgroup H) Λ := by
    intro χ₁ hχ₁ χ₂ hχ₂ heq
    by_contra hneχ
    have ho := horth χ₁ hχ₁ χ₂ hχ₂ hneχ
    rw [htf, Finset.sum_map] at ho
    have h1 : ∀ y ∈ hΩH.toFinset,
        star (χ₁ (({ toFun := Subtype.val, inj' := Subtype.val_injective } : H ↪ G) y) : ℂ) *
          (χ₂ (({ toFun := Subtype.val, inj' := Subtype.val_injective } : H ↪ G) y) : ℂ) = 1 :=
      fun y _ ↦ by
        dsimp only [Function.Embedding.coeFn_mk]
        have hy : χ₁ y.val = χ₂ y.val := congrArg (fun ψ : AddChar H Circle ↦ ψ y) heq
        rw [hy]
        exact star_circle_mul_self (χ₂ y.val)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Set.ncard_eq_toFinset_card _ hΩH, hncardH] at ho
    exact Nat.cast_ne_zero.mpr hpos.ne' ho
  have hΛH : (restrictSubgroup H '' Λ).Finite := hΛ.image _
  have hncardΛH : (restrictSubgroup H '' Λ).ncard = Λ.ncard := hinj.ncard_image
  refine ⟨hinj, hncardH,
    (isDiscreteSpectralPair_iff_ncard_and_sum_eq_zero hΩH hneH hΛH).mpr
      ⟨hncardΛH.trans (hncard.trans hncardH.symm), ?_⟩⟩
  rintro _ ⟨χ₁, hχ₁, rfl⟩ _ ⟨χ₂, hχ₂, rfl⟩ hne_res
  have hneχ : χ₁ ≠ χ₂ := fun heq ↦ hne_res (congrArg (restrictSubgroup H) heq)
  have ho := horth χ₁ hχ₁ χ₂ hχ₂ hneχ
  rw [htf, Finset.sum_map] at ho
  exact ho

/-- Pushforward of unitary characters along an additive group isomorphism $e : G \simeq_+ G'$. -/
def mapAddEquiv {G' : Type*} [AddCommGroup G'] (e : G ≃+ G') :
    AddChar G Circle ≃* AddChar G' Circle where
  toFun χ := χ.compAddMonoidHom e.symm.toAddMonoidHom
  invFun ψ := ψ.compAddMonoidHom e.toAddMonoidHom
  left_inv χ := by ext x; simp
  right_inv ψ := by ext y; simp
  map_mul' χ₁ χ₂ := by ext y; simp

theorem mapAddEquiv_def {G' : Type*} [AddCommGroup G'] (e : G ≃+ G') (χ : AddChar G Circle) :
    mapAddEquiv e χ = χ.compAddMonoidHom e.symm.toAddMonoidHom := by
  rfl

@[simp, grind =]
theorem mapAddEquiv_apply {G' : Type*} [AddCommGroup G'] (e : G ≃+ G') (χ : AddChar G Circle)
    (y : G') :
    mapAddEquiv e χ y = χ (e.symm y) := by
  rfl

/-- Dual character transport of `e.symm` equals `(mapAddEquiv e).symm`. -/
@[simp]
theorem mapAddEquiv_symm {G' : Type*} [AddCommGroup G'] (e : G ≃+ G') :
    (mapAddEquiv e).symm = mapAddEquiv e.symm := by
  rfl

/-- Transporting along an additive group isomorphism preserves discrete spectral pairs. -/
theorem IsDiscreteSpectralPair.map_addEquiv {G' : Type*} [AddCommGroup G']
    {Ω : Set G} {Λ : Set (AddChar G Circle)}
    (h : IsDiscreteSpectralPair Ω Λ) (e : G ≃+ G') :
    IsDiscreteSpectralPair (e '' Ω) (mapAddEquiv e '' Λ) := by
  classical
  have hΩ := h.finite_left
  have hne := h.nonempty
  have hΛ := h.finite_right
  obtain ⟨hncard, horth⟩ := (isDiscreteSpectralPair_iff_ncard_and_sum_eq_zero hΩ hne hΛ).mp h
  have hΩ' : (e '' Ω).Finite := hΩ.image e
  have hne' : (e '' Ω).Nonempty := hne.image e
  have hΛ' : (mapAddEquiv e '' Λ).Finite := hΛ.image _
  have hncardΩ' : (e '' Ω).ncard = Ω.ncard := Set.ncard_image_of_injective Ω e.injective
  have hncardΛ' : (mapAddEquiv e '' Λ).ncard = Λ.ncard :=
    Set.ncard_image_of_injective Λ (mapAddEquiv e).injective
  refine (isDiscreteSpectralPair_iff_ncard_and_sum_eq_zero hΩ' hne' hΛ').mpr
    ⟨hncardΛ'.trans (hncard.trans hncardΩ'.symm), ?_⟩
  rintro _ ⟨χ₁, hχ₁, rfl⟩ _ ⟨χ₂, hχ₂, rfl⟩ hne'
  have hneχ : χ₁ ≠ χ₂ := fun heq ↦ hne' (congrArg (mapAddEquiv e) heq)
  have htf : hΩ'.toFinset = hΩ.toFinset.map ⟨e, e.injective⟩ := by
    ext y; simp
  rw [htf, Finset.sum_map]
  have hcongr : ∀ x ∈ hΩ.toFinset,
      star (mapAddEquiv e χ₁ (({ toFun := e, inj' := e.injective } : G ↪ G') x) : ℂ) *
          (mapAddEquiv e χ₂ (({ toFun := e, inj' := e.injective } : G ↪ G') x) : ℂ) =
        star (χ₁ x : ℂ) * (χ₂ x : ℂ) := fun x _ ↦ by
    dsimp only [Function.Embedding.coeFn_mk]
    rw [mapAddEquiv_apply, mapAddEquiv_apply, e.symm_apply_apply]
  rw [Finset.sum_congr rfl hcongr]
  exact horth χ₁ hχ₁ χ₂ hχ₂ hneχ

/-- Extension of a unitary character on $G$ to $G \times K$ trivial on $K$. -/
def inlCircle (K : Type*) [AddCommGroup K] : AddChar G Circle →* AddChar (G × K) Circle where
  toFun χ := χ.compAddMonoidHom (AddMonoidHom.fst G K)
  map_one' := by ext p; simp
  map_mul' χ₁ χ₂ := by ext p; simp

theorem inlCircle_def (K : Type*) [AddCommGroup K] (χ : AddChar G Circle) :
    inlCircle K χ = χ.compAddMonoidHom (AddMonoidHom.fst G K) := by
  rfl

@[simp, grind =]
theorem inlCircle_apply (K : Type*) [AddCommGroup K] (χ : AddChar G Circle) (p : G × K) :
    inlCircle K χ p = χ p.1 := by
  rfl

/-- Zero-extending unitary characters from $G$ to $G \times K$ is injective. -/
theorem inlCircle_injective (K : Type*) [AddCommGroup K] :
    Injective (inlCircle K : AddChar G Circle → AddChar (G × K) Circle) := by
  intro χ₁ χ₂ h
  ext1 g
  exact congrArg (fun ψ : AddChar (G × K) Circle ↦ ψ (g, 0)) h

/-- **Direct-sum zero-padding**: if $(\Omega, \Lambda)$ is a discrete spectral pair in $G$, then
$(\Omega \times \{0\}, \mathrm{inl}_K(\Lambda))$ is a discrete spectral pair in $G \times K$ of the
same cardinality $|\Omega|$. -/
theorem IsDiscreteSpectralPair.prod_singleton_zero {Ω : Set G} {Λ : Set (AddChar G Circle)}
    (h : IsDiscreteSpectralPair Ω Λ) (K : Type*) [AddCommGroup K] :
    (Ω ×ˢ ({0} : Set K)).ncard = Ω.ncard ∧
      IsDiscreteSpectralPair (Ω ×ˢ ({0} : Set K)) (inlCircle K '' Λ) := by
  classical
  have hΩ := h.finite_left
  have hne := h.nonempty
  have hΛ := h.finite_right
  obtain ⟨hncard, horth⟩ := (isDiscreteSpectralPair_iff_ncard_and_sum_eq_zero hΩ hne hΛ).mp h
  let emb : G ↪ G × K := ⟨fun g ↦ (g, 0), fun _ _ hg ↦ (Prod.mk.inj hg).1⟩
  have hprod_eq : Ω ×ˢ ({0} : Set K) = emb '' Ω := by
    ext ⟨g, k⟩
    constructor
    · rintro ⟨hg, rfl : k = 0⟩
      exact ⟨g, hg, rfl⟩
    · rintro ⟨x, hx, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨hx, rfl⟩
  have hΩP : (Ω ×ˢ ({0} : Set K)).Finite := hprod_eq ▸ hΩ.image emb
  have hneP : (Ω ×ˢ ({0} : Set K)).Nonempty := hprod_eq ▸ hne.image emb
  have hΛP : (inlCircle K '' Λ).Finite := hΛ.image _
  have hncardP : (Ω ×ˢ ({0} : Set K)).ncard = Ω.ncard := by
    rw [hprod_eq, Set.ncard_image_of_injective Ω emb.injective]
  have hncardΛP : (inlCircle K '' Λ).ncard = Λ.ncard :=
    Set.ncard_image_of_injective Λ (inlCircle_injective K)
  refine ⟨hncardP, (isDiscreteSpectralPair_iff_ncard_and_sum_eq_zero hΩP hneP hΛP).mpr
    ⟨hncardΛP.trans (hncard.trans hncardP.symm), ?_⟩⟩
  rintro _ ⟨χ₁, hχ₁, rfl⟩ _ ⟨χ₂, hχ₂, rfl⟩ hne'
  have hneχ : χ₁ ≠ χ₂ := fun heq ↦ hne' (congrArg (inlCircle K) heq)
  have htf : hΩP.toFinset = hΩ.toFinset.map emb := by
    ext p; simp [hprod_eq]
  rw [htf, Finset.sum_map]
  exact horth χ₁ hχ₁ χ₂ hχ₂ hneχ

end NormalizedCharLp

end PaperLib.AddChar

/-! ### 4. Translational tiling transport and Lagrange cardinality obstruction -/

namespace PaperLib.AddSubgroup

section TilingObstruction

variable {G : Type*} [AddCommGroup G]

/-- Translating $\Omega$ by $a \in G$ preserves `AddSubgroup.IsComplement T`. -/
@[simp]
theorem isComplement_vadd_right_iff (T Ω : Set G) (a : G) :
    _root_.AddSubgroup.IsComplement T (a +ᵥ Ω) ↔ _root_.AddSubgroup.IsComplement T Ω := by
  let eΩ : Ω ≃ (a +ᵥ Ω : Set G) :=
    ⟨fun x ↦ ⟨a + x.val, x.val, x.property, rfl⟩,
     fun y ↦ ⟨-a + y.val, by
       obtain ⟨x, hx, hxy⟩ := y.property
       change a + x = y.val at hxy
       rwa [← hxy, neg_add_cancel_left]⟩,
     fun x ↦ Subtype.ext (neg_add_cancel_left a x.val),
     fun y ↦ Subtype.ext (add_neg_cancel_left a y.val)⟩
  let eG : G ≃ G := Equiv.addLeft a
  have hcomm : (fun p : T × (a +ᵥ Ω : Set G) ↦ p.1.val + p.2.val) ∘ (Equiv.refl T).prodCongr eΩ =
      eG ∘ (fun p : T × Ω ↦ p.1.val + p.2.val) := by
    ext ⟨t, x⟩; simp [eΩ, eG, add_left_comm]
  rw [_root_.AddSubgroup.IsComplement, _root_.AddSubgroup.IsComplement,
    ← ((Equiv.refl T).prodCongr eΩ).bijective_comp, hcomm, eG.comp_bijective]

/-- Transporting along an additive isomorphism preserves `AddSubgroup.IsComplement`. -/
@[simp]
theorem isComplement_image_addEquiv_iff {G' : Type*} [AddCommGroup G']
    (e : G ≃+ G') (T Ω : Set G) :
    _root_.AddSubgroup.IsComplement (e '' T) (e '' Ω) ↔ _root_.AddSubgroup.IsComplement T Ω := by
  let eT : T ≃ (e '' T : Set G') := Equiv.Set.image e T e.injective
  let eΩ : Ω ≃ (e '' Ω : Set G') := Equiv.Set.image e Ω e.injective
  have hcomm : (fun p : (e '' T : Set G') × (e '' Ω : Set G') ↦ p.1.val + p.2.val) ∘
      eT.prodCongr eΩ = e.toEquiv ∘ (fun p : T × Ω ↦ p.1.val + p.2.val) := by
    ext ⟨t, x⟩; simp [eT, eΩ, map_add]
  rw [_root_.AddSubgroup.IsComplement, _root_.AddSubgroup.IsComplement,
    ← (eT.prodCongr eΩ).bijective_comp, hcomm, e.toEquiv.comp_bijective]

/-- **Lagrange cardinality obstruction**: if a subset $\Omega$ tiles a finite additive group $G$
by translations (`AddSubgroup.IsComplement T Ω`), then $0 < |\Omega|$ and $|\Omega|$ divides
$|G|$. -/
theorem ncard_dvd_card_of_isComplement [Finite G] {T Ω : Set G}
    (h : _root_.AddSubgroup.IsComplement T Ω) :
    0 < Ω.ncard ∧ Ω.ncard ∣ Nat.card G := by
  have hdvd : Ω.ncard ∣ Nat.card G := ⟨T.ncard, by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, mul_comm]
    exact h.card_mul_card.symm⟩
  exact ⟨Nat.pos_of_dvd_of_pos hdvd Nat.card_pos, hdvd⟩

end TilingObstruction

end PaperLib.AddSubgroup

namespace PaperLib.AddChar

/-- In a finite additive group $G$, no subset $\Omega \subseteq G$ with $|\Omega| \nmid |G|$ can
tile $G$ by translations. -/
theorem not_exists_isComplement_of_not_ncard_dvd {G : Type*} [AddCommGroup G] [Finite G]
    {Ω : Set G} (hndvd : ¬ (Ω.ncard ∣ Nat.card G)) :
    ∀ T : Set G, ¬ _root_.AddSubgroup.IsComplement T Ω :=
  fun _ hT ↦ hndvd (PaperLib.AddSubgroup.ncard_dvd_card_of_isComplement hT).2

end PaperLib.AddChar

/-! ### 5. Finite-torus unitary characters and benchmark witnesses -/

namespace PaperLib.ZMod

section FiniteTorus

/-- Non-triviality witness: for any nonempty index set $\iota$ and modulus $q \ge 2$, the
unitary character group `AddChar (ι → ZMod q) Circle` is nontrivial. -/
scoped instance instNontrivialAddCharPiCircle {ι : Type*} [Nonempty ι] {q : ℕ} [NeZero q]
    [Fact (1 < q)] :
    Nontrivial (AddChar (ι → ZMod q) Circle) := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  let ψ : AddChar (ι → ZMod q) Circle :=
    { toFun := fun x ↦ ZMod.toCircle (x i₀)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y ↦ by simp [AddChar.map_add_eq_mul] }
  refine ⟨1, ψ, fun h ↦ ?_⟩
  have h1 := congrArg (fun χ : AddChar (ι → ZMod q) Circle ↦ χ (fun _ ↦ (1 : ZMod q))) h
  have hto : ZMod.toCircle (1 : ZMod q) = ZMod.toCircle (0 : ZMod q) := by
    simpa [ψ] using h1.symm
  have h01 : (1 : ZMod q) = (0 : ZMod q) := ZMod.injective_toCircle hto
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (ne_of_gt (Fact.out : 1 < q))
  exact one_ne_zero h01

variable {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q]

/-- The canonical unitary character $x \mapsto \mathrm{toCircle}(\sum_j \xi_j x_j)$ on the finite
discrete torus $\iota \to \mathbb{Z}/q\mathbb{Z}$. -/
def piCircleAddChar (ξ : ι → ZMod q) : AddChar (ι → ZMod q) Circle where
  toFun x := ZMod.toCircle (∑ j : ι, ξ j * x j)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul]

theorem piCircleAddChar_def (ξ : ι → ZMod q) :
    (piCircleAddChar ξ : (ι → ZMod q) → Circle) =
      fun x ↦ ZMod.toCircle (∑ j : ι, ξ j * x j) := by
  rfl

@[simp, grind =]
theorem piCircleAddChar_apply (ξ x : ι → ZMod q) :
    piCircleAddChar ξ x = ZMod.toCircle (∑ j : ι, ξ j * x j) := by
  rfl

/-- Explicit complex exponential formula $e^{2\pi i (\xi \cdot x)/q}$ for
`PaperLib.ZMod.piCircleAddChar`. -/
theorem piCircleAddChar_coe_eq_exp (ξ x : ι → ZMod q) :
    (piCircleAddChar ξ x : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (((∑ j : ι, ξ j * x j).val : ℕ) : ℂ) / q) := by
  rw [piCircleAddChar_apply, ZMod.toCircle_apply]

/-- Distinct frequencies in $\iota \to \mathbb{Z}/q\mathbb{Z}$ induce distinct unitary
characters. -/
theorem piCircleAddChar_injective :
    Injective (piCircleAddChar : (ι → ZMod q) → AddChar (ι → ZMod q) Circle) := by
  classical
  intro ξ₁ ξ₂ h
  ext j
  let ej : ι → ZMod q := fun k ↦ if k = j then 1 else 0
  have hj := congrArg (fun χ : AddChar (ι → ZMod q) Circle ↦ χ ej) h
  simp only [piCircleAddChar_apply] at hj
  have hs : ∀ ξ : ι → ZMod q, (∑ k : ι, ξ k * ej k) = ξ j := fun ξ ↦ by
    rw [Finset.sum_eq_single j]
    · simp [ej]
    · intro k _ hkj; simp [ej, hkj]
    · intro hj'; exact absurd (Finset.mem_univ j) hj'
  rw [hs, hs] at hj
  exact ZMod.injective_toCircle hj

/-- Every unitary character on $\iota \to \mathbb{Z}/q\mathbb{Z}$ lies in the range of
`PaperLib.ZMod.piCircleAddChar`. -/
theorem piCircleAddChar_surjective :
    Surjective (piCircleAddChar : (ι → ZMod q) → AddChar (ι → ZMod q) Circle) := by
  classical
  intro χ
  have hroot : ∀ j : ι, ∃ a : ZMod q,
      χ (fun k ↦ if k = j then 1 else 0) = ZMod.toCircle a := fun j ↦ by
    let ej : ι → ZMod q := fun k ↦ if k = j then 1 else 0
    have hpow : (χ ej) ^ q = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, show q • ej = 0 by ext k; simp [ej],
        AddChar.map_zero_eq_one]
    let u : rootsOfUnity q Circle := ⟨toUnits (χ ej), Units.ext (by simpa using hpow)⟩
    obtain ⟨a, ha⟩ := (_root_.bijective_rootsOfUnityAddChar q).2 u
    refine ⟨a, ?_⟩
    simpa [u] using (congrArg (fun r : rootsOfUnity q Circle ↦ (r.val : Circle)) ha).symm
  choose ξ hξ using hroot
  refine ⟨ξ, ?_⟩
  ext1 x
  have hx_decomp :
      x = ∑ j : ι, (x j).val • (fun k : ι ↦ if k = j then (1 : ZMod q) else 0) := by
    ext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  conv_rhs => rw [hx_decomp]
  have hχ_sum : ∀ s : Finset ι,
      χ (∑ j ∈ s, (x j).val • (fun k : ι ↦ if k = j then (1 : ZMod q) else 0)) =
        ZMod.toCircle (∑ j ∈ s, ξ j * x j) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow, hξ j,
        ← AddChar.map_nsmul_eq_pow, ih, Finset.sum_insert hj, AddChar.map_add_eq_mul]
      congr 2
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
  exact (hχ_sum Finset.univ).symm

/-- The zero frequency induces the trivial unitary character on
$\iota \to \mathbb{Z}/q\mathbb{Z}$. -/
@[simp]
theorem piCircleAddChar_zero :
    piCircleAddChar (0 : ι → ZMod q) = 1 := by
  ext1 x; simp [piCircleAddChar_apply]

/-- `PaperLib.ZMod.piCircleAddChar` converts pointwise frequency addition into character
multiplication. -/
@[simp]
theorem piCircleAddChar_add (ξ₁ ξ₂ : ι → ZMod q) :
    piCircleAddChar (ξ₁ + ξ₂) = piCircleAddChar ξ₁ * piCircleAddChar ξ₂ := by
  ext1 x
  simp only [piCircleAddChar_apply, mul_apply, Pi.add_apply, add_mul,
    Finset.sum_add_distrib, AddChar.map_add_eq_mul]

private lemma sum_toCircle_mul_eq_zero {a : ZMod q} (ha : a ≠ 0) :
    ∑ x : ZMod q, (ZMod.toCircle (a * x) : ℂ) = 0 := by
  let ψ : AddChar (ZMod q) ℂ :=
    { toFun := fun x ↦ (ZMod.toCircle (a * x) : ℂ)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y ↦ by simp [mul_add, AddChar.map_add_eq_mul] }
  have hψ : ψ ≠ 1 := by
    intro h1
    have hv : ψ 1 = 1 := by rw [h1]; rfl
    have hto : ZMod.toCircle a = ZMod.toCircle (0 : ZMod q) := by
      apply Circle.ext
      simpa [ψ] using hv
    exact ha (ZMod.injective_toCircle hto)
  exact AddChar.sum_eq_zero_of_ne_one hψ

private lemma toCircle_sum_eq_prod {α : Type*} (s : Finset α) (f : α → ZMod q) :
    ZMod.toCircle (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.toCircle (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, AddChar.map_add_eq_mul, Finset.prod_insert ha, ih]

/-- **Full-torus benchmark witness**: on $\iota \to \mathbb{Z}/q\mathbb{Z}$, the full set
`Set.univ` forms a discrete spectral pair with `Set.range piCircleAddChar`. -/
theorem isDiscreteSpectralPair_univ_pi :
    PaperLib.AddChar.IsDiscreteSpectralPair (Set.univ : Set (ι → ZMod q))
      (Set.range (piCircleAddChar (ι := ι) (q := q))) := by
  classical
  have hΩ : (Set.univ : Set (ι → ZMod q)).Finite := Set.finite_univ
  have hne : (Set.univ : Set (ι → ZMod q)).Nonempty := Set.univ_nonempty
  have hΛ : (Set.range (piCircleAddChar (ι := ι) (q := q))).Finite := Set.finite_range _
  have hncardΩ : (Set.univ : Set (ι → ZMod q)).ncard = Fintype.card (ι → ZMod q) := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  have hncardΛ : (Set.range (piCircleAddChar (ι := ι) (q := q))).ncard =
      Fintype.card (ι → ZMod q) := by
    rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective piCircleAddChar_injective,
      Nat.card_eq_fintype_card]
  refine (PaperLib.AddChar.isDiscreteSpectralPair_iff_ncard_and_sum_eq_zero hΩ hne hΛ).mpr
    ⟨hncardΛ.trans hncardΩ.symm, ?_⟩
  rintro _ ⟨ξ₁, rfl⟩ _ ⟨ξ₂, rfl⟩ hneχ
  have hneξ : ξ₂ - ξ₁ ≠ 0 := sub_ne_zero.mpr fun h ↦ hneχ (congrArg piCircleAddChar h.symm)
  obtain ⟨j₀, hj₀⟩ : ∃ j : ι, (ξ₂ - ξ₁) j ≠ 0 := Function.ne_iff.mp hneξ
  have htf : hΩ.toFinset = Finset.univ := by ext x; simp
  rw [htf]
  have hrew : ∀ x : ι → ZMod q,
      star (piCircleAddChar ξ₁ x : ℂ) * (piCircleAddChar ξ₂ x : ℂ) =
        ∏ j : ι, (ZMod.toCircle (((ξ₂ - ξ₁) j) * x j) : ℂ) := fun x ↦ by
    have hsum_sub : -(∑ j : ι, ξ₁ j * x j) + ∑ j : ι, ξ₂ j * x j =
        ∑ j : ι, (ξ₂ - ξ₁) j * x j := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Pi.sub_apply]; ring
    have hcirc : (ZMod.toCircle (∑ j : ι, ξ₁ j * x j))⁻¹ *
        ZMod.toCircle (∑ j : ι, ξ₂ j * x j) =
        ∏ j : ι, ZMod.toCircle (((ξ₂ - ξ₁) j) * x j) := by
      rw [← (ZMod.toCircle (N := q)).map_neg_eq_inv, ← AddChar.map_add_eq_mul, hsum_sub,
        toCircle_sum_eq_prod]
    rw [piCircleAddChar_apply, piCircleAddChar_apply, PaperLib.AddChar.star_circle_mul, hcirc,
      PaperLib.AddChar.circle_coe_prod]
  have hsum_eq : (∑ x : ι → ZMod q,
        star (piCircleAddChar ξ₁ x : ℂ) * (piCircleAddChar ξ₂ x : ℂ)) =
      ∑ x : ι → ZMod q, ∏ j : ι, (ZMod.toCircle (((ξ₂ - ξ₁) j) * x j) : ℂ) :=
    Finset.sum_congr rfl fun x _ ↦ hrew x
  exact hsum_eq.trans ((Fintype.prod_sum fun j (a : ZMod q) ↦
    (ZMod.toCircle (((ξ₂ - ξ₁) j) * a) : ℂ)).symm.trans
      (Finset.prod_eq_zero (Finset.mem_univ j₀) (sum_toCircle_mul_eq_zero hj₀)))

/-- Negative benchmark witness: `{0, 1}` does not tile `ZMod 3` by translations. -/
theorem not_exists_isComplement_pair_zmod3 :
    ∀ T : Set (ZMod 3), ¬ _root_.AddSubgroup.IsComplement T ({0, 1} : Set (ZMod 3)) := by
  apply PaperLib.AddChar.not_exists_isComplement_of_not_ncard_dvd
  have hnc : ({0, 1} : Set (ZMod 3)).ncard = 2 := Set.ncard_pair (by decide)
  have hcard : Nat.card (ZMod 3) = 3 := Nat.card_zmod 3
  rw [hnc, hcard]
  decide

/-- Negative benchmark witness: `{0, 1}` is not a discrete spectral set in `ZMod 3`. -/
theorem not_isDiscreteSpectralSet_pair_zmod3 :
    ¬ PaperLib.AddChar.IsDiscreteSpectralSet ({0, 1} : Set (ZMod 3)) := by
  rintro ⟨Λ, hΛ⟩
  have hΩ : ({0, 1} : Set (ZMod 3)).Finite := Set.toFinite _
  have hne : ({0, 1} : Set (ZMod 3)).Nonempty := ⟨0, by simp⟩
  have hnc : ({0, 1} : Set (ZMod 3)).ncard = 2 := Set.ncard_pair (by decide)
  obtain ⟨hcardΛ, horth⟩ :=
    (PaperLib.AddChar.isDiscreteSpectralPair_iff_ncard_and_sum_eq_zero hΩ hne
      hΛ.finite_right).mp hΛ
  rw [hnc] at hcardΛ
  obtain ⟨χ₁, χ₂, hneχ, rfl⟩ := Set.ncard_eq_two.mp hcardΛ
  have ho := horth χ₁ (by simp) χ₂ (by simp) hneχ
  have htf : hΩ.toFinset = {0, 1} := by ext x; simp
  rw [htf, Finset.sum_pair (by decide : (0 : ZMod 3) ≠ 1)] at ho
  rw [AddChar.map_zero_eq_one, AddChar.map_zero_eq_one, Circle.coe_one, star_one, mul_one] at ho
  let u : ℂ := star (χ₁ 1 : ℂ) * (χ₂ 1 : ℂ)
  have hu3 : u ^ 3 = 1 := by
    have hc1 : (χ₁ 1 : ℂ) ^ 3 = 1 := by
      rw [← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow]
      have h3 : (3 : ℕ) • (1 : ZMod 3) = 0 := by decide
      rw [h3, AddChar.map_zero_eq_one, Circle.coe_one]
    have hc2 : (χ₂ 1 : ℂ) ^ 3 = 1 := by
      rw [← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow]
      have h3 : (3 : ℕ) • (1 : ZMod 3) = 0 := by decide
      rw [h3, AddChar.map_zero_eq_one, Circle.coe_one]
    dsimp only [u]
    rw [mul_pow, ← star_pow, hc1, hc2, star_one, mul_one]
  have hu_neg1 : u = -1 := eq_neg_of_add_eq_zero_right ho
  rw [hu_neg1] at hu3
  norm_num at hu3

end FiniteTorus

end PaperLib.ZMod
