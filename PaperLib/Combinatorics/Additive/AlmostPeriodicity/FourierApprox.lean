module

public import PaperLib.Combinatorics.Additive.BohrConvolution
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.MeanInequalities
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Character Extension, Linear Annihilators, and Fourier Approximation Bounds

This module collects finite-abelian character-extension, finite-field annihilator, and discrete
Fourier approximation tools supporting almost-periodicity arguments on finite additive abelian
groups `G`:

1. **Subgroup character extension**: `PaperLib.AddChar.surjective_restrict_addSubgroup`, showing
   that restriction `ψ ↦ ψ ∘ H.subtype` from `AddChar G ℂ` to `AddChar H ℂ` is surjective for every
   subgroup `H ≤ G`.
2. **Finite-field character annihilator**:
   `PaperLib.AddChar.exists_subspace_annihilating_finset_addChar`, showing that any finite set `Λ`
   of additive characters on a finite vector space `E` over a finite field `F` vanishes identically
   on a subspace `V ≤ E` of codimension at most `#Λ`.
3. **Fourier transform & large-spectrum bridge**:
   `PaperLib.AddChar.fourierTransform_normalizedIndicator`,
   `PaperLib.AddChar.norm_fourierTransform_normalizedIndicator`,
   `PaperLib.AddChar.norm_fourierTransform_normalizedIndicator_le_one`,
   `PaperLib.AddChar.fourierTransform_iterExpectConv`,
   `PaperLib.AddChar.largeSpectrum_image_sub_eq`,
   `PaperLib.AddChar.fourierTransform_normalizedIndicator_addSubgroup_eq_one`, and
   `PaperLib.AddChar.norm_fourierTransform_normalizedIndicator_sub_one_le`.
4. **Fourier inner-product approximation**:
   `PaperLib.AddChar.abs_expectInner_expectConv_iterExpectConv_sub_le`, bounding
   `|⟨ν ∗ (μ_X^{(k)} ∗ h), g⟩ - ⟨μ_X^{(k)} ∗ h, g⟩|` in terms of the closeness of `ν̂` to `1` on
   `largeSpectrum X η` and the Fourier `ℓ¹` product of `h` and `g`.
5. **Cauchy–Schwarz / Parseval bounds & `L¹` subset-indicator distance**:
   `PaperLib.AddChar.sum_norm_fourierTransform_diffConv_mul_indicatorFun_le`,
   `PaperLib.AddChar.sum_norm_fourierTransform_expectConv_mul_indicatorFun_le`, and
   `PaperLib.AddChar.expectLpNorm_one_normalizedIndicator_sub_le`.

## Main results

* `PaperLib.AddChar.surjective_restrict_addSubgroup`
* `PaperLib.AddChar.exists_subspace_annihilating_finset_addChar`
* `PaperLib.AddChar.abs_expectInner_expectConv_iterExpectConv_sub_le`
* `PaperLib.AddChar.sum_norm_fourierTransform_diffConv_mul_indicatorFun_le`
* `PaperLib.AddChar.sum_norm_fourierTransform_expectConv_mul_indicatorFun_le`
* `PaperLib.AddChar.expectLpNorm_one_normalizedIndicator_sub_le`

## References

* T. Tao and V. Vu, *Additive Combinatorics*, Cambridge Studies in Advanced Mathematics 105,
  Cambridge University Press, 2006.
* T. Schoen and O. Sisask, *Roth's theorem for four variables and additive structures in sums of
  sparse sets*, Forum Math. Sigma 4 (2016), e5.
* Michael Jaber, Shachar Lovett, Anthony Ostuni, *Strong Bounds for Skew-Corner-Free Sets*,
  arXiv:2404.07380 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset AddChar
open scoped BigOperators

namespace PaperLib.AddChar

/-! ### Subgroup Character Extension and Finite-Field Annihilators -/

section CharacterExtension

/-- Restricting additive characters from a finite additive abelian group `G` to any subgroup
`H ≤ G` is surjective onto `AddChar H ℂ`. -/
theorem surjective_restrict_addSubgroup {G : Type*} [AddCommGroup G] [Finite G]
    (H : AddSubgroup G) :
    Function.Surjective (fun ψ : AddChar G ℂ ↦ ψ.compAddMonoidHom H.subtype) := by
  classical
  have := Fintype.ofFinite G
  let res : AddChar G ℂ →+ AddChar H ℂ :=
    { toFun := fun ψ ↦ ψ.compAddMonoidHom H.subtype
      map_zero' := by
        ext x
        simp
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext x
        simp }
  have hker : res.ker = H.orthogonalAnnihilator := by
    ext ψ
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_orthogonalAnnihilator_iff, res,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    constructor
    · intro h x hx
      have hx' := DFunLike.congr_fun h ⟨x, hx⟩
      simpa using hx'
    · intro h
      ext ⟨x, hx⟩
      simpa using h x hx
  have hlag : Nat.card (AddChar G ℂ ⧸ res.ker) * Nat.card res.ker = Nat.card (AddChar G ℂ) := by
    have h := AddSubgroup.card_mul_index res.ker
    rw [AddSubgroup.index_eq_card, mul_comm] at h
    exact h
  have hrange_eq : Nat.card res.range = Nat.card (AddChar G ℂ ⧸ res.ker) :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange res).toEquiv.symm
  have hcardG : Nat.card (AddChar G ℂ) = Fintype.card G := by
    rw [Nat.card_eq_fintype_card, AddChar.card_eq]
  have hcardH : Nat.card (AddChar H ℂ) = Nat.card H := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, AddChar.card_eq]
  have horth : Nat.card H * Nat.card H.orthogonalAnnihilator = Fintype.card G :=
    H.card_mul_card_orthogonalAnnihilator
  have hpos : 0 < Nat.card H.orthogonalAnnihilator := Nat.card_pos
  have hcard_range : Nat.card res.range = Nat.card (AddChar H ℂ) := by
    rw [hrange_eq, hcardH]
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [← hker, hlag, hcardG, ← horth, hker]
  have htop : res.range = ⊤ := AddSubgroup.eq_top_of_card_eq _ hcard_range
  intro φ
  have hmem : φ ∈ res.range := by
    rw [htop]
    trivial
  exact hmem

/-- Every finite set `Λ` of complex additive characters on a finite vector space `E` over a finite
field `F` vanishes identically on a linear subspace `V ≤ E` of codimension at most `#Λ`. -/
theorem exists_subspace_annihilating_finset_addChar
    {F : Type*} [Field F] [Finite F]
    {E : Type*} [AddCommGroup E] [Module F E] [Finite E]
    (Λ : Finset (AddChar E ℂ)) :
    ∃ V : Submodule F E,
      Module.finrank F (E ⧸ V) ≤ #Λ ∧
      ∀ γ ∈ Λ, ∀ v ∈ V, γ v = 1 := by
  classical
  have := Fintype.ofFinite F
  have := Fintype.ofFinite E
  have hF_card : 1 < Fintype.card (AddChar F ℂ) := by
    rw [AddChar.card_eq]
    exact Fintype.one_lt_card
  have : Nontrivial (AddChar F ℂ) := Fintype.one_lt_card_iff_nontrivial.mp hF_card
  obtain ⟨ψ₀, hψ₀⟩ := exists_ne (0 : AddChar F ℂ)
  have hψ₀_val : ∃ c : F, ψ₀ c ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hψ₀
    ext c
    simpa using hall c
  obtain ⟨c₀, hc₀⟩ := hψ₀_val
  let Φ : (E →ₗ[F] F) →+ AddChar E ℂ :=
    { toFun := fun ℓ ↦ ψ₀.compAddMonoidHom ℓ.toAddMonoidHom
      map_zero' := by
        ext x
        simp
      map_add' := fun ℓ₁ ℓ₂ ↦ by
        ext x
        simp [map_add_eq_mul] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro ℓ hℓ
    by_contra hℓ_ne
    have hne : ∃ x : E, ℓ x ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hℓ_ne (LinearMap.ext hall)
    obtain ⟨x, hx⟩ := hne
    have hval := DFunLike.congr_fun hℓ ((c₀ * (ℓ x)⁻¹) • x)
    dsimp only [Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hval
    rw [compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe, map_smul, smul_eq_mul,
      AddChar.zero_apply, mul_assoc, inv_mul_cancel₀ hx, mul_one] at hval
    exact hc₀ hval
  have hfin : Module.finrank F (Module.Dual F E) = Module.finrank F E :=
    Subspace.dual_finrank_eq
  let e_dual : (E →ₗ[F] F) ≃ E := (LinearEquiv.ofFinrankEq (Module.Dual F E) E hfin).toEquiv
  have : Finite (E →ₗ[F] F) := Finite.of_equiv E e_dual.symm
  have := Fintype.ofFinite (E →ₗ[F] F)
  have hcard_dual : Fintype.card (E →ₗ[F] F) = Fintype.card (AddChar E ℂ) := by
    rw [AddChar.card_eq]
    exact Fintype.card_congr e_dual
  have hΦ_bij : Function.Bijective Φ :=
    (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, hcard_dual⟩
  let e : (E →ₗ[F] F) ≃ AddChar E ℂ := Equiv.ofBijective Φ hΦ_bij
  let T : E →ₗ[F] (Λ → F) :=
    { toFun := fun x γ ↦ e.symm γ.val x
      map_add' := fun x y ↦ by
        ext γ
        simp
      map_smul' := fun r x ↦ by
        ext γ
        simp }
  refine ⟨LinearMap.ker T, ?_, ?_⟩
  · have hdim_eq : Module.finrank F (E ⧸ LinearMap.ker T) = Module.finrank F (LinearMap.range T) :=
      LinearEquiv.finrank_eq T.quotKerEquivRange
    have hle : Module.finrank F (LinearMap.range T) ≤ Module.finrank F (Λ → F) :=
      Submodule.finrank_le (LinearMap.range T)
    rw [hdim_eq]
    exact hle.trans (by simp)
  · intro γ hγ v hv
    have hTv : e.symm γ v = 0 := by
      have h0 : T v = 0 := LinearMap.mem_ker.mp hv
      exact congrFun h0 ⟨γ, hγ⟩
    have heq : γ = Φ (e.symm γ) := (e.apply_symm_apply γ).symm
    rw [heq]
    simp [Φ, hTv]

end CharacterExtension

/-! ### Fourier Transform and Large-Spectrum Bridge Lemmas -/

section FourierBridge

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The expectation-normalized Fourier transform of the normalized indicator `μ_A` equals
`(#A)⁻¹ * star (γ.charSum A)`. -/
theorem fourierTransform_normalizedIndicator {A : Finset G} (hA : A.Nonempty) (γ : AddChar G ℂ) :
    fourierTransform (fun x ↦ (normalizedIndicator A x : ℂ)) γ =
      (#A : ℂ)⁻¹ * star (γ.charSum A) := by
  classical
  have hne : Nonempty G := ⟨hA.choose⟩
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [fourierTransform_apply, Fintype.expect_eq_sum_div_card]
  have hsum :
      ∑ x : G, (normalizedIndicator A x : ℂ) * γ (-x) =
        ∑ x ∈ A, ((Fintype.card G : ℂ) / (#A : ℂ)) * γ (-x) := by
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [normalizedIndicator_eq_of_mem hx]
      push_cast
      rfl
    · intro x _ hx
      rw [normalizedIndicator_eq_zero_of_notMem hx]
      simp
  rw [hsum, ← Finset.mul_sum]
  have hstar : star (γ.charSum A) = ∑ x ∈ A, γ (-x) := by
    rw [charSum_def, Complex.star_def, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact (γ.map_neg_eq_conj x).symm
  rw [← hstar]
  field_simp [hG]

/-- The modulus of the Fourier transform of `μ_A` equals `‖γ.charSum A‖ / #A`. -/
theorem norm_fourierTransform_normalizedIndicator {A : Finset G} (hA : A.Nonempty)
    (γ : AddChar G ℂ) :
    ‖fourierTransform (fun x ↦ (normalizedIndicator A x : ℂ)) γ‖ =
      ‖γ.charSum A‖ / (#A : ℝ) := by
  rw [fourierTransform_normalizedIndicator hA, norm_mul, norm_inv, Complex.norm_natCast,
    norm_star, inv_mul_eq_div]

/-- The Fourier transform of any normalized subset indicator is bounded in modulus by `1`. -/
theorem norm_fourierTransform_normalizedIndicator_le_one (A : Finset G) (γ : AddChar G ℂ) :
    ‖fourierTransform (fun x ↦ (normalizedIndicator A x : ℂ)) γ‖ ≤ 1 := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · have hzero : (fun x : G ↦ (normalizedIndicator (∅ : Finset G) x : ℂ)) = 0 := by
      ext x
      simp
    rw [hzero, fourierTransform_zero]
    simp
  · rw [norm_fourierTransform_normalizedIndicator hA]
    have hpos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
    exact (div_le_one hpos).mpr (norm_charSum_le_card γ A)

/-- For every `k ≥ 1`, the Fourier transform of the `k`-fold iterated convolution `f^{(k)}`
equals `f̂(γ)^k`. -/
theorem fourierTransform_iterExpectConv {k : ℕ} (hk : 1 ≤ k) (f : G → ℝ) (γ : AddChar G ℂ) :
    fourierTransform (fun x ↦ (iterExpectConv k f x : ℂ)) γ =
      (fourierTransform (fun x ↦ (f x : ℂ)) γ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp [iterExpectConv_one]
  | succ n hn ih =>
    rw [iterExpectConv_add_one hn, fourierTransform_expectConv, ih, pow_succ']

/-- Shifting a finite subset `T` by `-t₀` leaves its `η`-large spectrum unchanged. -/
theorem largeSpectrum_image_sub_eq [DecidableEq G] (T : Finset G) (t₀ : G) (η : ℝ) :
    largeSpectrum (T.image fun b ↦ b - t₀) η = largeSpectrum T η := by
  ext ψ
  simp only [mem_largeSpectrum_iff]
  have hcard : #(T.image fun b ↦ b - t₀) = #T :=
    Finset.card_image_of_injective T (sub_left_injective)
  have hsum : ψ.charSum (T.image fun b ↦ b - t₀) = ψ.charSum T * ψ (-t₀) := by
    rw [charSum_def, Finset.sum_image (fun a _ b _ hab ↦ sub_left_injective hab), charSum_def,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only
    rw [sub_eq_add_neg, map_add_eq_mul]
  rw [hcard, hsum, norm_mul, AddChar.norm_apply, mul_one]

/-- If a character `γ` is trivial on a subgroup `H ≤ G`, then the Fourier transform of the
normalized indicator of `H` at `γ` equals `1`. -/
theorem fourierTransform_normalizedIndicator_addSubgroup_eq_one (H : AddSubgroup G)
    {γ : AddChar G ℂ} (hγ : ∀ x ∈ H, γ x = 1) :
    fourierTransform
      (fun x ↦ (normalizedIndicator (Set.toFinite (H : Set G)).toFinset x : ℂ)) γ = 1 := by
  set A : Finset G := (Set.toFinite (H : Set G)).toFinset
  have hA : A.Nonempty := ⟨0, (Set.Finite.mem_toFinset _).mpr H.zero_mem⟩
  have hsum : γ.charSum A = (#A : ℂ) := by
    rw [charSum_def]
    calc
      ∑ x ∈ A, γ x = ∑ _x ∈ A, (1 : ℂ) :=
        Finset.sum_congr rfl fun x hx ↦ hγ x ((Set.Finite.mem_toFinset _).mp hx)
      _ = (#A : ℂ) := by simp
  have hcard_ne : (#A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  rw [fourierTransform_normalizedIndicator hA, hsum, Complex.star_def, map_natCast,
    inv_mul_cancel₀ hcard_ne]

/-- If `‖γ x - 1‖ ≤ θ` on a nonempty finite set `A`, then `‖(μ_A)̂(γ) - 1‖ ≤ θ`. -/
theorem norm_fourierTransform_normalizedIndicator_sub_one_le {A : Finset G} (hA : A.Nonempty)
    {γ : AddChar G ℂ} {θ : ℝ} (hθ : ∀ x ∈ A, ‖γ x - 1‖ ≤ θ) :
    ‖fourierTransform (fun x ↦ (normalizedIndicator A x : ℂ)) γ - 1‖ ≤ θ := by
  have hcard_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
  have hcard_ne : (#A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  have heq :
      fourierTransform (fun x ↦ (normalizedIndicator A x : ℂ)) γ - 1 =
        (#A : ℂ)⁻¹ * star (∑ x ∈ A, (γ x - 1)) := by
    rw [fourierTransform_normalizedIndicator hA, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one, ← charSum_def, star_sub, Complex.star_def, map_natCast, mul_sub,
      inv_mul_cancel₀ hcard_ne]
  rw [heq, norm_mul, norm_inv, Complex.norm_natCast, norm_star]
  calc
    (#A : ℝ)⁻¹ * ‖∑ x ∈ A, (γ x - 1)‖
      ≤ (#A : ℝ)⁻¹ * ∑ x ∈ A, ‖γ x - 1‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hcard_pos.le)
    _ ≤ (#A : ℝ)⁻¹ * ∑ _x ∈ A, θ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx ↦ hθ x hx)
          (inv_nonneg.mpr hcard_pos.le)
    _ = (#A : ℝ)⁻¹ * ((#A : ℝ) * θ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = θ := inv_mul_cancel_left₀ hcard_pos.ne' θ

end FourierBridge

/-! ### Fourier Inner-Product Approximation -/

section FourierInnerApprox

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Plancherel identity for real-valued expectation inner products lifted to `ℂ`. -/
private lemma ofReal_expectInner_eq_sum_fourierTransform (f g : G → ℝ) :
    (expectInner f g : ℂ) =
      ∑ γ : AddChar G ℂ,
        fourierTransform (fun x ↦ (f x : ℂ)) γ *
          star (fourierTransform (fun x ↦ (g x : ℂ)) γ) := by
  rw [expectInner_def, Fintype.expect_eq_sum_div_card]
  push_cast
  have hinv : ∀ x : G, (f x : ℂ) =
      ∑ γ : AddChar G ℂ, fourierTransform (fun y ↦ (f y : ℂ)) γ * γ x := fun x ↦ by
    simpa [invFourierTransform_apply] using
      (congrFun (invFourierTransform_fourierTransform (fun y ↦ (f y : ℂ))) x).symm
  have hsum :
      (∑ x : G, (f x : ℂ) * (g x : ℂ)) / (Fintype.card G : ℂ) =
        ∑ γ : AddChar G ℂ,
          fourierTransform (fun y ↦ (f y : ℂ)) γ *
            ((∑ x : G, (g x : ℂ) * γ x) / (Fintype.card G : ℂ)) := by
    calc
      (∑ x : G, (f x : ℂ) * (g x : ℂ)) / (Fintype.card G : ℂ)
        = (∑ x : G, (∑ γ : AddChar G ℂ,
            fourierTransform (fun y ↦ (f y : ℂ)) γ * γ x) * (g x : ℂ)) /
            (Fintype.card G : ℂ) := by
            congr 1
            exact Finset.sum_congr rfl fun x _ ↦ by rw [← hinv x]
      _ = (∑ x : G, ∑ γ : AddChar G ℂ,
            fourierTransform (fun y ↦ (f y : ℂ)) γ * ((g x : ℂ) * γ x)) /
            (Fintype.card G : ℂ) := by
            congr 1
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun γ _ ↦ by ring
      _ = (∑ γ : AddChar G ℂ, ∑ x : G,
            fourierTransform (fun y ↦ (f y : ℂ)) γ * ((g x : ℂ) * γ x)) /
            (Fintype.card G : ℂ) := by
            rw [Finset.sum_comm]
      _ = ∑ γ : AddChar G ℂ,
            (fourierTransform (fun y ↦ (f y : ℂ)) γ * ∑ x : G, (g x : ℂ) * γ x) /
              (Fintype.card G : ℂ) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun γ _ ↦ ?_
            rw [← Finset.mul_sum]
      _ = ∑ γ : AddChar G ℂ,
            fourierTransform (fun y ↦ (f y : ℂ)) γ *
              ((∑ x : G, (g x : ℂ) * γ x) / (Fintype.card G : ℂ)) := by
            refine Finset.sum_congr rfl fun γ _ ↦ mul_div_assoc _ _ _
  rw [hsum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  congr 1
  rw [fourierTransform_apply, Fintype.expect_eq_sum_div_card, Complex.star_def, map_div₀, map_sum,
    map_natCast]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, ← γ.map_neg_eq_conj, neg_neg]

/-- Fourier inner-product approximation: if `ν` is a probability distribution whose Fourier
transform lies within `θ` of `1` on the `η`-large spectrum of `X`, then convolving
`μ_X^{(k)} ∗ h` with `ν` perturbs its inner product against `g` by at most
`(θ + 2 * η^k) * ∑ γ, ‖ĥ(γ)‖ * ‖ĝ(γ)‖`. -/
theorem abs_expectInner_expectConv_iterExpectConv_sub_le
    {ν : G → ℝ} (hν : IsProbDist ν) {X : Finset G} (hX : X.Nonempty)
    {h g : G → ℝ} {k : ℕ} (hk : 1 ≤ k) {η θ : ℝ} (hη : 0 < η) (hθ : 0 ≤ θ)
    (hsmall : ∀ γ ∈ largeSpectrum X η,
      ‖fourierTransform (fun x ↦ (ν x : ℂ)) γ - 1‖ ≤ θ) :
    |expectInner (expectConv ν (expectConv (iterExpectConv k (normalizedIndicator X)) h)) g -
      expectInner (expectConv (iterExpectConv k (normalizedIndicator X)) h) g| ≤
      (θ + 2 * η ^ k) *
        ∑ γ : AddChar G ℂ,
          ‖fourierTransform (fun x ↦ (h x : ℂ)) γ‖ *
            ‖fourierTransform (fun x ↦ (g x : ℂ)) γ‖ := by
  have hdiff :
      ((expectInner (expectConv ν (expectConv (iterExpectConv k (normalizedIndicator X)) h)) g -
          expectInner (expectConv (iterExpectConv k (normalizedIndicator X)) h) g : ℝ) : ℂ) =
        ∑ γ : AddChar G ℂ,
          (fourierTransform (fun x ↦ (ν x : ℂ)) γ - 1) *
            (fourierTransform (fun x ↦ (normalizedIndicator X x : ℂ)) γ) ^ k *
            fourierTransform (fun x ↦ (h x : ℂ)) γ *
            star (fourierTransform (fun x ↦ (g x : ℂ)) γ) := by
    rw [Complex.ofReal_sub, ofReal_expectInner_eq_sum_fourierTransform,
      ofReal_expectInner_eq_sum_fourierTransform, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [fourierTransform_expectConv, fourierTransform_expectConv,
      fourierTransform_iterExpectConv hk]
    ring
  have ⟨hν_nn, hν_exp⟩ := (isProbDist_def ν).mp hν
  have hν_le_one : ∀ γ : AddChar G ℂ,
      ‖fourierTransform (fun x ↦ (ν x : ℂ)) γ‖ ≤ 1 := by
    intro γ
    calc
      ‖fourierTransform (fun x ↦ (ν x : ℂ)) γ‖
        ≤ 𝔼 x : G, ‖(ν x : ℂ)‖ := norm_fourierTransform_le_expect_norm _ γ
      _ = 𝔼 x : G, ν x :=
          Finset.expect_congr rfl fun x _ ↦ by
            rw [Complex.norm_real, Real.norm_of_nonneg (hν_nn x)]
      _ = 1 := hν_exp
  have hpointwise : ∀ γ : AddChar G ℂ,
      ‖fourierTransform (fun x ↦ (ν x : ℂ)) γ - 1‖ *
          ‖fourierTransform (fun x ↦ (normalizedIndicator X x : ℂ)) γ‖ ^ k ≤
        θ + 2 * η ^ k := by
    intro γ
    by_cases hγ : γ ∈ largeSpectrum X η
    · have h1 : ‖fourierTransform (fun x ↦ (ν x : ℂ)) γ - 1‖ ≤ θ := hsmall γ hγ
      have h2 : ‖fourierTransform (fun x ↦ (normalizedIndicator X x : ℂ)) γ‖ ^ k ≤ 1 :=
        pow_le_one₀ (norm_nonneg _) (norm_fourierTransform_normalizedIndicator_le_one X γ)
      have h3 : ‖fourierTransform (fun x ↦ (ν x : ℂ)) γ - 1‖ *
          ‖fourierTransform (fun x ↦ (normalizedIndicator X x : ℂ)) γ‖ ^ k ≤ θ := by
        calc
          ‖fourierTransform (fun x ↦ (ν x : ℂ)) γ - 1‖ *
              ‖fourierTransform (fun x ↦ (normalizedIndicator X x : ℂ)) γ‖ ^ k
            ≤ θ * 1 := mul_le_mul h1 h2 (pow_nonneg (norm_nonneg _) _) hθ
          _ = θ := mul_one θ
      linarith [pow_nonneg hη.le k]
    · have hlt : ‖γ.charSum X‖ < η * (#X : ℝ) := by
        rw [mem_largeSpectrum_iff, not_le] at hγ
        exact hγ
      have hX_pos : (0 : ℝ) < #X := Nat.cast_pos.mpr hX.card_pos
      have hμ_le : ‖fourierTransform (fun x ↦ (normalizedIndicator X x : ℂ)) γ‖ ≤ η := by
        rw [norm_fourierTransform_normalizedIndicator hX]
        exact (div_le_iff₀ hX_pos).mpr hlt.le
      have hpow : ‖fourierTransform (fun x ↦ (normalizedIndicator X x : ℂ)) γ‖ ^ k ≤ η ^ k :=
        pow_le_pow_left₀ (norm_nonneg _) hμ_le k
      have hν2 : ‖fourierTransform (fun x ↦ (ν x : ℂ)) γ - 1‖ ≤ 2 := by
        have htri := norm_sub_le (fourierTransform (fun x ↦ (ν x : ℂ)) γ) 1
        rw [norm_one] at htri
        linarith [hν_le_one γ]
      have h3 : ‖fourierTransform (fun x ↦ (ν x : ℂ)) γ - 1‖ *
          ‖fourierTransform (fun x ↦ (normalizedIndicator X x : ℂ)) γ‖ ^ k ≤ 2 * η ^ k :=
        mul_le_mul hν2 hpow (pow_nonneg (norm_nonneg _) _) (by norm_num)
      linarith
  calc
    |expectInner (expectConv ν (expectConv (iterExpectConv k (normalizedIndicator X)) h)) g -
        expectInner (expectConv (iterExpectConv k (normalizedIndicator X)) h) g|
      = ‖((expectInner (expectConv ν (expectConv (iterExpectConv k (normalizedIndicator X)) h)) g -
          expectInner (expectConv (iterExpectConv k (normalizedIndicator X)) h) g : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖∑ γ : AddChar G ℂ,
          (fourierTransform (fun x ↦ (ν x : ℂ)) γ - 1) *
            (fourierTransform (fun x ↦ (normalizedIndicator X x : ℂ)) γ) ^ k *
            fourierTransform (fun x ↦ (h x : ℂ)) γ *
            star (fourierTransform (fun x ↦ (g x : ℂ)) γ)‖ := by
        rw [hdiff]
    _ ≤ ∑ γ : AddChar G ℂ,
          ‖(fourierTransform (fun x ↦ (ν x : ℂ)) γ - 1) *
            (fourierTransform (fun x ↦ (normalizedIndicator X x : ℂ)) γ) ^ k *
            fourierTransform (fun x ↦ (h x : ℂ)) γ *
            star (fourierTransform (fun x ↦ (g x : ℂ)) γ)‖ := norm_sum_le _ _
    _ = ∑ γ : AddChar G ℂ,
          (‖fourierTransform (fun x ↦ (ν x : ℂ)) γ - 1‖ *
            ‖fourierTransform (fun x ↦ (normalizedIndicator X x : ℂ)) γ‖ ^ k) *
          (‖fourierTransform (fun x ↦ (h x : ℂ)) γ‖ *
            ‖fourierTransform (fun x ↦ (g x : ℂ)) γ‖) := by
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_star]
        ring
    _ ≤ ∑ γ : AddChar G ℂ,
          (θ + 2 * η ^ k) *
            (‖fourierTransform (fun x ↦ (h x : ℂ)) γ‖ *
              ‖fourierTransform (fun x ↦ (g x : ℂ)) γ‖) := by
        refine Finset.sum_le_sum fun γ _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (hpointwise γ)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (θ + 2 * η ^ k) *
          ∑ γ : AddChar G ℂ,
            ‖fourierTransform (fun x ↦ (h x : ℂ)) γ‖ *
              ‖fourierTransform (fun x ↦ (g x : ℂ)) γ‖ :=
        (Finset.mul_sum _ _ _).symm

end FourierInnerApprox

/-! ### Cauchy–Schwarz / Parseval Bounds and `L¹` Subset-Indicator Distance -/

section ParsevalAndL1

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Parseval `L²` energy of a normalized subset indicator:
`∑ γ, ‖(μ_M)̂(γ)‖² = |G| / |M|`. -/
private lemma sum_norm_fourierTransform_normalizedIndicator_sq {M : Finset G} (hM : M.Nonempty) :
    ∑ γ : AddChar G ℂ, ‖fourierTransform (fun x ↦ (normalizedIndicator M x : ℂ)) γ‖ ^ 2 =
      (Fintype.card G : ℝ) / (#M : ℝ) := by
  classical
  have hne : Nonempty G := ⟨hM.choose⟩
  have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hM_ne : (#M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.card_pos.ne'
  rw [← expect_norm_sq_eq_sum_fourierTransform, Fintype.expect_eq_sum_div_card]
  have hsum :
      ∑ x : G, ‖(normalizedIndicator M x : ℂ)‖ ^ 2 =
        ∑ _x ∈ M, ((Fintype.card G : ℝ) / (#M : ℝ)) ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ M)]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (normalizedIndicator_nonneg M x),
        normalizedIndicator_eq_of_mem hx]
    · intro x _ hx
      rw [normalizedIndicator_eq_zero_of_notMem hx]
      simp
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  field_simp [hG, hM_ne]

/-- Parseval `L²` energy of a subset indicator:
`∑ γ, ‖(1_S)̂(γ)‖² = |S| / |G|`. -/
private lemma sum_norm_fourierTransform_indicatorFun_sq (S : Finset G) :
    ∑ γ : AddChar G ℂ, ‖fourierTransform (fun x ↦ (indicatorFun S x : ℂ)) γ‖ ^ 2 =
      (#S : ℝ) / (Fintype.card G : ℝ) := by
  classical
  rw [← expect_norm_sq_eq_sum_fourierTransform, Fintype.expect_eq_sum_div_card]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · calc
      ∑ x ∈ S, ‖(indicatorFun S x : ℂ)‖ ^ 2 = ∑ _x ∈ S, (1 : ℝ) :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [indicatorFun_eq_one_of_mem hx]
          simp
      _ = (#S : ℝ) := by simp
  · intro x _ hx
    rw [indicatorFun_eq_zero_of_notMem hx]
    simp

/-- Cauchy–Schwarz / Parseval bound for the Fourier product of `μ_M` and `1_S`. -/
private lemma sum_norm_fourierTransform_normalizedIndicator_mul_indicatorFun_le
    {M : Finset G} (hM : M.Nonempty) (S : Finset G) :
    ∑ γ : AddChar G ℂ,
        ‖fourierTransform (fun x ↦ (normalizedIndicator M x : ℂ)) γ‖ *
          ‖fourierTransform (fun x ↦ (indicatorFun S x : ℂ)) γ‖ ≤
      Real.sqrt ((#S : ℝ) / (#M : ℝ)) := by
  have hne : Nonempty G := ⟨hM.choose⟩
  have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (AddChar G ℂ))
    (fun γ ↦ ‖fourierTransform (fun x ↦ (normalizedIndicator M x : ℂ)) γ‖)
    (fun γ ↦ ‖fourierTransform (fun x ↦ (indicatorFun S x : ℂ)) γ‖)
  rw [sum_norm_fourierTransform_normalizedIndicator_sq hM,
    sum_norm_fourierTransform_indicatorFun_sq S] at hcs
  have hprod : ((Fintype.card G : ℝ) / (#M : ℝ)) * ((#S : ℝ) / (Fintype.card G : ℝ)) =
      (#S : ℝ) / (#M : ℝ) := by
    field_simp [hG]
  calc
    ∑ γ : AddChar G ℂ,
        ‖fourierTransform (fun x ↦ (normalizedIndicator M x : ℂ)) γ‖ *
          ‖fourierTransform (fun x ↦ (indicatorFun S x : ℂ)) γ‖
      ≤ Real.sqrt ((Fintype.card G : ℝ) / (#M : ℝ)) *
          Real.sqrt ((#S : ℝ) / (Fintype.card G : ℝ)) := hcs
    _ = Real.sqrt (((Fintype.card G : ℝ) / (#M : ℝ)) * ((#S : ℝ) / (Fintype.card G : ℝ))) :=
        (Real.sqrt_mul (by positivity) _).symm
    _ = Real.sqrt ((#S : ℝ) / (#M : ℝ)) := by rw [hprod]

/-- Cauchy–Schwarz / Parseval bound for the Fourier product of `μ_{M₁} ∘ μ_{M₂}` and `1_S`. -/
theorem sum_norm_fourierTransform_diffConv_mul_indicatorFun_le
    {M₁ M₂ : Finset G} (hM₁ : M₁.Nonempty) (hM₂ : M₂.Nonempty) (S : Finset G) :
    ∑ γ : AddChar G ℂ,
        ‖fourierTransform (fun x ↦ (diffConv (normalizedIndicator M₁)
            (normalizedIndicator M₂) x : ℂ)) γ‖ *
          ‖fourierTransform (fun x ↦ (indicatorFun S x : ℂ)) γ‖ ≤
      Real.sqrt ((#S : ℝ) / (#M₁ : ℝ)) := by
  have hle :
      ∑ γ : AddChar G ℂ,
          ‖fourierTransform (fun x ↦ (diffConv (normalizedIndicator M₁)
              (normalizedIndicator M₂) x : ℂ)) γ‖ *
            ‖fourierTransform (fun x ↦ (indicatorFun S x : ℂ)) γ‖ ≤
        ∑ γ : AddChar G ℂ,
          ‖fourierTransform (fun x ↦ (normalizedIndicator M₁ x : ℂ)) γ‖ *
            ‖fourierTransform (fun x ↦ (indicatorFun S x : ℂ)) γ‖ := by
    refine Finset.sum_le_sum fun γ _ ↦ ?_
    rw [fourierTransform_diffConv, norm_mul, norm_star]
    have h2 : ‖fourierTransform (fun x ↦ (normalizedIndicator M₂ x : ℂ)) γ‖ ≤ 1 := by
      rw [norm_fourierTransform_normalizedIndicator hM₂]
      exact (div_le_one (Nat.cast_pos.mpr hM₂.card_pos)).mpr (norm_charSum_le_card γ M₂)
    have hmul :
        ‖fourierTransform (fun x ↦ (normalizedIndicator M₁ x : ℂ)) γ‖ *
            ‖fourierTransform (fun x ↦ (normalizedIndicator M₂ x : ℂ)) γ‖ ≤
          ‖fourierTransform (fun x ↦ (normalizedIndicator M₁ x : ℂ)) γ‖ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
  exact hle.trans (sum_norm_fourierTransform_normalizedIndicator_mul_indicatorFun_le hM₁ S)

/-- Cauchy–Schwarz / Parseval bound for the Fourier product of `μ_{M₁} ∗ μ_{M₂}` and `1_S`. -/
theorem sum_norm_fourierTransform_expectConv_mul_indicatorFun_le
    {M₁ M₂ : Finset G} (hM₁ : M₁.Nonempty) (hM₂ : M₂.Nonempty) (S : Finset G) :
    ∑ γ : AddChar G ℂ,
        ‖fourierTransform (fun x ↦ (expectConv (normalizedIndicator M₁)
            (normalizedIndicator M₂) x : ℂ)) γ‖ *
          ‖fourierTransform (fun x ↦ (indicatorFun S x : ℂ)) γ‖ ≤
      Real.sqrt ((#S : ℝ) / (#M₁ : ℝ)) := by
  have hle :
      ∑ γ : AddChar G ℂ,
          ‖fourierTransform (fun x ↦ (expectConv (normalizedIndicator M₁)
              (normalizedIndicator M₂) x : ℂ)) γ‖ *
            ‖fourierTransform (fun x ↦ (indicatorFun S x : ℂ)) γ‖ ≤
        ∑ γ : AddChar G ℂ,
          ‖fourierTransform (fun x ↦ (normalizedIndicator M₁ x : ℂ)) γ‖ *
            ‖fourierTransform (fun x ↦ (indicatorFun S x : ℂ)) γ‖ := by
    refine Finset.sum_le_sum fun γ _ ↦ ?_
    rw [fourierTransform_expectConv, norm_mul]
    have h2 : ‖fourierTransform (fun x ↦ (normalizedIndicator M₂ x : ℂ)) γ‖ ≤ 1 := by
      rw [norm_fourierTransform_normalizedIndicator hM₂]
      exact (div_le_one (Nat.cast_pos.mpr hM₂.card_pos)).mpr (norm_charSum_le_card γ M₂)
    have hmul :
        ‖fourierTransform (fun x ↦ (normalizedIndicator M₁ x : ℂ)) γ‖ *
            ‖fourierTransform (fun x ↦ (normalizedIndicator M₂ x : ℂ)) γ‖ ≤
          ‖fourierTransform (fun x ↦ (normalizedIndicator M₁ x : ℂ)) γ‖ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
  exact hle.trans (sum_norm_fourierTransform_normalizedIndicator_mul_indicatorFun_le hM₁ S)

end ParsevalAndL1

section SubsetL1

variable {G : Type*} [Fintype G]

/-- `L¹` distance between normalized indicators of nested nonempty finite subsets `M ⊆ B`:
`‖μ_M - μ_B‖₁ ≤ 2 * (1 - |M| / |B|)`. -/
theorem expectLpNorm_one_normalizedIndicator_sub_le
    {M B : Finset G} (hM : M.Nonempty) (hMB : M ⊆ B) :
    expectLpNorm 1 (normalizedIndicator M - normalizedIndicator B) ≤
      2 * (1 - (#M : ℝ) / (#B : ℝ)) := by
  classical
  have hne : Nonempty G := ⟨hM.choose⟩
  have hB : B.Nonempty := hM.mono hMB
  have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hM_pos : (0 : ℝ) < #M := Nat.cast_pos.mpr hM.card_pos
  have hB_pos : (0 : ℝ) < #B := Nat.cast_pos.mpr hB.card_pos
  have hcard_le : (#M : ℝ) ≤ (#B : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hMB)
  rw [expectLpNorm_one, Fintype.expect_eq_sum_div_card]
  have hsupp :
      ∑ x : G, |(normalizedIndicator M - normalizedIndicator B) x| =
        ∑ x ∈ B, |normalizedIndicator M x - normalizedIndicator B x| := by
    rw [← Finset.sum_subset (Finset.subset_univ B)]
    · rfl
    · intro x _ hxB
      have hxM : x ∉ M := fun h ↦ hxB (hMB h)
      simp only [Pi.sub_apply, normalizedIndicator_eq_zero_of_notMem hxM,
        normalizedIndicator_eq_zero_of_notMem hxB, sub_self, abs_zero]
  rw [hsupp, ← Finset.sum_sdiff hMB]
  have hsum_M :
      ∑ x ∈ M, |normalizedIndicator M x - normalizedIndicator B x| =
        (#M : ℝ) * ((Fintype.card G : ℝ) / (#M : ℝ) - (Fintype.card G : ℝ) / (#B : ℝ)) := by
    calc
      ∑ x ∈ M, |normalizedIndicator M x - normalizedIndicator B x|
        = ∑ _x ∈ M, ((Fintype.card G : ℝ) / (#M : ℝ) - (Fintype.card G : ℝ) / (#B : ℝ)) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [normalizedIndicator_eq_of_mem hx, normalizedIndicator_eq_of_mem (hMB hx)]
          have hsub_nn : 0 ≤ (Fintype.card G : ℝ) / (#M : ℝ) - (Fintype.card G : ℝ) / (#B : ℝ) := by
            refine sub_nonneg.mpr ?_
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hM_pos hcard_le
          exact abs_of_nonneg hsub_nn
      _ = (#M : ℝ) * ((Fintype.card G : ℝ) / (#M : ℝ) - (Fintype.card G : ℝ) / (#B : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hsum_sdiff :
      ∑ x ∈ B \ M, |normalizedIndicator M x - normalizedIndicator B x| =
        ((#B : ℝ) - (#M : ℝ)) * ((Fintype.card G : ℝ) / (#B : ℝ)) := by
    have hsdiff_card : (#(B \ M) : ℝ) = (#B : ℝ) - (#M : ℝ) := by
      rw [Finset.card_sdiff_of_subset hMB, Nat.cast_sub (Finset.card_le_card hMB)]
    calc
      ∑ x ∈ B \ M, |normalizedIndicator M x - normalizedIndicator B x|
        = ∑ _x ∈ B \ M, ((Fintype.card G : ℝ) / (#B : ℝ)) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [Finset.mem_sdiff] at hx
          rw [normalizedIndicator_eq_zero_of_notMem hx.2, normalizedIndicator_eq_of_mem hx.1,
            zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      _ = (#(B \ M) : ℝ) * ((Fintype.card G : ℝ) / (#B : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((#B : ℝ) - (#M : ℝ)) * ((Fintype.card G : ℝ) / (#B : ℝ)) := by rw [hsdiff_card]
  rw [hsum_sdiff, hsum_M]
  refine le_of_eq ?_
  field_simp [hG, hM_pos.ne', hB_pos.ne']
  ring

end SubsetL1

/-! ### Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness on `ZMod 4` and `ZMod 2` exercising subgroup character extension,
finite-field character annihilation, and `L¹` subset-indicator distance under standard Lean
axioms. -/
private theorem fourierApprox_nonvacuity_witness :
    ∃ (H : AddSubgroup (ZMod 4)) (V : Submodule (ZMod 2) (ZMod 2))
      (M B : Finset (ZMod 4)),
      M.Nonempty ∧ M ⊆ B ∧ #M < #B ∧
      Module.finrank (ZMod 2) ((ZMod 2) ⧸ V) ≤ #({zmodTwoSignChar} : Finset (AddChar (ZMod 2) ℂ)) ∧
      (∀ γ ∈ ({zmodTwoSignChar} : Finset (AddChar (ZMod 2) ℂ)), ∀ v ∈ V, γ v = 1) ∧
      expectLpNorm 1 (normalizedIndicator M - normalizedIndicator B) ≤
        2 * (1 - (#M : ℝ) / (#B : ℝ)) ∧
      Function.Surjective (fun ψ : AddChar (ZMod 4) ℂ ↦ ψ.compAddMonoidHom H.subtype) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨V, hdim, hann⟩ :=
    exists_subspace_annihilating_finset_addChar (F := ZMod 2) (E := ZMod 2) {zmodTwoSignChar}
  refine ⟨zmodFourEvenSubgroup, V, {0}, {0, 2}, by simp, by decide, by decide, hdim, hann,
    expectLpNorm_one_normalizedIndicator_sub_le (M := ({0} : Finset (ZMod 4)))
      (B := ({0, 2} : Finset (ZMod 4))) (by simp) (by decide),
    surjective_restrict_addSubgroup zmodFourEvenSubgroup⟩

end Witness

end PaperLib.AddChar
