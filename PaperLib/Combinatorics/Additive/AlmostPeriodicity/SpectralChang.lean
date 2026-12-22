module

public import PaperLib.Combinatorics.Additive.BohrConvolution
public import PaperLib.Combinatorics.Additive.RegularBohr.MultiBohr

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Spectral Chang Lemmas on Finite Abelian Groups and Regular Multi-Width Bohr Sets

This module develops relative dissociation, Rudin exponential moment bounds, finite-abelian Chang's
lemma, and the regular multi-width Bohr-set Chang lemma on a finite additive abelian group `G`,
built directly on `AddChar.normalizedIndicator`, `AddChar.expectConv`, `AddChar.iterExpectConv`,
and `AddChar.MultiBohr` under standard Lean axioms:

1. **Relative dissociation (`PaperLib.AddChar.DissociatedRel`)**: predicate forbidding nontrivial
   `{-1, 0, 1}`-combinations of `Λ` from landing in `S`, subset and monotonicity properties,
   maximal dissociated subset extraction (`PaperLib.AddChar.exists_maximal_dissociatedRel`), and
   `{-1, 0, 1}` representation modulo symmetric `S` containing `0`
   (`PaperLib.AddChar.exists_coeff_sub_sum_mem_of_maximal_dissociatedRel`).
2. **Finite-abelian Chang's lemma**: specializing the multi-width Bohr Rudin exponential moment
   bound to the rank-zero Bohr set `MultiBohr.mk ∅ (fun _ ↦ 1)` yields both the dissociated
   cardinality bound `#Λ < ⌈16 * η⁻¹ ^ 2 * Real.log (4 * |G| / |X|)⌉₊ + 1`
   (`PaperLib.AddChar.chang_dissociated_card_le`) and a small dissociated spanning subset
   `Λ ⊆ largeSpectrum X η` whose `AddSubgroup.closure` contains `largeSpectrum X η`
   (`PaperLib.AddChar.exists_dissociated_span_largeSpectrum`).
3. **Regular multi-width Bohr-set Chang's lemma (`PaperLib.AddChar.multiBohr_spectral_chang`)**:
   given a regular `MultiBohr` set `B₀` and a nonempty subset `X ⊆ B₀.toFinset` of relative density
   `δ = #X / #B₀.toFinset`, constructs a regular multi-width Bohr set `B'''` with
   `B₀.freq ⊆ B'''.freq`, `B'''.rank ≤ B₀.rank + k₀`, `B'''.toFinset ⊆ B₀.toFinset`,
   width contraction `∀ ψ ∈ B₀.freq, B'''.width ψ ≤ B₀.width ψ`, controlled relative density,
   and `‖γ t - 1‖ ≤ θ` for all `γ ∈ largeSpectrum X η` and `t ∈ B'''.toFinset`.

## Main definitions

* `PaperLib.AddChar.DissociatedRel`

## Main results

* `PaperLib.AddChar.exists_maximal_dissociatedRel`
* `PaperLib.AddChar.exists_coeff_sub_sum_mem_of_maximal_dissociatedRel`
* `PaperLib.AddChar.chang_dissociated_card_le`
* `PaperLib.AddChar.exists_dissociated_span_largeSpectrum`
* `PaperLib.AddChar.multiBohr_spectral_chang`

## References

* M.-C. Chang, *A polynomial bound in Freiman's theorem*, Duke Math. J. 113 (2002), no. 3,
  399–419.
* T. Schoen and O. Sisask, *Roth's theorem for four variables and additive structures in sums of
  sparse sets*, Forum Math. Sigma 4 (2016), e5.
* T. F. Bloom and O. Sisask, *The Kelley–Meka bounds for sets free of three-term arithmetic
  progressions*, Essential Number Theory 2 (2023), no. 1, 15–44.
* Michael Jaber, Shachar Lovett, Anthony Ostuni, *Strong Bounds for Skew-Corner-Free Sets*,
  arXiv:2404.07380 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset AddChar
open scoped BigOperators Pointwise

namespace PaperLib.AddChar

/-! ### Relative Dissociation of Characters -/

section DissociatedRel

variable {G : Type*} [AddCommGroup G]

/-- A finite set `Λ` of complex additive characters is dissociated relative to `S` if the only
`{-1, 0, 1}`-valued linear combination of elements of `Λ` lying in `S` is the zero
combination. -/
def DissociatedRel (S Λ : Finset (AddChar G ℂ)) : Prop :=
  ∀ c : Λ → ℤ, (∀ γ, c γ ∈ ({-1, 0, 1} : Finset ℤ)) →
    (∑ γ : Λ, c γ • γ.val) ∈ S → ∀ γ, c γ = 0

/-- Definitional unfolding of `PaperLib.AddChar.DissociatedRel`. -/
theorem dissociatedRel_def (S Λ : Finset (AddChar G ℂ)) :
    DissociatedRel S Λ ↔
      ∀ c : Λ → ℤ, (∀ γ, c γ ∈ ({-1, 0, 1} : Finset ℤ)) →
        (∑ γ : Λ, c γ • γ.val) ∈ S → ∀ γ, c γ = 0 := Iff.rfl

/-- The empty character set is dissociated relative to any finset `S`. -/
@[simp]
theorem dissociatedRel_empty (S : Finset (AddChar G ℂ)) : DissociatedRel S ∅ :=
  fun _ _ _ γ ↦ False.elim (Finset.notMem_empty γ.val γ.property)

/-- Any subset of a set dissociated relative to `S` is dissociated relative to `S`. -/
theorem DissociatedRel.subset {S Λ₁ Λ₂ : Finset (AddChar G ℂ)} (hsub : Λ₁ ⊆ Λ₂)
    (h : DissociatedRel S Λ₂) : DissociatedRel S Λ₁ := by
  classical
  intro c hc hsum γ
  let c' : Λ₂ → ℤ := fun μ ↦ if hμ : μ.val ∈ Λ₁ then c ⟨μ.val, hμ⟩ else 0
  have hc' : ∀ μ, c' μ ∈ ({-1, 0, 1} : Finset ℤ) := fun μ ↦ by
    dsimp [c']; split_ifs <;> [exact hc _; decide]
  let f : AddChar G ℂ → AddChar G ℂ := fun ψ ↦ if hψ : ψ ∈ Λ₁ then c ⟨ψ, hψ⟩ • ψ else 0
  have hsum_eq : ∑ μ : Λ₂, c' μ • μ.val = ∑ γ' : Λ₁, c γ' • γ'.val := by
    have h1 : ∑ μ : Λ₂, c' μ • μ.val = ∑ μ : Λ₂, f μ.val :=
      Finset.sum_congr rfl fun μ _ ↦ by dsimp [c', f]; split_ifs <;> simp
    have h2 : ∑ γ' : Λ₁, c γ' • γ'.val = ∑ γ' : Λ₁, f γ'.val :=
      Finset.sum_congr rfl fun γ' _ ↦ by dsimp [f]; simp [γ'.property]
    rw [h1, h2, Finset.sum_coe_sort Λ₂ f, Finset.sum_coe_sort Λ₁ f]
    exact (Finset.sum_subset hsub fun ψ _ hψ ↦ by simp [f, hψ]).symm
  simpa [c', γ.property] using h c' hc' (hsum_eq ▸ hsum) ⟨γ.val, hsub γ.property⟩

/-- Dissociation relative to `S₂` implies dissociation relative to any subset `S₁ ⊆ S₂`. -/
theorem DissociatedRel.mono_rel {S₁ S₂ Λ : Finset (AddChar G ℂ)} (hS : S₁ ⊆ S₂)
    (h : DissociatedRel S₂ Λ) : DissociatedRel S₁ Λ :=
  fun c hc hmem ↦ h c hc (hS hmem)

/-- No member of a set dissociated relative to `S` can belong to `S`. -/
theorem DissociatedRel.notMem_of_mem {S Λ : Finset (AddChar G ℂ)} (h : DissociatedRel S Λ)
    {γ : AddChar G ℂ} (hγ : γ ∈ Λ) : γ ∉ S := by
  classical
  intro hγS
  let c : Λ → ℤ := fun μ ↦ if μ.val = γ then 1 else 0
  have hc : ∀ μ, c μ ∈ ({-1, 0, 1} : Finset ℤ) := fun μ ↦ by dsimp [c]; split_ifs <;> decide
  have hsum : ∑ μ : Λ, c μ • μ.val = γ := by
    rw [Fintype.sum_eq_single (⟨γ, hγ⟩ : Λ)]
    · simp [c]
    · intro μ hne
      have hne' : μ.val ≠ γ := fun heq ↦ hne (Subtype.ext heq)
      simp [c, hne']
  have hzero := h c hc (hsum ▸ hγS) ⟨γ, hγ⟩
  simp [c] at hzero

private lemma sum_attach_insert_zsmul {γ : AddChar G ℂ} {Λ : Finset (AddChar G ℂ)}
    (hγ : γ ∉ Λ) (c₀ : ↥(insert γ Λ) → ℤ) :
    ∑ μ : ↥(insert γ Λ), c₀ μ • μ.val =
      c₀ ⟨γ, mem_insert_self γ Λ⟩ • γ +
          ∑ μ : Λ, c₀ ⟨μ.val, mem_insert_of_mem μ.property⟩ • μ.val := by
  classical
  let f : AddChar G ℂ → AddChar G ℂ := fun ψ ↦
    if hψ : ψ ∈ insert γ Λ then c₀ ⟨ψ, hψ⟩ • ψ else 0
  have hlhs : ∑ μ : ↥(insert γ Λ), c₀ μ • μ.val = ∑ ψ ∈ insert γ Λ, f ψ :=
    (Finset.sum_congr rfl fun μ _ ↦ by dsimp [f]; simp [μ.property]).trans
      (Finset.sum_coe_sort (insert γ Λ) f)
  have hrhs : ∑ μ : Λ, c₀ ⟨μ.val, mem_insert_of_mem μ.property⟩ • μ.val = ∑ ψ ∈ Λ, f ψ :=
    (Finset.sum_congr rfl fun μ _ ↦ by dsimp [f]; simp [mem_insert_of_mem μ.property]).trans
      (Finset.sum_coe_sort Λ f)
  rw [hlhs, hrhs, Finset.sum_insert hγ]; simp [f]

/-- Existence of an inclusion-maximal subset `Λ ⊆ Γ` that is dissociated relative to `S`. -/
theorem exists_maximal_dissociatedRel (S Γ : Finset (AddChar G ℂ)) :
    ∃ Λ ⊆ Γ, DissociatedRel S Λ ∧ ∀ γ ∈ Γ \ Λ, ¬ DissociatedRel S (insert γ Λ) := by
  classical
  let F : Finset (Finset (AddChar G ℂ)) := Γ.powerset.filter (DissociatedRel S)
  have hFne : F.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset Γ, dissociatedRel_empty S⟩⟩
  obtain ⟨Λ, hΛF, hΛmax⟩ := F.exists_maximal hFne
  refine ⟨Λ, mem_powerset.mp (mem_filter.mp hΛF).1, (mem_filter.mp hΛF).2, fun γ hγ hdiss ↦ ?_⟩
  obtain ⟨hγΓ, hγΛ⟩ := mem_sdiff.mp hγ
  have hmemF : insert γ Λ ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hγΓ,
      mem_powerset.mp (mem_filter.mp hΛF).1⟩), hdiss⟩
  exact hγΛ (hΛmax hmemF (subset_insert γ Λ) (mem_insert_self γ Λ))

/-- Maximal-dissociated representation modulo a symmetric set `S` containing `0`: if `Λ ⊆ Γ`
is maximal with `DissociatedRel S Λ`, then every `γ ∈ Γ` satisfies `γ - ∑ μ : Λ, c μ • μ.1 ∈ S`
for some `c : Λ → {-1, 0, 1}`. -/
theorem exists_coeff_sub_sum_mem_of_maximal_dissociatedRel
    {S Γ Λ : Finset (AddChar G ℂ)} (hΛ : DissociatedRel S Λ)
    (hmax : ∀ γ ∈ Γ \ Λ, ¬ DissociatedRel S (insert γ Λ))
    (h0 : (0 : AddChar G ℂ) ∈ S) (hneg : ∀ ψ ∈ S, -ψ ∈ S)
    {γ : AddChar G ℂ} (hγ : γ ∈ Γ) :
    ∃ c : Λ → ℤ, (∀ μ, c μ ∈ ({-1, 0, 1} : Finset ℤ)) ∧
      γ - ∑ μ : Λ, c μ • μ.val ∈ S := by
  classical
  by_cases hγΛ : γ ∈ Λ
  · let c : Λ → ℤ := fun μ ↦ if μ.val = γ then 1 else 0
    refine ⟨c, fun μ ↦ by dsimp [c]; split_ifs <;> decide, ?_⟩
    have hsum : ∑ μ : Λ, c μ • μ.val = γ := by
      rw [Fintype.sum_eq_single (⟨γ, hγΛ⟩ : Λ)]
      · simp [c]
      · intro μ hne
        have hne' : μ.val ≠ γ := fun heq ↦ hne (Subtype.ext heq)
        simp [c, hne']
    rwa [hsum, sub_self]
  · have hnot := hmax γ (mem_sdiff.mpr ⟨hγ, hγΛ⟩)
    rw [dissociatedRel_def] at hnot; push Not at hnot
    obtain ⟨c₀, hc₀, hsumS, μ₀, hμ₀⟩ := hnot
    let k : ℤ := c₀ ⟨γ, mem_insert_self γ Λ⟩
    let c : Λ → ℤ := fun μ ↦ c₀ ⟨μ.val, mem_insert_of_mem μ.property⟩
    have hc : ∀ μ, c μ ∈ ({-1, 0, 1} : Finset ℤ) := fun μ ↦ hc₀ _
    rw [sum_attach_insert_zsmul hγΛ c₀] at hsumS
    change k • γ + ∑ μ : Λ, c μ • μ.val ∈ S at hsumS
    have hk_ne : k ≠ 0 := by
      intro hk0; rw [hk0, zero_zsmul, zero_add] at hsumS
      have hc0 := hΛ c hc hsumS
      rcases eq_or_ne μ₀ ⟨γ, mem_insert_self γ Λ⟩ with rfl | hne
      · exact hμ₀ hk0
      · exact hμ₀ (hc0 ⟨μ₀.val, (mem_insert.mp μ₀.property).resolve_left fun heq ↦ hne
          (Subtype.ext heq)⟩)
    have hk_pm : k = -1 ∨ k = 1 := by
      have hmem := hc₀ ⟨γ, mem_insert_self γ Λ⟩
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with h | h | h
      · exact Or.inl h
      · exact False.elim (hk_ne h)
      · exact Or.inr h
    rcases hk_pm with hkn | hk1
    · rw [hkn, neg_one_zsmul] at hsumS
      exact ⟨c, hc, by simpa [sub_eq_add_neg, add_comm] using hneg _ hsumS⟩
    · rw [hk1, one_zsmul] at hsumS
      refine ⟨fun μ ↦ -c μ, fun μ ↦ ?_,
        by simpa [sub_eq_add_neg, neg_zsmul, Finset.sum_neg_distrib] using hsumS⟩
      have hmem := hc μ; simp only [mem_insert, mem_singleton] at hmem ⊢
      rcases hmem with h | h | h <;> omega

end DissociatedRel

/-! ### Auxiliary Calculus, Character, and Convolution Lemmas -/

section Helpers

private lemma exp_sub_sq_le_one_add {x : ℝ} (hx : |x| ≤ 1 / 2) :
    Real.exp (x - x ^ 2) ≤ 1 + x := by
  let g : ℝ → ℝ := fun t ↦ (1 + t) * Real.exp (t ^ 2 - t)
  have hg : ∀ t : ℝ, HasDerivAt g (t * (2 * t + 1) * Real.exp (t ^ 2 - t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := (hasDerivAt_id' t).const_add 1
    have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 - u) (2 * t - 1) t := by
      convert (hasDerivAt_pow 2 t).fun_sub (hasDerivAt_id' t) using 1; norm_num
    convert h1.mul h2.exp using 1; ring
  have hcont : Continuous g := by fun_prop
  have hdiff : Differentiable ℝ g := fun t ↦ (hg t).differentiableAt
  have hanti : AntitoneOn g (Set.Icc (-1 / 2 : ℝ) 0) :=
    antitoneOn_of_deriv_nonpos (convex_Icc (-1 / 2 : ℝ) 0) hcont.continuousOn
      hdiff.differentiableOn fun t ht ↦ by
        rw [(hg t).deriv]; have ht' : -1 / 2 < t ∧ t < 0 := by simpa [interior_Icc] using ht
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg ht'.2.le (by linarith)) (Real.exp_pos _).le
  have hmono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) (1 / 2)) hcont.continuousOn
      hdiff.differentiableOn fun t ht ↦ by
        rw [(hg t).deriv]; have ht' : 0 < t ∧ t < 1 / 2 := by simpa [interior_Icc] using ht
        exact mul_nonneg (mul_nonneg ht'.1.le (by linarith)) (Real.exp_pos _).le
  have h1_le_g : 1 ≤ g x := by
    have hg0 : g 0 = 1 := by simp [g]
    rcases abs_le.mp hx with ⟨hx1, hx2⟩
    rcases le_total x 0 with hx0 | hx0
    · exact hg0 ▸ hanti ⟨by linarith, hx0⟩ ⟨by norm_num, le_rfl⟩ hx0
    · exact hg0 ▸ hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx2⟩ hx0
  calc Real.exp (x - x ^ 2) = 1 * Real.exp (x - x ^ 2) := (one_mul _).symm
    _ ≤ g x * Real.exp (x - x ^ 2) := mul_le_mul_of_nonneg_right h1_le_g (Real.exp_pos _).le
    _ = (1 + x) * (Real.exp (x ^ 2 - x) * Real.exp (x - x ^ 2)) := by dsimp [g]; ring
    _ = 1 + x := by rw [← Real.exp_add]; simp

private lemma neg_mem_largeSpectrum_iff {G : Type*} [AddCommGroup G] [Fintype G]
    {A : Finset G} {η : ℝ} {ψ : AddChar G ℂ} :
    -ψ ∈ largeSpectrum A η ↔ ψ ∈ largeSpectrum A η := by
  have hchar : (-ψ).charSum A = star (ψ.charSum A) := by
    rw [charSum_def, charSum_def, star_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change (-ψ) a = star (ψ a)
    rw [AddChar.neg_apply, ψ.map_neg_eq_conj, Complex.star_def]
  simp only [mem_largeSpectrum_iff, hchar, norm_star]

private lemma norm_sub_one_zsmul_le {G : Type*} [AddCommGroup G] [Finite G]
    (ψ : AddChar G ℂ) {c : ℤ} (hc : c ∈ ({-1, 0, 1} : Finset ℤ)) (t : G) :
    ‖(c • ψ) t - 1‖ ≤ ‖ψ t - 1‖ := by
  simp only [mem_insert, mem_singleton] at hc
  rcases hc with rfl | rfl | rfl
  · rw [neg_one_zsmul, AddChar.neg_apply, ψ.map_neg_eq_conj, ← Complex.star_def]
    exact le_of_eq <| by
      calc ‖star (ψ t) - 1‖ = ‖star (ψ t - 1)‖ := by rw [star_sub, star_one]
        _ = ‖ψ t - 1‖ := norm_star _
  · simp [norm_nonneg]
  · simp

private lemma norm_sum_zsmul_sub_one_le {ι G : Type*} [AddCommGroup G] [Finite G]
    (s : Finset ι) (f : ι → AddChar G ℂ) (c : ι → ℤ)
    (hc : ∀ i ∈ s, c i ∈ ({-1, 0, 1} : Finset ℤ)) (t : G) :
    ‖(∑ i ∈ s, c i • f i) t - 1‖ ≤ ∑ i ∈ s, ‖f i t - 1‖ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddChar.add_apply]
    have hsplit : (c a • f a) t * (∑ i ∈ s, c i • f i) t - 1 =
        (c a • f a) t * ((∑ i ∈ s, c i • f i) t - 1) + ((c a • f a) t - 1) := by ring
    rw [hsplit]
    calc _ ≤ ‖(c a • f a) t * ((∑ i ∈ s, c i • f i) t - 1)‖ + ‖(c a • f a) t - 1‖ :=
          norm_add_le _ _
      _ = ‖(∑ i ∈ s, c i • f i) t - 1‖ + ‖(c a • f a) t - 1‖ := by
          rw [norm_mul, (c a • f a).norm_apply t, one_mul]
      _ ≤ (∑ i ∈ s, ‖f i t - 1‖) + ‖f a t - 1‖ :=
          add_le_add (ih fun i hi ↦ hc i (mem_insert_of_mem hi))
            (norm_sub_one_zsmul_le (f a) (hc a (mem_insert_self a s)) t)
      _ = ‖f a t - 1‖ + ∑ i ∈ s, ‖f i t - 1‖ := add_comm _ _

private lemma iterExpectConv_nonneg {G : Type*} [AddCommGroup G] [Fintype G]
    {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) {k : ℕ} (hk : 1 ≤ k) (x : G) :
    0 ≤ iterExpectConv k f x := by
  induction k, hk using Nat.le_induction generalizing x with
  | base => rw [iterExpectConv_one]; exact hf x
  | succ m hm ih => rw [iterExpectConv_add_one hm]; exact expectConv_nonneg hf ih x

private lemma expect_iterExpectConv_eq_one {G : Type*} [AddCommGroup G] [Fintype G]
    {f : G → ℝ} (hf : 𝔼 x : G, f x = 1) {k : ℕ} (hk : 1 ≤ k) :
    𝔼 x : G, iterExpectConv k f x = 1 := by
  induction k, hk using Nat.le_induction with
  | base => rw [iterExpectConv_one]; exact hf
  | succ m hm ih => rw [iterExpectConv_add_one hm, expect_expectConv, hf, ih, one_mul]

private lemma fourierTransform_iterExpectConv {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℝ) {k : ℕ} (hk : 1 ≤ k) (γ : AddChar G ℂ) :
    fourierTransform (fun x : G ↦ (iterExpectConv k f x : ℂ)) γ =
      (fourierTransform (fun x : G ↦ (f x : ℂ)) γ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => rw [iterExpectConv_one, pow_one]
  | succ m hm ih => rw [iterExpectConv_add_one hm, fourierTransform_expectConv, ih, pow_succ']

private lemma fourierTransform_normalizedIndicator_zero {G : Type*} [AddCommGroup G] [Fintype G]
    {A : Finset G} (hA : A.Nonempty) :
    fourierTransform (fun x : G ↦ (normalizedIndicator A x : ℂ)) 0 = 1 := by
  rw [fourierTransform_zero_char, Fintype.expect_eq_sum_div_card]
  have hcast : (∑ x : G, (normalizedIndicator A x : ℂ)) / (Fintype.card G : ℂ) =
      ((𝔼 x : G, normalizedIndicator A x : ℝ) : ℂ) := by
    rw [Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
      Complex.ofReal_natCast]
  rw [hcast, expect_normalizedIndicator_eq_one hA, Complex.ofReal_one]

private lemma norm_fourierTransform_normalizedIndicator_le_one {G : Type*} [AddCommGroup G]
    [Fintype G] {A : Finset G} (hA : A.Nonempty) (γ : AddChar G ℂ) :
    ‖fourierTransform (fun x : G ↦ (normalizedIndicator A x : ℂ)) γ‖ ≤ 1 := by
  calc ‖fourierTransform (fun x : G ↦ (normalizedIndicator A x : ℂ)) γ‖
      ≤ 𝔼 x : G, ‖(normalizedIndicator A x : ℂ)‖ := norm_fourierTransform_le_expect_norm _ γ
    _ = 𝔼 x : G, normalizedIndicator A x := Finset.expect_congr rfl fun x _ ↦ by
          rw [Complex.norm_real, Real.norm_of_nonneg (normalizedIndicator_nonneg A x)]
    _ = 1 := expect_normalizedIndicator_eq_one hA

private lemma fourierTransform_normalizedIndicator_neg_char {G : Type*} [AddCommGroup G]
    [Fintype G] {X : Finset G} (hX : X.Nonempty) (γ : AddChar G ℂ) :
    fourierTransform (fun x : G ↦ (normalizedIndicator X x : ℂ)) (-γ) =
      ((#X : ℝ) : ℂ)⁻¹ * γ.charSum X := by
  classical
  have hne : Nonempty G := ⟨hX.choose⟩
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [fourierTransform_apply, Fintype.expect_eq_sum_div_card, div_eq_inv_mul, charSum_def]
  have hterm : ∀ x : G, (normalizedIndicator X x : ℂ) * (-γ) (-x) =
      if x ∈ X then ((Fintype.card G : ℂ) / (#X : ℂ)) * γ x else 0 := fun x ↦ by
    by_cases hx : x ∈ X
    · rw [normalizedIndicator_eq_of_mem hx, AddChar.neg_apply, neg_neg]; simp [hx]
    · rw [normalizedIndicator_eq_zero_of_notMem hx]; simp [hx]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
    Finset.univ_inter, ← Finset.mul_sum]
  push_cast; field_simp [hG]

private lemma norm_fourierTransform_normalizedIndicator_neg_char {G : Type*} [AddCommGroup G]
    [Fintype G] {X : Finset G} (hX : X.Nonempty) (γ : AddChar G ℂ) :
    ‖fourierTransform (fun x : G ↦ (normalizedIndicator X x : ℂ)) (-γ)‖ =
      ‖γ.charSum X‖ / (#X : ℝ) := by
  rw [fourierTransform_normalizedIndicator_neg_char hX γ, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_natCast, div_eq_inv_mul]

private lemma support_iterExpectConv_normalizedIndicator_subset {G : Type*} [AddCommGroup G]
    [Fintype G] {B : MultiBohr G} {k : ℕ} (hk : 1 ≤ k)
    {y : G} (hy : iterExpectConv k (normalizedIndicator B.toFinset) y ≠ 0) :
    y ∈ (B.dilate (k : ℝ)).toFinset := by
  classical
  induction k, hk using Nat.le_induction generalizing y with
  | base =>
    rw [iterExpectConv_one] at hy
    rw [Nat.cast_one, MultiBohr.dilate_one]
    by_contra hnot; exact hy (normalizedIndicator_eq_zero_of_notMem hnot)
  | succ m hm ih =>
    rw [iterExpectConv_add_one hm, expectConv_apply] at hy
    have hex : ∃ z : G, normalizedIndicator B.toFinset z *
        iterExpectConv m (normalizedIndicator B.toFinset) (y - z) ≠ 0 := by
      by_contra hno; push Not at hno; exact hy (Finset.expect_eq_zero fun z _ ↦ hno z)
    obtain ⟨z, hz⟩ := hex
    have hz_mem : z ∈ (B.dilate 1).toFinset := by
      rw [MultiBohr.dilate_one]
      by_contra hnot; exact left_ne_zero_of_mul hz (normalizedIndicator_eq_zero_of_notMem hnot)
    have hadd := B.add_dilate_toFinset_subset 1 (m : ℝ)
      (Finset.add_mem_add hz_mem (ih (right_ne_zero_of_mul hz)))
    rwa [show z + (y - z) = y by abel,
      show (1 : ℝ) + (m : ℝ) = ((m + 1 : ℕ) : ℝ) by push_cast; ring] at hadd

private lemma normalizedIndicator_le_expectConv_dilate_iterExpectConv {G : Type*} [AddCommGroup G]
    [Fintype G] {B₀ : MultiBohr G} (hB₀ : B₀.IsRegular)
    {X : Finset G} (hX_sub : X ⊆ B₀.toFinset) (hX_ne : X.Nonempty)
    {t₁ : ℝ} (ht₁₀ : 0 < t₁) (ht₁₁ : t₁ ≤ 1) {r : ℕ} (hr : 1 ≤ r) (x : G) :
    normalizedIndicator X x ≤
      (2 / ((#X : ℝ) / (#B₀.toFinset : ℝ))) *
        expectConv
          (normalizedIndicator (B₀.dilate (1 + 1 / (100 * (max B₀.rank 1 : ℝ)))).toFinset)
          (iterExpectConv r (normalizedIndicator
            (B₀.dilate (t₁ / (100 * (max B₀.rank 1 : ℝ) * (r : ℝ)))).toFinset))
          x := by
  classical
  let D : ℝ := (max B₀.rank 1 : ℝ)
  have hD_pos : 0 < D := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  let B₁ : MultiBohr G := B₀.dilate (t₁ / (100 * D * (r : ℝ)))
  let B₀_plus : MultiBohr G := B₀.dilate (1 + 1 / (100 * D))
  have hB₁_ne : B₁.toFinset.Nonempty :=
    B₁.toFinset_nonempty (hB₀.nonnegWidth.dilate (by positivity))
  have hB₀_plus_ne : B₀_plus.toFinset.Nonempty :=
    B₀_plus.toFinset_nonempty (hB₀.nonnegWidth.dilate (by positivity))
  have hB₀_ne : B₀.toFinset.Nonempty := B₀.toFinset_nonempty hB₀.nonnegWidth
  by_cases hx : x ∈ X
  · have hxB₀ : x ∈ (B₀.dilate 1).toFinset := by simpa [MultiBohr.dilate_one] using hX_sub hx
    have hconv_eq :
        expectConv (normalizedIndicator B₀_plus.toFinset)
            (iterExpectConv r (normalizedIndicator B₁.toFinset)) x =
          (Fintype.card G : ℝ) / (#B₀_plus.toFinset : ℝ) := by
      rw [expectConv_comm, expectConv_apply]
      have hpt : ∀ y : G, iterExpectConv r (normalizedIndicator B₁.toFinset) y *
            normalizedIndicator B₀_plus.toFinset (x - y) =
          iterExpectConv r (normalizedIndicator B₁.toFinset) y *
            ((Fintype.card G : ℝ) / (#B₀_plus.toFinset : ℝ)) := fun y ↦ by
        by_cases hy0 : iterExpectConv r (normalizedIndicator B₁.toFinset) y = 0
        · simp [hy0]
        · have hyB₁ := support_iterExpectConv_normalizedIndicator_subset hr hy0
          have hB₁_dil_eq : B₁.dilate (r : ℝ) = B₀.dilate (t₁ / (100 * D)) := by
            dsimp [B₁]; rw [MultiBohr.dilate_dilate]; congr 1; field_simp [hr_pos.ne']
          have hy_sub : y ∈ (B₀.dilate (1 / (100 * D))).toFinset := by
            rw [hB₁_dil_eq] at hyB₁
            exact B₀.dilate_toFinset_mono hB₀.nonnegWidth
              (div_le_div_of_nonneg_right ht₁₁ (by positivity)) hyB₁
          have hneg_y : -y ∈ (B₀.dilate (1 / (100 * D))).toFinset := by
            rw [← (B₀.dilate (1 / (100 * D))).neg_toFinset]
            exact Finset.mem_neg.mpr (by simpa using hy_sub)
          have hxy : x - y ∈ B₀_plus.toFinset := by
            rw [sub_eq_add_neg]
            exact B₀.add_dilate_toFinset_subset 1 (1 / (100 * D)) (Finset.add_mem_add hxB₀ hneg_y)
          rw [normalizedIndicator_eq_of_mem hxy]
      rw [Finset.expect_congr rfl fun y _ ↦ hpt y, ← Finset.expect_mul,
        expect_iterExpectConv_eq_one (expect_normalizedIndicator_eq_one hB₁_ne) hr, one_mul]
    have hcard_le : (#B₀_plus.toFinset : ℝ) ≤ 2 * (#B₀.toFinset : ℝ) :=
      hB₀.card_dilate_le_two_mul (by rw [abs_of_pos (by positivity)])
    have hcard_plus_pos : (0 : ℝ) < (#B₀_plus.toFinset : ℝ) := Nat.cast_pos.mpr hB₀_plus_ne.card_pos
    have hcard_X_pos : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr hX_ne.card_pos
    have hcard_B₀_pos : (0 : ℝ) < (#B₀.toFinset : ℝ) := Nat.cast_pos.mpr hB₀_ne.card_pos
    rw [normalizedIndicator_eq_of_mem hx, hconv_eq]
    have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg (Fintype.card G)) hcard_plus_pos hcard_le
    have h2 : (Fintype.card G : ℝ) / (#X : ℝ) =
        (2 / ((#X : ℝ) / (#B₀.toFinset : ℝ))) *
          ((Fintype.card G : ℝ) / (2 * (#B₀.toFinset : ℝ))) := by
      field_simp [hcard_X_pos.ne', hcard_B₀_pos.ne']
    rw [h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
  · rw [normalizedIndicator_eq_zero_of_notMem hx]
    exact mul_nonneg (by positivity) (expectConv_nonneg (normalizedIndicator_nonneg _)
      (fun y ↦ iterExpectConv_nonneg (normalizedIndicator_nonneg _) hr y) x)

end Helpers

/-! ### Rudin Polynomial Moment Bound and Dissociated Cardinality Bounds -/

section RudinMoment

private lemma prod_univ_addChar_zsmul_apply {ι G : Type*} [Fintype ι] [AddCommGroup G]
    (f : ι → AddChar G ℂ) (c : ι → ℤ) (x : G) :
    (∏ γ : ι, (c γ • f γ) x) = (∑ γ : ι, c γ • f γ) x := by
  classical
  have h : ∀ (s : Finset ι), (∏ γ ∈ s, (c γ • f γ) x) = (∑ γ ∈ s, c γ • f γ) x := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, AddChar.add_apply]
  exact h Finset.univ

private lemma expectInner_expectConv_rudinPoly_le {G : Type*} [AddCommGroup G] [Fintype G]
    {B₀_plus B₁ : MultiBohr G} (hB₀_plus : B₀_plus.PosWidth) (hB₁ : B₁.PosWidth)
    {Λ' : Finset (AddChar G ℂ)} (hΛ'_pos : 1 ≤ #Λ')
    (hΛ'_diss : DissociatedRel (largeSpectrum B₁.toFinset (1 / 2)) Λ')
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    {u : AddChar G ℂ → ℂ} (hu : ∀ γ ∈ Λ', ‖u γ‖ = 1) :
    expectInner
        (expectConv (normalizedIndicator B₀_plus.toFinset)
          (iterExpectConv (2 * #Λ') (normalizedIndicator B₁.toFinset)))
        (fun x : G ↦ ∏ γ ∈ Λ', (1 + (η / 2) * (u γ * γ x).re)) ≤ 2 := by
  classical
  let r : ℕ := 2 * #Λ'
  have hr : 1 ≤ r := by omega
  let F : G → ℝ := expectConv (normalizedIndicator B₀_plus.toFinset)
    (iterExpectConv r (normalizedIndicator B₁.toFinset))
  let P : G → ℝ := fun x ↦ ∏ γ ∈ Λ', (1 + (η / 2) * (u γ * γ x).re)
  have hB₀_plus_ne := B₀_plus.toFinset_nonempty hB₀_plus.nonnegWidth
  have hB₁_ne := B₁.toFinset_nonempty hB₁.nonnegWidth
  let S_int : Finset ℤ := {-1, 0, 1}
  let coeff : AddChar G ℂ → ℤ → ℂ := fun γ c ↦
    if c = 0 then 1 else if c = 1 then ((η / 4 : ℝ) : ℂ) * u γ else ((η / 4 : ℝ) : ℂ) * star (u γ)
  have hcoeff_norm : ∀ γ ∈ Λ', ∀ c ∈ S_int, ‖coeff γ c‖ ≤ 1 := fun γ hγ c hc ↦ by
    simp only [S_int, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · simp only [coeff, show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte, show (-1 : ℤ) ≠ 1 by decide]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_star, hu γ hγ,
        mul_one]; linarith
    · simp [coeff]
    · simp only [coeff, one_ne_zero, ↓reduceIte]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hu γ hγ, mul_one]
      linarith
  have hfactor : ∀ γ ∈ Λ', ∀ x : G,
      ((1 + (η / 2) * (u γ * γ x).re : ℝ) : ℂ) = ∑ c ∈ S_int, coeff γ c * (c • γ) x := by
    intro γ _ x
    have hre : ((u γ * γ x).re : ℂ) = (u γ * γ x + star (u γ) * (-γ) x) / 2 := by
      have h1 := Complex.add_conj (u γ * γ x)
      have hconj : (starRingEnd ℂ) (u γ * γ x) = star (u γ) * (-γ) x := by
        rw [← Complex.star_def, star_mul, mul_comm (star (γ x)) (star (u γ))]
        congr 1; rw [AddChar.neg_apply, γ.map_neg_eq_conj, Complex.star_def]
      rw [hconj] at h1
      have h2 : ((2 : ℂ) * ((u γ * γ x).re : ℂ)) = u γ * γ x + star (u γ) * (-γ) x := by
        simpa [Complex.ofReal_mul] using h1.symm
      rw [← h2]; ring
    have hsum : ∑ c ∈ S_int, coeff γ c * (c • γ) x =
        coeff γ (-1) * ((-1 : ℤ) • γ) x + coeff γ 0 * ((0 : ℤ) • γ) x +
          coeff γ 1 * ((1 : ℤ) • γ) x := by
      simp only [S_int]; rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]; ring
    rw [hsum]
    simp only [coeff, show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte, show (-1 : ℤ) ≠ 1 by decide,
      one_ne_zero, neg_one_zsmul, zero_zsmul, one_zsmul, AddChar.zero_apply, mul_one]
    push_cast; rw [hre]; ring
  let PiSet : Finset (Λ' → ℤ) := Fintype.piFinset fun _ : Λ' ↦ S_int
  have hP_exp : ∀ x : G, (P x : ℂ) =
      ∑ c ∈ PiSet, (∏ γ : Λ', coeff γ.val (c γ)) * (∑ γ : Λ', c γ • γ.val) x := fun x ↦ by
    dsimp [P]; rw [Complex.ofReal_prod, ← Finset.prod_coe_sort Λ']
    rw [Finset.prod_congr rfl fun γ _ ↦ hfactor γ.val γ.property x, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.prod_mul_distrib, prod_univ_addChar_zsmul_apply]; simp only [Finset.univ_eq_attach]
  have hinner_eq : ((expectInner F P : ℝ) : ℂ) =
      ∑ c ∈ PiSet, (∏ γ : Λ', coeff γ.val (c γ)) *
        fourierTransform (fun x : G ↦ (normalizedIndicator B₀_plus.toFinset x : ℂ))
          (-(∑ γ : Λ', c γ • γ.val)) *
        (fourierTransform (fun x : G ↦ (normalizedIndicator B₁.toFinset x : ℂ))
          (-(∑ γ : Λ', c γ • γ.val))) ^ r := by
    rw [expectInner_def, Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
      Complex.ofReal_natCast, div_eq_inv_mul, Finset.mul_sum]
    have hsum_x : ∑ x : G, (Fintype.card G : ℂ)⁻¹ * (F x * P x : ℝ) =
        𝔼 x : G, (F x : ℂ) * (P x : ℂ) := by
      rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by push_cast; ring
    rw [hsum_x]; simp_rw [hP_exp, Finset.mul_sum]; rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    let χ : AddChar G ℂ := ∑ γ : Λ', c γ • γ.val
    have hχ_exp : 𝔼 x : G, (F x : ℂ) * ((∏ γ : Λ', coeff γ.val (c γ)) * χ x) =
        (∏ γ : Λ', coeff γ.val (c γ)) * fourierTransform (fun x : G ↦ (F x : ℂ)) (-χ) := by
      have hterm : ∀ x : G, (F x : ℂ) * ((∏ γ : Λ', coeff γ.val (c γ)) * χ x) =
          (∏ γ : Λ', coeff γ.val (c γ)) * ((F x : ℂ) * (-χ) (-x)) := fun x ↦ by
        rw [AddChar.neg_apply, neg_neg]; ring
      simp_rw [hterm, ← Finset.mul_expect, fourierTransform_apply]
    rw [hχ_exp]; dsimp only [F]
    rw [fourierTransform_expectConv, fourierTransform_iterExpectConv _ hr, mul_assoc]
  have h0_mem : (0 : Λ' → ℤ) ∈ PiSet := Fintype.mem_piFinset.mpr fun _ ↦ by simp [S_int]
  have h0_term :
      (∏ γ : Λ', coeff γ.val ((0 : Λ' → ℤ) γ)) *
        fourierTransform (fun x : G ↦ (normalizedIndicator B₀_plus.toFinset x : ℂ))
          (-(∑ γ : Λ', (0 : Λ' → ℤ) γ • γ.val)) *
        (fourierTransform (fun x : G ↦ (normalizedIndicator B₁.toFinset x : ℂ))
          (-(∑ γ : Λ', (0 : Λ' → ℤ) γ • γ.val))) ^ r = 1 := by
    have hcoeff0 : ∏ γ : Λ', coeff γ.val (0 : ℤ) = 1 := Finset.prod_eq_one fun γ _ ↦ by simp [coeff]
    have hχ0 : -(∑ γ : Λ', (0 : Λ' → ℤ) γ • γ.val) = 0 := by simp
    simp only [Pi.zero_apply] at hcoeff0 hχ0 ⊢
    rw [hcoeff0, hχ0, one_mul, fourierTransform_normalizedIndicator_zero hB₀_plus_ne,
      fourierTransform_normalizedIndicator_zero hB₁_ne, one_pow, mul_one]
  have hother_term : ∀ c ∈ PiSet.erase 0,
      ‖(∏ γ : Λ', coeff γ.val (c γ)) *
        fourierTransform (fun x : G ↦ (normalizedIndicator B₀_plus.toFinset x : ℂ))
          (-(∑ γ : Λ', c γ • γ.val)) *
        (fourierTransform (fun x : G ↦ (normalizedIndicator B₁.toFinset x : ℂ))
          (-(∑ γ : Λ', c γ • γ.val))) ^ r‖ ≤ (1 / 2 : ℝ) ^ r := by
    intro c hc
    obtain ⟨hc_ne, hcPi⟩ := Finset.mem_erase.mp hc
    have hcS : ∀ γ : Λ', c γ ∈ S_int := Fintype.mem_piFinset.mp hcPi
    have hnotS : ∑ γ : Λ', c γ • γ.val ∉ largeSpectrum B₁.toFinset (1 / 2) :=
      fun hmem ↦ hc_ne (funext (hΛ'_diss c hcS hmem))
    have hft₁ : ‖fourierTransform (fun x : G ↦ (normalizedIndicator B₁.toFinset x : ℂ))
        (-(∑ γ : Λ', c γ • γ.val))‖ ≤ 1 / 2 := by
      rw [norm_fourierTransform_normalizedIndicator_neg_char hB₁_ne]
      rw [mem_largeSpectrum_iff] at hnotS; push Not at hnotS
      exact (div_le_iff₀ (Nat.cast_pos.mpr hB₁_ne.card_pos)).mpr hnotS.le
    have hft₀ := norm_fourierTransform_normalizedIndicator_le_one hB₀_plus_ne
      (-(∑ γ : Λ', c γ • γ.val))
    have hprod_bd : ‖∏ γ : Λ', coeff γ.val (c γ)‖ ≤ 1 := by
      rw [norm_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun γ _ ↦
        hcoeff_norm γ.val γ.property (c γ) (hcS γ)).trans_eq Finset.prod_const_one
    rw [norm_mul, norm_mul, norm_pow]
    calc _ ≤ 1 * 1 * (1 / 2 : ℝ) ^ r :=
          mul_le_mul (mul_le_mul hprod_bd hft₀ (norm_nonneg _) zero_le_one)
            (pow_le_pow_left₀ (norm_nonneg _) hft₁ r) (pow_nonneg (norm_nonneg _) r) (by norm_num)
      _ = (1 / 2 : ℝ) ^ r := by ring
  have hnorm_total : ‖((expectInner F P : ℝ) : ℂ)‖ ≤ 2 := by
    rw [hinner_eq, ← Finset.add_sum_erase _ _ h0_mem, h0_term]
    calc ‖1 + ∑ c ∈ PiSet.erase 0, _‖
        ≤ ‖(1 : ℂ)‖ + ‖∑ c ∈ PiSet.erase 0, _‖ := norm_add_le _ _
      _ ≤ 1 + ∑ c ∈ PiSet.erase 0, (1 / 2 : ℝ) ^ r := by
          rw [norm_one]
          linarith [(norm_sum_le (PiSet.erase 0) _).trans (Finset.sum_le_sum hother_term)]
      _ = 1 + (#(PiSet.erase 0) : ℝ) * (1 / 2 : ℝ) ^ r := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 + (3 ^ #Λ' : ℝ) * (1 / 2 : ℝ) ^ r := by
          have hcardPi : #(PiSet.erase 0) ≤ 3 ^ #Λ' := by
            calc #(PiSet.erase 0) ≤ #PiSet := Finset.card_erase_le
              _ = ∏ _γ : Λ', #S_int := Fintype.card_piFinset _
              _ = 3 ^ #Λ' := by simp [show #S_int = 3 by decide]
          have hcardR : (#(PiSet.erase 0) : ℝ) ≤ (3 ^ #Λ' : ℝ) := by exact_mod_cast hcardPi
          gcongr
      _ = 1 + (3 / 4 : ℝ) ^ #Λ' := by dsimp [r]; rw [pow_mul, ← mul_pow]; norm_num
      _ ≤ 2 := by linarith [pow_le_one₀ (n := #Λ') (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)]
  exact (le_abs_self (expectInner F P)).trans (by simpa [Complex.norm_real] using hnorm_total)

private lemma card_lt_of_dissociatedRel_largeSpectrum {G : Type*} [AddCommGroup G] [Fintype G]
    {B₀ : MultiBohr G} (hB₀ : B₀.IsRegular)
    {X : Finset G} (hX_sub : X ⊆ B₀.toFinset) (hX_ne : X.Nonempty)
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) {t₁ : ℝ} (ht₁₀ : 0 < t₁) (ht₁₁ : t₁ ≤ 1)
    {Λ : Finset (AddChar G ℂ)} (hΛ_sub : Λ ⊆ largeSpectrum X η)
    (hΛ_diss : DissociatedRel
      (largeSpectrum (B₀.dilate (t₁ / (100 * (max B₀.rank 1 : ℝ) *
        (2 * ((⌈16 * η⁻¹ ^ 2 *
          Real.log (4 / ((#X : ℝ) / (#B₀.toFinset : ℝ)))⌉₊ + 1 : ℕ) : ℝ))))).toFinset
        (1 / 2)) Λ) :
    #Λ < ⌈16 * η⁻¹ ^ 2 * Real.log (4 / ((#X : ℝ) / (#B₀.toFinset : ℝ)))⌉₊ + 1 := by
  classical
  let δ : ℝ := (#X : ℝ) / (#B₀.toFinset : ℝ)
  let k₀ : ℕ := ⌈16 * η⁻¹ ^ 2 * Real.log (4 / δ)⌉₊ + 1
  by_contra hge; push Not at hge
  obtain ⟨Λ', hΛ'sub, hΛ'card⟩ := Finset.exists_subset_card_eq hge
  have hΛ'spec : Λ' ⊆ largeSpectrum X η := hΛ'sub.trans hΛ_sub
  have hD_pos : (0 : ℝ) < (max B₀.rank 1 : ℝ) := by positivity
  have hk₀_pos : 0 < k₀ := Nat.succ_pos _
  let B₁ : MultiBohr G := B₀.dilate (t₁ / (100 * (max B₀.rank 1 : ℝ) * (2 * (k₀ : ℝ))))
  let B₀_plus : MultiBohr G := B₀.dilate (1 + 1 / (100 * (max B₀.rank 1 : ℝ)))
  have hB₁_pos : B₁.PosWidth := hB₀.posWidth.dilate (by positivity)
  have hB₀_plus_pos : B₀_plus.PosWidth := hB₀.posWidth.dilate (by positivity)
  have hΛ'diss : DissociatedRel (largeSpectrum B₁.toFinset (1 / 2)) Λ' :=
    (show DissociatedRel (largeSpectrum B₁.toFinset (1 / 2)) Λ from hΛ_diss).subset hΛ'sub
  let z : AddChar G ℂ → ℂ := fun γ ↦
    fourierTransform (fun x : G ↦ (normalizedIndicator X x : ℂ)) (-γ)
  let u : AddChar G ℂ → ℂ := fun γ ↦ star (z γ) / (‖z γ‖ : ℂ)
  have hz_ge : ∀ γ ∈ Λ', η ≤ ‖z γ‖ := fun γ hγ ↦ by
    change η ≤ ‖fourierTransform (fun x : G ↦ (normalizedIndicator X x : ℂ)) (-γ)‖
    rw [norm_fourierTransform_normalizedIndicator_neg_char hX_ne]
    exact (le_div_iff₀ (Nat.cast_pos.mpr hX_ne.card_pos)).mpr
      (mem_largeSpectrum_iff.mp (hΛ'spec hγ))
  have hu_norm : ∀ γ ∈ Λ', ‖u γ‖ = 1 := fun γ hγ ↦ by
    have hpos : 0 < ‖z γ‖ := hη₀.trans_le (hz_ge γ hγ)
    simp only [u, norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      div_self hpos.ne']
  have huz_re : ∀ γ ∈ Λ', (u γ * z γ).re = ‖z γ‖ := fun γ hγ ↦ by
    have hpos : 0 < ‖z γ‖ := hη₀.trans_le (hz_ge γ hγ)
    have hprod : u γ * z γ = (‖z γ‖ : ℂ) := by
      simp only [u, div_mul_eq_mul_div]
      rw [div_eq_iff (Complex.ofReal_ne_zero.mpr hpos.ne'), Complex.star_def, Complex.conj_mul', sq]
    rw [hprod, Complex.ofReal_re]
  let P : G → ℝ := fun x ↦ ∏ γ ∈ Λ', (1 + (η / 2) * (u γ * γ x).re)
  have hP_nn : ∀ x : G, 0 ≤ P x := fun x ↦ Finset.prod_nonneg fun γ hγ ↦ by
    have habs : |(u γ * γ x).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans (by rw [norm_mul, hu_norm γ hγ, γ.norm_apply, mul_one])
    have hle : |(η / 2) * (u γ * γ x).re| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (by positivity)]; nlinarith [abs_le.mp habs]
    linarith [(abs_le.mp hle).1]
  have hpt_exp : ∀ x : G,
      Real.exp (∑ γ ∈ Λ', ((η / 2) * (u γ * γ x).re - η ^ 2 / 4)) ≤ P x := fun x ↦ by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun γ hγ ↦ ?_
    have habs : |(u γ * γ x).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans (by rw [norm_mul, hu_norm γ hγ, γ.norm_apply, mul_one])
    have hle : |(η / 2) * (u γ * γ x).re| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (by positivity)]; nlinarith [abs_le.mp habs]
    have hsq_le : ((η / 2) * (u γ * γ x).re) ^ 2 ≤ η ^ 2 / 4 := by
      have : (u γ * γ x).re ^ 2 ≤ 1 := by nlinarith [abs_le.mp habs]
      nlinarith
    exact (Real.exp_le_exp.mpr (by linarith)).trans (exp_sub_sq_le_one_add hle)
  let w : G → ℝ := fun x ↦ (Fintype.card G : ℝ)⁻¹ * normalizedIndicator X x
  have hw_nn : ∀ x ∈ (Finset.univ : Finset G), 0 ≤ w x := fun x _ ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (normalizedIndicator_nonneg X x)
  have hw_sum : ∑ x : G, w x = 1 := by
    rw [← Finset.mul_sum, ← div_eq_inv_mul, ← Fintype.expect_eq_sum_div_card,
      expect_normalizedIndicator_eq_one hX_ne]
  let g : G → ℝ := fun x ↦ ∑ γ ∈ Λ', ((η / 2) * (u γ * γ x).re - η ^ 2 / 4)
  have hjensen := convexOn_exp.map_sum_le hw_nn hw_sum (fun x _ ↦ Set.mem_univ (g x))
  have hlhs_j : ∑ x : G, w x • g x = ∑ γ ∈ Λ', ((η / 2) * (u γ * z γ).re - η ^ 2 / 4) := by
    have hswap : ∑ x : G, w x • g x =
        ∑ γ ∈ Λ', 𝔼 x : G, normalizedIndicator X x * ((η / 2) * (u γ * γ x).re - η ^ 2 / 4) := by
      simp only [smul_eq_mul, w, g, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [Fintype.expect_eq_sum_div_card, Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hswap]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have hexp_γ : 𝔼 x : G, normalizedIndicator X x * (u γ * γ x).re = (u γ * z γ).re := by
      have hre : (u γ * z γ).re = (u γ * 𝔼 x : G, (normalizedIndicator X x : ℂ) * γ x).re := by
        congr 2; dsimp only [z]; rw [fourierTransform_apply]
        exact Finset.expect_congr rfl fun x _ ↦ by rw [AddChar.neg_apply, neg_neg]
      rw [hre, Finset.mul_expect]; simp_rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
      rw [show ((Fintype.card G : ℂ))⁻¹ = (((Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul, Complex.re_sum]
      congr 1; exact Finset.sum_congr rfl fun x _ ↦ by
        rw [show u γ * ((normalizedIndicator X x : ℂ) * γ x) =
            (normalizedIndicator X x : ℂ) * (u γ * γ x) by ring, Complex.re_ofReal_mul]
    have hexp_sub : 𝔼 x : G, normalizedIndicator X x * ((η / 2) * (u γ * γ x).re - η ^ 2 / 4) =
        (η / 2) * (𝔼 x : G, normalizedIndicator X x * (u γ * γ x).re) -
          (η ^ 2 / 4) * (𝔼 x : G, normalizedIndicator X x) := by
      have h1 : ∀ x : G, normalizedIndicator X x * ((η / 2) * (u γ * γ x).re - η ^ 2 / 4) =
          (η / 2) * (normalizedIndicator X x * (u γ * γ x).re) -
            (η ^ 2 / 4) * normalizedIndicator X x := fun x ↦ by ring
      rw [Finset.expect_congr rfl fun x _ ↦ h1 x, Finset.expect_sub_distrib,
        ← Finset.mul_expect, ← Finset.mul_expect]
    rw [hexp_sub, hexp_γ, expect_normalizedIndicator_eq_one hX_ne, mul_one]
  have hsum_lb : η ^ 2 / 4 * (k₀ : ℝ) ≤ ∑ γ ∈ Λ', ((η / 2) * (u γ * z γ).re - η ^ 2 / 4) := by
    calc η ^ 2 / 4 * (k₀ : ℝ) = ∑ _γ ∈ Λ', η ^ 2 / 4 := by
          rw [Finset.sum_const, hΛ'card, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ γ ∈ Λ', ((η / 2) * (u γ * z γ).re - η ^ 2 / 4) :=
          Finset.sum_le_sum fun γ hγ ↦ by
            rw [huz_re γ hγ]
            linarith [mul_le_mul_of_nonneg_left (hz_ge γ hγ) (by positivity : 0 ≤ η / 2)]
  have hlower : Real.exp (η ^ 2 / 4 * (k₀ : ℝ)) ≤ expectInner (normalizedIndicator X) P := by
    have hrhs_j : ∑ x : G, w x • Real.exp (g x) =
      𝔼 x : G, normalizedIndicator X x * Real.exp (g x) := by
      rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by simp only [smul_eq_mul, w]; ring
    rw [hlhs_j, hrhs_j] at hjensen; rw [expectInner_def]
    exact (Real.exp_le_exp.mpr hsum_lb).trans (hjensen.trans (Finset.expect_le_expect fun x _ ↦
      mul_le_mul_of_nonneg_left (hpt_exp x) (normalizedIndicator_nonneg X x)))
  have hB₀_ne : B₀.toFinset.Nonempty := B₀.toFinset_nonempty hB₀.nonnegWidth
  have hδ_pos : 0 < δ :=
    div_pos (Nat.cast_pos.mpr hX_ne.card_pos) (Nat.cast_pos.mpr hB₀_ne.card_pos)
  have hδ_le : δ ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hB₀_ne.card_pos)).mpr
      (by exact_mod_cast Finset.card_le_card hX_sub)
  have hupper : expectInner (normalizedIndicator X) P ≤ 4 / δ := by
    have hpt := fun x ↦ normalizedIndicator_le_expectConv_dilate_iterExpectConv hB₀ hX_sub hX_ne
      ht₁₀ ht₁₁ (by omega : 1 ≤ 2 * k₀) x
    have hB₁_cast : (B₀.dilate (t₁ / (100 * (max B₀.rank 1 : ℝ) * ((2 * k₀ : ℕ) : ℝ)))) = B₁ := by
      dsimp [B₁]; push_cast; rfl
    have hinner_mono : expectInner (normalizedIndicator X) P ≤
        (2 / δ) * expectInner (expectConv (normalizedIndicator B₀_plus.toFinset)
          (iterExpectConv (2 * k₀) (normalizedIndicator B₁.toFinset))) P := by
      rw [expectInner_def, expectInner_def, Finset.mul_expect]
      refine Finset.expect_le_expect fun x _ ↦ ?_
      have hptx := hpt x; rw [hB₁_cast] at hptx
      calc normalizedIndicator X x * P x
          ≤ ((2 / δ) * expectConv (normalizedIndicator B₀_plus.toFinset)
              (iterExpectConv (2 * k₀) (normalizedIndicator B₁.toFinset)) x) * P x :=
            mul_le_mul_of_nonneg_right hptx (hP_nn x)
        _ = (2 / δ) * (expectConv (normalizedIndicator B₀_plus.toFinset)
              (iterExpectConv (2 * k₀) (normalizedIndicator B₁.toFinset)) x * P x) := by ring
    have hrudin := expectInner_expectConv_rudinPoly_le hB₀_plus_pos hB₁_pos (by omega : 1 ≤ #Λ')
      hΛ'diss hη₀ hη₁ hu_norm
    rw [hΛ'card] at hrudin
    calc expectInner (normalizedIndicator X) P
        ≤ (2 / δ) * expectInner (expectConv (normalizedIndicator B₀_plus.toFinset)
            (iterExpectConv (2 * k₀) (normalizedIndicator B₁.toFinset))) P := hinner_mono
      _ ≤ (2 / δ) * 2 := mul_le_mul_of_nonneg_left hrudin (by positivity)
      _ = 4 / δ := by ring
  have hk₀_gt : 16 * η⁻¹ ^ 2 * Real.log (4 / δ) < (k₀ : ℝ) := by
    have hle := Nat.le_ceil (16 * η⁻¹ ^ 2 * Real.log (4 / δ)); push_cast [k₀]; linarith
  have hlog_pos : 0 < Real.log (4 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ_pos]; linarith)
  have hexp_gt : 4 / δ < Real.exp (η ^ 2 / 4 * (k₀ : ℝ)) := by
    have h1 : Real.log (4 / δ) < η ^ 2 / 4 * (k₀ : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hk₀_gt (by positivity : 0 < η ^ 2 / 4)
      have hcancel : η ^ 2 / 4 * (16 * η⁻¹ ^ 2 * Real.log (4 / δ)) = 4 * Real.log (4 / δ) := by
        field_simp [hη₀.ne']; norm_num
      linarith
    calc 4 / δ = Real.exp (Real.log (4 / δ)) := (Real.exp_log (by positivity)).symm
      _ < Real.exp (η ^ 2 / 4 * (k₀ : ℝ)) := Real.exp_lt_exp.mpr h1
  linarith

private lemma largeSpectrum_univ_half {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G] :
    largeSpectrum (Finset.univ : Finset G) (1 / 2) = {0} := by
  classical
  ext ψ
  simp only [mem_largeSpectrum_iff, Finset.mem_singleton, Finset.card_univ]
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro h; by_contra hne
    have hft : fourierTransform (fun _ : G ↦ (1 : ℂ)) (-ψ) = 0 := by
      rw [fourierTransform_const, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (neg_ne_zero.mpr hne)]
    have hsum0 : ψ.charSum Finset.univ = 0 := by
      rw [fourierTransform_apply, Fintype.expect_eq_sum_div_card] at hft
      have hnum : ∑ x : G, (1 : ℂ) * (-ψ) (-x) = 0 :=
        (div_eq_zero_iff.mp hft).resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      rw [charSum_def]; convert hnum using 2 with x; rw [one_mul, AddChar.neg_apply, neg_neg]
    rw [hsum0, norm_zero] at h; linarith
  · rintro rfl; rw [charSum_def]
    simp only [AddChar.zero_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Complex.norm_natCast]; linarith

/-- **Finite-abelian Chang's lemma (dissociated dimension bound)**: for a nonempty subset `X` of
a finite abelian group `G` and `η ∈ (0, 1]`, any subset `Λ ⊆ largeSpectrum X η` dissociated
relative to `{0}` has cardinality strictly less than
`⌈16 * η⁻¹ ^ 2 * Real.log (4 * |G| / |X|)⌉₊ + 1`. -/
theorem chang_dissociated_card_le {G : Type*} [AddCommGroup G] [Fintype G]
    {X : Finset G} (hX : X.Nonempty) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    {Λ : Finset (AddChar G ℂ)} (hΛ_sub : Λ ⊆ largeSpectrum X η)
    (hΛ_diss : DissociatedRel {0} Λ) :
    #Λ < ⌈16 * η⁻¹ ^ 2 * Real.log (4 * (Fintype.card G : ℝ) / (#X : ℝ))⌉₊ + 1 := by
  have : Nonempty G := ⟨hX.choose⟩
  let B₀ : MultiBohr G := MultiBohr.mk ∅ (fun _ ↦ 1)
  have hB₀_reg : B₀.IsRegular := MultiBohr.IsRegular.rank_zero rfl
  have hB₀_univ : B₀.toFinset = Finset.univ := by ext x; simp [B₀]
  have hX_sub : X ⊆ B₀.toFinset := by rw [hB₀_univ]; exact Finset.subset_univ X
  have hdil_univ : ∀ c : ℝ, (B₀.dilate c).toFinset = Finset.univ := fun c ↦ by ext x; simp [B₀]
  have hratio : 4 / ((#X : ℝ) / (#B₀.toFinset : ℝ)) = 4 * (Fintype.card G : ℝ) / (#X : ℝ) := by
    rw [hB₀_univ, Finset.card_univ, div_div_eq_mul_div]
  have hspec_eq :
      largeSpectrum
        (B₀.dilate (1 / (100 * (max B₀.rank 1 : ℝ) *
          (2 * ((⌈16 * η⁻¹ ^ 2 *
            Real.log (4 / ((#X : ℝ) / (#B₀.toFinset : ℝ)))⌉₊ + 1 : ℕ) : ℝ))))).toFinset
        (1 / 2) = {0} := by
    rw [hdil_univ, largeSpectrum_univ_half]
  have hcard := card_lt_of_dissociatedRel_largeSpectrum hB₀_reg hX_sub hX hη₀ hη₁
    zero_lt_one le_rfl hΛ_sub (hspec_eq ▸ hΛ_diss)
  rwa [hratio] at hcard

/-- **Finite-abelian Chang's lemma (dissociated spanning set)**: for a nonempty subset `X` of a
finite abelian group `G` and `η ∈ (0, 1]`, there exists `Λ ⊆ largeSpectrum X η` of cardinality at
most `⌈16 * η⁻¹ ^ 2 * Real.log (4 * |G| / |X|)⌉₊` whose generated additive subgroup contains
`largeSpectrum X η`. -/
theorem exists_dissociated_span_largeSpectrum {G : Type*} [AddCommGroup G] [Fintype G]
    {X : Finset G} (hX : X.Nonempty) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) :
    ∃ Λ : Finset (AddChar G ℂ), Λ ⊆ largeSpectrum X η ∧
      #Λ ≤ ⌈16 * η⁻¹ ^ 2 * Real.log (4 * (Fintype.card G : ℝ) / (#X : ℝ))⌉₊ ∧
      ∀ γ ∈ largeSpectrum X η, γ ∈ AddSubgroup.closure (Λ : Set (AddChar G ℂ)) := by
  obtain ⟨Λ, hΛ_sub, hΛ_diss, hΛ_max⟩ := exists_maximal_dissociatedRel {0} (largeSpectrum X η)
  refine ⟨Λ, hΛ_sub, Nat.lt_succ_iff.mp (chang_dissociated_card_le hX hη₀ hη₁ hΛ_sub hΛ_diss),
    fun γ hγ ↦ ?_⟩
  obtain ⟨c, _, hsub⟩ := exists_coeff_sub_sum_mem_of_maximal_dissociatedRel hΛ_diss hΛ_max
    (Finset.mem_singleton_self 0) (fun ψ hψ ↦ by
      rw [Finset.mem_singleton] at hψ ⊢; rw [hψ, neg_zero]) hγ
  rw [sub_eq_zero.mp (Finset.mem_singleton.mp hsub)]
  exact AddSubgroup.sum_mem _ fun μ _ ↦
    AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure μ.property) (c μ)

end RudinMoment

/-! ### Fourier Stability on Regular Bohr Sets and Multi-Width Bohr Chang's Lemma -/

section ChangLemma

private lemma norm_sub_one_le_of_mem_largeSpectrum_of_isRegular {G : Type*} [AddCommGroup G]
    [Fintype G] {B : MultiBohr G} (hB : B.IsRegular) {α : ℝ} (hα : 0 < α)
    {ψ : AddChar G ℂ} (hψ : ψ ∈ largeSpectrum B.toFinset α)
    {κ : ℝ} (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1 / (100 * (max B.rank 1 : ℝ)))
    {t : G} (ht : t ∈ (B.dilate κ).toFinset) :
    ‖ψ t - 1‖ ≤ 200 * (max B.rank 1 : ℝ) * κ / α := by
  classical
  have hB_ne : B.toFinset.Nonempty := B.toFinset_nonempty hB.nonnegWidth
  have hne : Nonempty G := ⟨hB_ne.choose⟩
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hBpos : (0 : ℝ) < (#B.toFinset : ℝ) := Nat.cast_pos.mpr hB_ne.card_pos
  have hmod : ((ψ t - 1 : ℂ)) *
      fourierTransform (fun x : G ↦ (normalizedIndicator B.toFinset x : ℂ)) (-ψ) =
      fourierTransform (fun x : G ↦
          ((translateFun (normalizedIndicator B.toFinset) t x -
            normalizedIndicator B.toFinset x : ℝ) : ℂ)) (-ψ) := by
    have htr := fourierTransform_translate (fun x : G ↦ (normalizedIndicator B.toFinset x : ℂ))
      t (-ψ)
    rw [show (-ψ) (-t) = ψ t by rw [AddChar.neg_apply, neg_neg]] at htr
    have hsub : (fun x : G ↦ ((translateFun (normalizedIndicator B.toFinset) t x -
          normalizedIndicator B.toFinset x : ℝ) : ℂ)) =
        (fun x : G ↦ (normalizedIndicator B.toFinset (x - t) : ℂ)) -
        (fun x : G ↦ (normalizedIndicator B.toFinset x : ℂ)) := by ext x; simp [translateFun_apply]
    rw [hsub, fourierTransform_sub, Pi.sub_apply, htr]; ring
  have hlhs_ge : α * ‖ψ t - 1‖ ≤ ‖ψ t - 1‖ *
      ‖fourierTransform (fun x : G ↦ (normalizedIndicator B.toFinset x : ℂ)) (-ψ)‖ := by
    have hspec : α ≤
      ‖fourierTransform (fun x : G ↦ (normalizedIndicator B.toFinset x : ℂ)) (-ψ)‖ := by
      rw [norm_fourierTransform_normalizedIndicator_neg_char hB_ne]
      exact (le_div_iff₀ hBpos).mpr (mem_largeSpectrum_iff.mp hψ)
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hspec (norm_nonneg _)
  have hl1 : 𝔼 x : G,
      |translateFun (normalizedIndicator B.toFinset) t x - normalizedIndicator B.toFinset x| ≤
      200 * (max B.rank 1 : ℝ) * κ := by
    have hsum_abs : ∑ x : G,
        |translateFun (normalizedIndicator B.toFinset) t x - normalizedIndicator B.toFinset x| =
        ((#((t +ᵥ B.toFinset) \ B.toFinset) : ℝ) + (#(B.toFinset \ (t +ᵥ B.toFinset)) : ℝ)) *
          ((Fintype.card G : ℝ) / (#B.toFinset : ℝ)) := by
      have hterm : ∀ x : G,
          |translateFun (normalizedIndicator B.toFinset) t x - normalizedIndicator B.toFinset x| =
          (if x ∈ (t +ᵥ B.toFinset) \ B.toFinset then (Fintype.card G : ℝ) / (#B.toFinset : ℝ)
            else 0) +
          (if x ∈ B.toFinset \ (t +ᵥ B.toFinset) then (Fintype.card G : ℝ) / (#B.toFinset : ℝ)
            else 0) := fun x ↦ by
        rw [translateFun_apply]
        have hv : x - t ∈ B.toFinset ↔ x ∈ t +ᵥ B.toFinset := by
          rw [Finset.mem_vadd_finset]
          exact ⟨fun hx ↦ ⟨x - t, hx, by simp [vadd_eq_add]⟩,
            fun ⟨a, ha, ha_eq⟩ ↦ by simpa [← ha_eq, vadd_eq_add] using ha⟩
        have hnn : (0 : ℝ) ≤ (Fintype.card G : ℝ) / (#B.toFinset : ℝ) := by positivity
        by_cases hxt : x - t ∈ B.toFinset <;> by_cases hx : x ∈ B.toFinset
        · rw [normalizedIndicator_eq_of_mem hxt, normalizedIndicator_eq_of_mem hx]
          simp [hx, hv.mp hxt]
        · rw [normalizedIndicator_eq_of_mem hxt, normalizedIndicator_eq_zero_of_notMem hx]
          simp [hx, hv.mp hxt, abs_of_nonneg hnn]
        · have htv : x ∉ t +ᵥ B.toFinset := fun hmem ↦ hxt (hv.mpr hmem)
          rw [normalizedIndicator_eq_zero_of_notMem hxt, normalizedIndicator_eq_of_mem hx]
          simp [hx, htv, abs_of_nonneg hnn]
        · have htv : x ∉ t +ᵥ B.toFinset := fun hmem ↦ hxt (hv.mpr hmem)
          rw [normalizedIndicator_eq_zero_of_notMem hxt, normalizedIndicator_eq_zero_of_notMem hx]
          simp [hx, htv]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul]; ring
    rw [Fintype.expect_eq_sum_div_card, hsum_abs]
    have hs1 := hB.card_vadd_sdiff_le hκ₀ hκ₁ ht
    have hs2 := hB.card_sdiff_vadd_le hκ₀ hκ₁ ht
    have hdiv : ((#((t +ᵥ B.toFinset) \ B.toFinset) : ℝ) +
        (#(B.toFinset \ (t +ᵥ B.toFinset)) : ℝ)) *
        ((Fintype.card G : ℝ) / (#B.toFinset : ℝ)) / (Fintype.card G : ℝ) =
        ((#((t +ᵥ B.toFinset) \ B.toFinset) : ℝ) +
          (#(B.toFinset \ (t +ᵥ B.toFinset)) : ℝ)) / (#B.toFinset : ℝ) := by
      field_simp [hGpos.ne', hBpos.ne']
    rw [hdiv, div_le_iff₀ hBpos]; linarith
  have hnorm_prod : ‖ψ t - 1‖ *
      ‖fourierTransform (fun x : G ↦ (normalizedIndicator B.toFinset x : ℂ)) (-ψ)‖ ≤
      200 * (max B.rank 1 : ℝ) * κ := by
    rw [← norm_mul, hmod]
    have hle := norm_fourierTransform_le_expect_norm (fun x : G ↦
      ((translateFun (normalizedIndicator B.toFinset) t x -
        normalizedIndicator B.toFinset x : ℝ) : ℂ)) (-ψ)
    have hnorm_eq :
        𝔼 x : G, ‖((translateFun (normalizedIndicator B.toFinset) t x -
          normalizedIndicator B.toFinset x : ℝ) : ℂ)‖ =
        𝔼 x : G, |translateFun (normalizedIndicator B.toFinset) t x -
          normalizedIndicator B.toFinset x| :=
      Finset.expect_congr rfl fun x _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq] at hle; exact hle.trans hl1
  exact (le_div_iff₀' hα).mpr (hlhs_ge.trans hnorm_prod)

private lemma multiBohr_chang_card_bound {G : Type*} [AddCommGroup G] [Fintype G]
    {B₀ B''' : MultiBohr G} (hB₀ : B₀.PosWidth) (hB''' : B'''.PosWidth)
    (hfreq_sub : B₀.freq ⊆ B'''.freq) {k₀ : ℕ} (hk₀_pos : 0 < k₀)
    (hsdiff_card : #(B'''.freq \ B₀.freq) ≤ k₀) {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hw_B₀ : ∀ ψ ∈ B₀.freq, (θ / (320000 * ((max B₀.rank 1 : ℕ) : ℝ) ^ 2 *
      (2 * k₀ : ℝ))) * min (B₀.width ψ) 2 ≤ B'''.width ψ)
    (hw_sdiff : ∀ ψ ∈ B'''.freq \ B₀.freq, θ / (4 * k₀ : ℝ) ≤ B'''.width ψ) :
    Real.exp (-4 * (B₀.rank + k₀ : ℝ) *
        Real.log (16000 * ((B₀.rank + 1 : ℝ) * (k₀ : ℝ) / θ))) *
      (#B₀.toFinset : ℝ) ≤ (#B'''.toFinset : ℝ) := by
  let D : ℕ := max B₀.rank 1
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hk₀_ge1 : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀_pos
  let B₀_cap : MultiBohr G := ⟨B₀.freq, fun ψ ↦ min (B₀.width ψ) 2⟩
  have hB₀_cap_eq : B₀_cap.toFinset = B₀.toFinset := by
    ext x; simp only [MultiBohr.mem_toFinset_iff, B₀_cap]
    refine forall₂_congr fun ψ _ ↦ ?_
    have h2 : ‖ψ x - 1‖ ≤ 2 := (norm_sub_le _ _).trans_eq (by rw [ψ.norm_apply, norm_one]; norm_num)
    exact ⟨fun h ↦ h.trans (min_le_left _ _), fun h ↦ le_min h h2⟩
  have hB₀_cap_pos : B₀_cap.PosWidth := fun ψ hψ ↦ lt_min (hB₀ ψ hψ) zero_lt_two
  have hcov := MultiBohr.card_toFinset_le_prod_mul_card_toFinset (B₁ := B₀_cap) (B₂ := B''')
    hfreq_sub hB₀_cap_pos hB'''
  rw [hB₀_cap_eq] at hcov
  let Q : ℝ := (B₀.rank + 1 : ℝ) * (k₀ : ℝ) / θ
  have hQ_ge1 : 1 ≤ Q := by
    dsimp [Q]; rw [one_le_div hθ₀]
    have hB1 : (1 : ℝ) ≤ (B₀.rank + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) B₀.rank]
    nlinarith
  have hD_le : (D : ℝ) ≤ (B₀.rank + 1 : ℝ) := by
    exact_mod_cast max_le (Nat.le_succ B₀.rank) (Nat.le_add_left 1 B₀.rank)
  have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_iff]; norm_num
  let M : ℕ := ⌈1920000 * Q ^ 2⌉₊
  have hM_ge192 : 1920000 * Q ^ 2 ≤ (M : ℝ) := Nat.le_ceil _
  have hM_pos : 0 < M := Nat.ceil_pos.mpr (by positivity)
  have hprod1 : (∏ ψ ∈ B₀.freq,
      (max 1 ⌈2 * Real.sqrt 2 * B₀_cap.width ψ / B'''.width ψ⌉₊) ^ 2) ≤ M ^ (2 * B₀.rank) := by
    have hterm : ∀ ψ ∈ B₀.freq,
        (max 1 ⌈2 * Real.sqrt 2 * B₀_cap.width ψ / B'''.width ψ⌉₊) ^ 2 ≤ M ^ 2 := fun ψ hψ ↦ by
      refine Nat.pow_le_pow_left (max_le hM_pos (Nat.ceil_le.mpr ?_)) 2
      have hwψ_pos : 0 < B'''.width ψ := hB''' ψ (hfreq_sub hψ)
      have hratio : B₀_cap.width ψ / B'''.width ψ ≤ 320000 * (D : ℝ) ^ 2 * (2 * k₀ : ℝ) / θ := by
        have hw := hw_B₀ ψ hψ
        change (θ / (320000 * (D : ℝ) ^ 2 * (2 * k₀ : ℝ))) * B₀_cap.width ψ ≤ B'''.width ψ at hw
        rw [div_le_div_iff₀ hwψ_pos hθ₀]
        have hmul := mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ 320000 * (D : ℝ) ^ 2 *
          (2 * k₀ : ℝ))
        have hsimp : θ / (320000 * (D : ℝ) ^ 2 * (2 * k₀ : ℝ)) * B₀_cap.width ψ *
            (320000 * (D : ℝ) ^ 2 * (2 * k₀ : ℝ)) = θ * B₀_cap.width ψ := by
          field_simp [hD_pos.ne', hk₀_pos.ne']
        linarith
      have hDQ : (D : ℝ) ^ 2 * (2 * k₀ : ℝ) / θ ≤ 2 * Q ^ 2 := by
        have h1 : (D : ℝ) ^ 2 ≤ (B₀.rank + 1 : ℝ) ^ 2 := pow_le_pow_left₀ hD_pos.le hD_le 2
        have h2 : (k₀ : ℝ) / θ ≤ (k₀ : ℝ) ^ 2 / θ ^ 2 :=
          div_le_div₀ (by positivity) (by nlinarith) (sq_pos_of_pos hθ₀) (by nlinarith)
        calc (D : ℝ) ^ 2 * (2 * k₀ : ℝ) / θ = 2 * ((D : ℝ) ^ 2 * ((k₀ : ℝ) / θ)) := by ring
          _ ≤ 2 * ((B₀.rank + 1 : ℝ) ^ 2 * ((k₀ : ℝ) ^ 2 / θ ^ 2)) := by gcongr
          _ = 2 * Q ^ 2 := by dsimp [Q]; ring
      have hbd : 2 * Real.sqrt 2 * B₀_cap.width ψ / B'''.width ψ ≤ 1920000 * Q ^ 2 := by
        calc 2 * Real.sqrt 2 * B₀_cap.width ψ / B'''.width ψ
            = 2 * Real.sqrt 2 * (B₀_cap.width ψ / B'''.width ψ) := by ring
          _ ≤ 2 * (3 / 2 : ℝ) * (320000 * (D : ℝ) ^ 2 * (2 * k₀ : ℝ) / θ) := by
              gcongr; exact div_nonneg (hB₀_cap_pos ψ hψ).le hwψ_pos.le
          _ = 960000 * ((D : ℝ) ^ 2 * (2 * k₀ : ℝ) / θ) := by ring
          _ ≤ 960000 * (2 * Q ^ 2) := by gcongr
          _ = 1920000 * Q ^ 2 := by ring
      exact hbd.trans hM_ge192
    calc _ ≤ ∏ _ψ ∈ B₀.freq, M ^ 2 := Finset.prod_le_prod hterm
      _ = M ^ (2 * B₀.rank) := by rw [Finset.prod_const, ← pow_mul]; rfl
  have hprod2 : (∏ ψ ∈ B'''.freq \ B₀.freq,
      (max 1 ⌈4 * Real.sqrt 2 / B'''.width ψ⌉₊) ^ 2) ≤ M ^ (2 * k₀) := by
    have hterm : ∀ ψ ∈ B'''.freq \ B₀.freq,
        (max 1 ⌈4 * Real.sqrt 2 / B'''.width ψ⌉₊) ^ 2 ≤ M ^ 2 := fun ψ hψ ↦ by
      refine Nat.pow_le_pow_left (max_le hM_pos (Nat.ceil_le.mpr ?_)) 2
      have hwψ_pos : 0 < B'''.width ψ := hB''' ψ (Finset.sdiff_subset hψ)
      have h1w : 1 / B'''.width ψ ≤ 4 * (k₀ : ℝ) / θ := by
        have hw := hw_sdiff ψ hψ; rw [div_le_div_iff₀ hwψ_pos hθ₀]
        have hmul := mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ 4 * (k₀ : ℝ))
        have hsimp : θ / (4 * (k₀ : ℝ)) * (4 * (k₀ : ℝ)) = θ := by field_simp [hk₀_pos.ne']
        linarith
      have hkQ : (k₀ : ℝ) / θ ≤ Q ^ 2 := by
        have hB1 : (1 : ℝ) ≤ (B₀.rank + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) B₀.rank]
        calc (k₀ : ℝ) / θ ≤ (k₀ : ℝ) ^ 2 / θ ^ 2 :=
              div_le_div₀ (by positivity) (by nlinarith) (sq_pos_of_pos hθ₀) (by nlinarith)
          _ ≤ (B₀.rank + 1 : ℝ) ^ 2 * ((k₀ : ℝ) ^ 2 / θ ^ 2) :=
              le_mul_of_one_le_left (by positivity) (one_le_pow₀ hB1)
          _ = Q ^ 2 := by dsimp [Q]; ring
      have hbd : 4 * Real.sqrt 2 / B'''.width ψ ≤ 24 * Q ^ 2 := by
        calc 4 * Real.sqrt 2 / B'''.width ψ = 4 * Real.sqrt 2 * (1 / B'''.width ψ) := by ring
          _ ≤ 4 * (3 / 2 : ℝ) * (4 * (k₀ : ℝ) / θ) := by gcongr
          _ = 24 * ((k₀ : ℝ) / θ) := by ring
          _ ≤ 24 * Q ^ 2 := by gcongr
      exact hbd.trans (le_trans (by nlinarith [sq_nonneg Q]) hM_ge192)
    calc _ ≤ ∏ _ψ ∈ B'''.freq \ B₀.freq, M ^ 2 := Finset.prod_le_prod hterm
      _ = (M ^ 2) ^ #(B'''.freq \ B₀.freq) := Finset.prod_const _
      _ ≤ (M ^ 2) ^ k₀ := Nat.pow_le_pow_right (pow_pos hM_pos 2) hsdiff_card
      _ = M ^ (2 * k₀) := by rw [← pow_mul]
  have hcovR : (#B₀.toFinset : ℝ) ≤ (M : ℝ) ^ (2 * (B₀.rank + k₀)) * (#B'''.toFinset : ℝ) := by
    exact_mod_cast hcov.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul hprod1 hprod2)).trans_eq
      (by rw [← pow_add, ← mul_add]))
  have hM_le_exp : (M : ℝ) ^ (2 * (B₀.rank + k₀)) ≤
      Real.exp (4 * (B₀.rank + k₀ : ℝ) * Real.log (16000 * Q)) := by
    have hceil_lt : (M : ℝ) < 1920000 * Q ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hQ2_ge1 : (1 : ℝ) ≤ Q ^ 2 := one_le_pow₀ hQ_ge1
    have hM_le_sq : (M : ℝ) ≤ (16000 * Q) ^ 2 := by nlinarith
    have hpow_le := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le_sq (2 * (B₀.rank + k₀))
    have hpow_eq :
        ((16000 * Q) ^ 2) ^ (2 * (B₀.rank + k₀)) = (16000 * Q) ^ (4 * (B₀.rank + k₀)) := by
      rw [← pow_mul]; ring_nf
    have hexp_eq : (16000 * Q) ^ (4 * (B₀.rank + k₀)) =
        Real.exp (4 * (B₀.rank + k₀ : ℝ) * Real.log (16000 * Q)) := by
      conv_lhs => rw [← Real.exp_log (by positivity : 0 < 16000 * Q)]
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    exact hpow_le.trans_eq (hpow_eq.trans hexp_eq)
  calc Real.exp (-4 * (B₀.rank + k₀ : ℝ) * Real.log (16000 * Q)) * (#B₀.toFinset : ℝ)
      ≤ Real.exp (-4 * (B₀.rank + k₀ : ℝ) * Real.log (16000 * Q)) *
          (Real.exp (4 * (B₀.rank + k₀ : ℝ) * Real.log (16000 * Q)) * (#B'''.toFinset : ℝ)) := by
        gcongr; exact hcovR.trans (mul_le_mul_of_nonneg_right hM_le_exp (Nat.cast_nonneg _))
    _ = (#B'''.toFinset : ℝ) := by
        rw [← mul_assoc, ← Real.exp_add, show -4 * (B₀.rank + k₀ : ℝ) * Real.log (16000 * Q) +
          4 * (B₀.rank + k₀ : ℝ) * Real.log (16000 * Q) = 0 by ring, Real.exp_zero, one_mul]

/-- **Multi-width Bohr-set spectral Chang's lemma**: given a regular `MultiBohr` set `B₀` of rank
`d` and a nonempty subset `X ⊆ B₀.toFinset` of relative density `δ = #X / #B₀.toFinset`, for any
`η, θ ∈ (0, 1]` with `k₀ = ⌈16 * η⁻¹ ^ 2 * Real.log (4 / δ)⌉₊ + 1`, there exists a regular
`MultiBohr` set `B'''` with `B₀.freq ⊆ B'''.freq`, `B'''.rank ≤ d + k₀`,
`B'''.toFinset ⊆ B₀.toFinset`, width contraction `∀ ψ ∈ B₀.freq, B'''.width ψ ≤ B₀.width ψ`,
density `#B'''.toFinset ≥ exp (-4 * (d + k₀) * log (16000 * ((d + 1) * k₀ / θ))) * #B₀.toFinset`,
and `‖γ t - 1‖ ≤ θ` for every `γ ∈ largeSpectrum X η` and `t ∈ B'''.toFinset`. -/
theorem multiBohr_spectral_chang {G : Type*} [AddCommGroup G] [Fintype G]
    (B₀ : MultiBohr G) (hB₀ : B₀.IsRegular)
    (X : Finset G) (hX_sub : X ⊆ B₀.toFinset) (hX_ne : X.Nonempty)
    {η θ : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) :
    let δ : ℝ := (#X : ℝ) / (#B₀.toFinset : ℝ)
    let k₀ : ℕ := ⌈16 * η⁻¹ ^ 2 * Real.log (4 / δ)⌉₊ + 1
    ∃ B''' : MultiBohr G,
      B'''.IsRegular ∧
      B₀.freq ⊆ B'''.freq ∧
      B'''.rank ≤ B₀.rank + k₀ ∧
      B'''.toFinset ⊆ B₀.toFinset ∧
      (∀ ψ ∈ B₀.freq, B'''.width ψ ≤ B₀.width ψ) ∧
      Real.exp (-4 * (B₀.rank + k₀ : ℝ) *
          Real.log (16000 * ((B₀.rank + 1 : ℝ) * (k₀ : ℝ) / θ))) *
        (#B₀.toFinset : ℝ) ≤ (#B'''.toFinset : ℝ) ∧
      ∀ γ ∈ largeSpectrum X η, ∀ t ∈ B'''.toFinset, ‖γ t - 1‖ ≤ θ := by
  classical
  intro δ k₀
  let D : ℕ := max B₀.rank 1
  have hk₀_pos : 0 < k₀ := Nat.succ_pos _
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast le_max_right B₀.rank 1
  let r : ℕ := 2 * k₀
  have hr_pos : 0 < r := by positivity
  let c₁ : ℝ := 1 / (100 * (D : ℝ) * (r : ℝ))
  obtain ⟨t₁, ht₁, hB₁_reg_step⟩ :=
    MultiBohr.exists_regular_dilate_between (hB₀.posWidth.dilate (by positivity : 0 < c₁))
  let B₁ : MultiBohr G := B₀.dilate (t₁ / (100 * (D : ℝ) * (r : ℝ)))
  have hB₁_eq : (B₀.dilate c₁).dilate t₁ = B₁ := by
    rw [MultiBohr.dilate_dilate]; congr 1; dsimp [c₁]; ring
  have hB₁_reg : B₁.IsRegular := hB₁_eq ▸ hB₁_reg_step
  have ht₁₀ : 0 < t₁ := by linarith [ht₁.1]
  have ht₁₁ : t₁ ≤ 1 := ht₁.2
  have ht₁_half : 1 / 2 ≤ t₁ := ht₁.1
  let S : Finset (AddChar G ℂ) := largeSpectrum B₁.toFinset (1 / 2)
  obtain ⟨Λ, hΛ_sub, hΛ_diss, hΛ_max⟩ := exists_maximal_dissociatedRel S (largeSpectrum X η)
  have hΛ_card_lt : #Λ < k₀ := by
    have hS_eq : B₁ = B₀.dilate (t₁ / (100 * (max B₀.rank 1 : ℝ) * (2 * (k₀ : ℝ)))) := by
      dsimp [B₁, D, r]; push_cast; rfl
    have hΛ_diss' : DissociatedRel
        (largeSpectrum (B₀.dilate (t₁ / (100 * (max B₀.rank 1 : ℝ) * (2 * (k₀ : ℝ))))).toFinset
          (1 / 2)) Λ := by
      simpa [S, ← hS_eq] using hΛ_diss
    exact card_lt_of_dissociatedRel_largeSpectrum hB₀ hX_sub hX_ne hη₀ hη₁ ht₁₀ ht₁₁ hΛ_sub
      hΛ_diss'
  let Γ' : Finset (AddChar G ℂ) := B₀.freq ∪ Λ
  let κ : ℝ := θ / (800 * (D : ℝ))
  have hκ_pos : 0 < κ := by positivity
  let w' : AddChar G ℂ → ℝ := fun ψ ↦
    if ψ ∈ B₀.freq then min (κ * B₁.width ψ) (θ / (2 * k₀ : ℝ)) else θ / (2 * k₀ : ℝ)
  have hw'_pos : ∀ ψ ∈ Γ', 0 < w' ψ := fun ψ _ ↦ by
    dsimp [w']; split_ifs with hψ
    · exact lt_min (mul_pos hκ_pos (hB₁_reg.posWidth ψ hψ)) (by positivity)
    · positivity
  obtain ⟨t''', ht''', hB'''_reg⟩ := exists_regular_multiBohr_between Γ' hw'_pos
  let B''' : MultiBohr G := MultiBohr.mk Γ' (fun ψ ↦ t''' * w' ψ)
  have ht'''_half : 1 / 2 ≤ t''' := ht'''.1
  have ht'''_le1 : t''' ≤ 1 := ht'''.2
  have hscale_le1 : κ * (t₁ / (100 * (D : ℝ) * (r : ℝ))) ≤ 1 := by
    have hκ_le1 : κ ≤ 1 := by dsimp [κ]; rw [div_le_one (by positivity)]; linarith
    have hfac_le1 : t₁ / (100 * (D : ℝ) * (r : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
      nlinarith
    exact (mul_le_mul hκ_le1 hfac_le1 (by positivity) zero_le_one).trans_eq (one_mul 1)
  have hw_le_dil : ∀ ψ ∈ B₀.freq, B'''.width ψ ≤ κ * B₁.width ψ := fun ψ hψB₀ ↦ by
    dsimp [B''', w']; rw [ite_eq_left_iff.mpr fun h ↦ absurd hψB₀ h]
    calc t''' * min (κ * B₁.width ψ) (θ / (2 * k₀ : ℝ))
        ≤ 1 * min (κ * B₁.width ψ) (θ / (2 * k₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right ht'''_le1
            (le_min (mul_nonneg hκ_pos.le (hB₁_reg.nonnegWidth ψ hψB₀)) (by positivity))
      _ ≤ κ * B₁.width ψ := by rw [one_mul]; exact min_le_left _ _
  have hw_le_B₀ : ∀ ψ ∈ B₀.freq, B'''.width ψ ≤ B₀.width ψ := fun ψ hψB₀ ↦ by
    calc B'''.width ψ ≤ κ * B₁.width ψ := hw_le_dil ψ hψB₀
      _ = (κ * (t₁ / (100 * (D : ℝ) * (r : ℝ)))) * B₀.width ψ := by dsimp [B₁]; ring
      _ ≤ 1 * B₀.width ψ := mul_le_mul_of_nonneg_right hscale_le1 (hB₀.nonnegWidth ψ hψB₀)
      _ = B₀.width ψ := one_mul _
  have hB'''_sub_dil : B'''.toFinset ⊆ (B₁.dilate κ).toFinset := fun t ht ↦
    MultiBohr.mem_toFinset_iff.mpr fun ψ hψ ↦
      (MultiBohr.mem_toFinset_iff.mp ht ψ (Finset.mem_union_left Λ hψ)).trans (hw_le_dil ψ hψ)
  have hB'''_sub_B₀ : B'''.toFinset ⊆ B₀.toFinset := hB'''_sub_dil.trans (by
    rw [B₀.dilate_dilate]
    simpa [MultiBohr.dilate_one] using B₀.dilate_toFinset_mono hB₀.nonnegWidth hscale_le1)
  have hfreq_sub : B₀.freq ⊆ B'''.freq := Finset.subset_union_left
  have hrank_le : B'''.rank ≤ B₀.rank + k₀ :=
    (Finset.card_union_le B₀.freq Λ).trans (Nat.add_le_add_left hΛ_card_lt.le _)
  have hw_B₀ : ∀ ψ ∈ B₀.freq,
      (θ / (320000 * (D : ℝ) ^ 2 * (2 * k₀ : ℝ))) * min (B₀.width ψ) 2 ≤ B'''.width ψ := by
    intro ψ hψ; dsimp [B''', w']; rw [ite_eq_left_iff.mpr fun h ↦ absurd hψ h]
    have hleft_ge : (θ / (320000 * (D : ℝ) ^ 2 * (2 * k₀ : ℝ))) * min (B₀.width ψ) 2 ≤
        t''' * (κ * B₁.width ψ) := by
      have hB₁_w : B₁.width ψ = (t₁ / (100 * (D : ℝ) * (2 * k₀ : ℝ))) * B₀.width ψ := by
        dsimp [B₁, r]; push_cast; rfl
      have hcoeff : θ / (320000 * (D : ℝ) ^ 2 * (2 * k₀ : ℝ)) ≤
          t''' * (κ * (t₁ / (100 * (D : ℝ) * (2 * k₀ : ℝ)))) := by
        rw [show θ / (320000 * (D : ℝ) ^ 2 * (2 * k₀ : ℝ)) =
            (1 / 2 : ℝ) * (κ * ((1 / 2 : ℝ) / (100 * (D : ℝ) * (2 * k₀ : ℝ)))) by
          dsimp [κ]; field_simp [hD_pos.ne', hk₀_pos.ne']; norm_num]
        exact mul_le_mul ht'''_half (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right ht₁_half (by positivity)) hκ_pos.le)
          (by positivity) (by positivity)
      calc _ ≤ (θ / (320000 * (D : ℝ) ^ 2 * (2 * k₀ : ℝ))) * B₀.width ψ :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ ≤ t''' * (κ * (t₁ / (100 * (D : ℝ) * (2 * k₀ : ℝ)))) * B₀.width ψ :=
            mul_le_mul_of_nonneg_right hcoeff (hB₀.nonnegWidth ψ hψ)
        _ = t''' * (κ * B₁.width ψ) := by rw [hB₁_w]; ring
    have hright_ge : (θ / (320000 * (D : ℝ) ^ 2 * (2 * k₀ : ℝ))) * min (B₀.width ψ) 2 ≤
        t''' * (θ / (2 * k₀ : ℝ)) := by
      have h1 : (θ / (320000 * (D : ℝ) ^ 2 * (2 * k₀ : ℝ))) * 2 ≤
        (1 / 2 : ℝ) * (θ / (2 * k₀ : ℝ)) := by
        rw [show (θ / (320000 * (D : ℝ) ^ 2 * (2 * k₀ : ℝ))) * 2 =
            θ / (160000 * (D : ℝ) ^ 2 * (2 * k₀ : ℝ)) by
              field_simp [hD_pos.ne', hk₀_pos.ne']; ring,
          show (1 / 2 : ℝ) * (θ / (2 * k₀ : ℝ)) = θ / (2 * (2 * k₀ : ℝ)) by ring]
        exact div_le_div_of_nonneg_left hθ₀.le (by positivity)
          (mul_le_mul_of_nonneg_right (by nlinarith [hD_ge1]) (by positivity))
      exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans
        (h1.trans (mul_le_mul_of_nonneg_right ht'''_half (by positivity)))
    rw [mul_min_of_nonneg _ _ (le_trans (by norm_num) ht'''_half)]
    exact le_min hleft_ge hright_ge
  have hw_sdiff : ∀ ψ ∈ B'''.freq \ B₀.freq, θ / (4 * k₀ : ℝ) ≤ B'''.width ψ := fun ψ hψ ↦ by
    dsimp [B''', w']
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_sdiff.mp hψ).2]
    have h1 := mul_le_mul_of_nonneg_right ht'''_half (by positivity : 0 ≤ θ / (2 * k₀ : ℝ))
    linarith [show (1 / 2 : ℝ) * (θ / (2 * k₀ : ℝ)) = θ / (4 * k₀ : ℝ) by ring]
  have hw_ub : ∀ ψ ∈ B'''.freq, B'''.width ψ ≤ θ / (2 * k₀ : ℝ) := fun ψ _ ↦ by
    have hw'_nn : 0 ≤ w' ψ := by
      dsimp [w']; split_ifs with hψ
      · exact le_min (mul_nonneg hκ_pos.le (hB₁_reg.nonnegWidth ψ hψ)) (by positivity)
      · positivity
    have hw'_le : w' ψ ≤ θ / (2 * k₀ : ℝ) := by
      dsimp [w']; split_ifs <;> [exact min_le_right _ _; exact le_rfl]
    calc B'''.width ψ = t''' * w' ψ := rfl
      _ ≤ 1 * w' ψ := mul_le_mul_of_nonneg_right ht'''_le1 hw'_nn
      _ ≤ θ / (2 * k₀ : ℝ) := by linarith
  have hsdiff_card : #(B'''.freq \ B₀.freq) ≤ k₀ :=
    (Finset.card_le_card fun ψ hψ ↦ (Finset.mem_union.mp (Finset.mem_sdiff.mp hψ).1).resolve_left
      (Finset.mem_sdiff.mp hψ).2).trans hΛ_card_lt.le
  refine ⟨B''', hB'''_reg, hfreq_sub, hrank_le, hB'''_sub_B₀, hw_le_B₀,
    multiBohr_chang_card_bound hB₀.posWidth hB'''_reg.posWidth hfreq_sub hk₀_pos hsdiff_card
      hθ₀ hθ₁ hw_B₀ hw_sdiff, ?_⟩
  intro γ hγ t ht
  obtain ⟨c, hc, hψS⟩ := exists_coeff_sub_sum_mem_of_maximal_dissociatedRel
    hΛ_diss hΛ_max (zero_mem_largeSpectrum (by norm_num))
    (fun ψ hψ ↦ neg_mem_largeSpectrum_iff.mpr hψ) hγ
  let ψ : AddChar G ℂ := γ - ∑ μ : Λ, c μ • μ.val
  have hγ_eq : γ = ψ + ∑ μ : Λ, c μ • μ.val := by dsimp [ψ]; abel
  have hB₁_rank : (max B₁.rank 1 : ℝ) = (D : ℝ) := by
    rw [B₀.dilate_rank]; dsimp [D]; push_cast; rfl
  have hκ_le : κ ≤ 1 / (100 * (max B₁.rank 1 : ℝ)) := by
    rw [hB₁_rank]; dsimp [κ]
    exact (div_le_div_of_nonneg_right hθ₁ (by positivity)).trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith))
  have hψ_bd : ‖ψ t - 1‖ ≤ θ / 2 := by
    have hnorm := norm_sub_one_le_of_mem_largeSpectrum_of_isRegular hB₁_reg
      (by norm_num : (0 : ℝ) < 1 / 2) hψS hκ_pos.le hκ_le (hB'''_sub_dil ht)
    rw [hB₁_rank] at hnorm
    exact hnorm.trans_eq (by dsimp [κ]; field_simp [hD_pos.ne']; norm_num)
  have hΛ_bd : ‖(∑ μ : Λ, c μ • μ.val) t - 1‖ ≤ θ / 2 := by
    have hsum := norm_sum_zsmul_sub_one_le Finset.univ (fun μ : Λ ↦ μ.val) c (fun μ _ ↦ hc μ) t
    have hterm : ∀ μ : Λ, ‖μ.val t - 1‖ ≤ θ / (2 * k₀ : ℝ) := fun μ ↦
      ((MultiBohr.mem_toFinset_iff.mp ht) μ.val (Finset.mem_union_right B₀.freq μ.property)).trans
        (hw_ub μ.val (Finset.mem_union_right B₀.freq μ.property))
    calc ‖(∑ μ : Λ, c μ • μ.val) t - 1‖ ≤ ∑ _μ : Λ, (θ / (2 * k₀ : ℝ)) :=
          hsum.trans (Finset.sum_le_sum fun μ _ ↦ hterm μ)
      _ = (#Λ : ℝ) * (θ / (2 * k₀ : ℝ)) := by simp
      _ ≤ (k₀ : ℝ) * (θ / (2 * k₀ : ℝ)) := by
          have : (#Λ : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hΛ_card_lt.le
          gcongr
      _ = θ / 2 := by field_simp [hk₀_pos.ne']
  rw [hγ_eq, AddChar.add_apply]
  have hsplit : ψ t * (∑ μ : Λ, c μ • μ.val) t - 1 =
      ψ t * ((∑ μ : Λ, c μ • μ.val) t - 1) + (ψ t - 1) := by ring
  rw [hsplit]
  calc _ ≤ ‖ψ t * ((∑ μ : Λ, c μ • μ.val) t - 1)‖ + ‖ψ t - 1‖ := norm_add_le _ _
    _ = ‖(∑ μ : Λ, c μ • μ.val) t - 1‖ + ‖ψ t - 1‖ := by rw [norm_mul, ψ.norm_apply t, one_mul]
    _ ≤ θ / 2 + θ / 2 := add_le_add hΛ_bd hψ_bd
    _ = θ := by ring

end ChangLemma

/-! ### Non-Vacuity Witness on `ZMod 4` -/

section Witness

private def zmod4CharS : AddChar (ZMod 4) ℂ where
  toFun x := Complex.I ^ x.val
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    rw [ZMod.val_add]
    have hdiv : (a.val + b.val) % 4 + 4 * ((a.val + b.val) / 4) = a.val + b.val := by omega
    have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
      calc (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = 1 := by simp [Complex.I_sq]
    calc (Complex.I : ℂ) ^ ((a.val + b.val) % 4)
        = Complex.I ^ ((a.val + b.val) % 4) * ((Complex.I ^ 4) ^ ((a.val + b.val) / 4)) := by
            rw [hI4, one_pow, mul_one]
      _ = Complex.I ^ (a.val + b.val) := by rw [← pow_mul, ← pow_add, hdiv]
      _ = Complex.I ^ a.val * Complex.I ^ b.val := pow_add _ _ _

private lemma zmod4CharS_eval :
    zmod4CharS 0 = 1 ∧ zmod4CharS 1 = Complex.I ∧
      zmod4CharS 2 = -1 ∧ zmod4CharS 3 = -Complex.I := by
  refine ⟨by simp [zmod4CharS], ?_, ?_, ?_⟩
  · change Complex.I ^ (1 : ZMod 4).val = Complex.I
    rw [show (1 : ZMod 4).val = 1 by decide, pow_one]
  · change Complex.I ^ (2 : ZMod 4).val = -1
    rw [show (2 : ZMod 4).val = 2 by decide, Complex.I_sq]
  · change Complex.I ^ (3 : ZMod 4).val = -Complex.I
    rw [show (3 : ZMod 4).val = 3 by decide, show (3 : ℕ) = 2 + 1 by rfl, pow_add, Complex.I_sq]
    ring

private lemma norm_zmod4CharS_sub_one (x : ZMod 4) :
    (x = 0 → ‖zmod4CharS x - 1‖ = 0) ∧ (x = 1 → ‖zmod4CharS x - 1‖ = Real.sqrt 2) ∧
    (x = 2 → ‖zmod4CharS x - 1‖ = 2) ∧ (x = 3 → ‖zmod4CharS x - 1‖ = Real.sqrt 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl; simp [zmod4CharS_eval.1]
  · rintro rfl; rw [zmod4CharS_eval.2.1, Complex.norm_def, Complex.normSq_apply]; norm_num
  · rintro rfl; rw [zmod4CharS_eval.2.2.1]; norm_num
  · rintro rfl; rw [zmod4CharS_eval.2.2.2, Complex.norm_def, Complex.normSq_apply]; norm_num

/-- Non-vacuity witness on `ZMod 4`: separates `DissociatedRel {0}` on `{zmod4CharS}` versus
`{zmod4CharS, -zmod4CharS}`, exhibits a regular rank-one multi-width Bohr set `B₀` containing
`X = {0, 1}` with nontrivial `γ ∈ largeSpectrum X (1 / 2)`, and instantiates
`PaperLib.AddChar.multiBohr_spectral_chang`. -/
private theorem exists_spectral_chang_witness_zmod_four :
    ∃ (B₀ : MultiBohr (ZMod 4)) (X : Finset (ZMod 4)) (γ : AddChar (ZMod 4) ℂ)
      (Λ₁ Λ₂ : Finset (AddChar (ZMod 4) ℂ)),
      B₀.rank = 1 ∧ B₀.IsRegular ∧ X ⊆ B₀.toFinset ∧ X.Nonempty ∧
      γ ≠ 0 ∧ γ ∈ largeSpectrum X (1 / 2) ∧
      Λ₁.Nonempty ∧ DissociatedRel {0} Λ₁ ∧ ¬ DissociatedRel {0} Λ₂ ∧
      ∃ B''' : MultiBohr (ZMod 4),
        B'''.IsRegular ∧ B₀.freq ⊆ B'''.freq ∧ B'''.toFinset ⊆ B₀.toFinset ∧
        (∀ ψ ∈ B₀.freq, B'''.width ψ ≤ B₀.width ψ) ∧
        ∀ χ ∈ largeSpectrum X (1 / 2), ∀ t ∈ B'''.toFinset, ‖χ t - 1‖ ≤ 1 / 2 := by
  classical
  let B₀ : MultiBohr (ZMod 4) := ⟨{zmod4CharS}, fun _ ↦ (3 / 2 : ℝ)⟩
  have hsqrt2_le : Real.sqrt 2 ≤ 297 / 200 := by rw [Real.sqrt_le_iff]; norm_num
  have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hzmod4 : ∀ y : ZMod 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by decide
  have hset_eq : ∀ {r : ℝ}, Real.sqrt 2 ≤ r → r < 2 →
      bohrVecFinset ({zmod4CharS} : Finset (AddChar (ZMod 4) ℂ)) (fun _ ↦ r) = {0, 1, 3} := by
    intro r hr_lo hr_hi; ext a; rw [mem_bohrVecFinset_iff]
    simp only [Finset.mem_singleton, forall_eq]
    have hna := norm_zmod4CharS_sub_one a
    rcases hzmod4 a with rfl | rfl | rfl | rfl
    · rw [hna.1 rfl]; simp only [mem_insert, mem_singleton, true_or, iff_true]
      linarith [Real.sqrt_nonneg 2]
    · rw [hna.2.1 rfl]; simp only [mem_insert, mem_singleton, true_or, or_true, iff_true]
      exact hr_lo
    · rw [hna.2.2.1 rfl]
      simp only [mem_insert, mem_singleton, show (2 : ZMod 4) ≠ 0 by decide,
        show (2 : ZMod 4) ≠ 1 by decide, show (2 : ZMod 4) ≠ 3 by decide, or_self, iff_false]
      exact fun h ↦ hr_hi.not_ge h
    · rw [hna.2.2.2 rfl]; simp only [mem_insert, mem_singleton, or_true, iff_true]; exact hr_lo
  have hB₀_set : B₀.toFinset = {0, 1, 3} :=
    hset_eq (r := (3 / 2 : ℝ)) (hsqrt2_le.trans (by norm_num)) (by norm_num)
  have hrank : B₀.rank = 1 := Finset.card_singleton zmod4CharS
  have hB₀_reg : B₀.IsRegular := by
    refine ⟨fun _ _ ↦ by dsimp [B₀]; norm_num, fun κ hκ ↦ ?_⟩
    rw [show (max B₀.rank 1 : ℝ) = 1 by rw [hrank]; norm_num] at hκ ⊢
    have hκ_bounds : -(1 / 100 : ℝ) ≤ κ ∧ κ ≤ 1 / 100 := by
      have := abs_le.mp hκ; norm_num at this; exact this
    have hdil_set : (B₀.dilate (1 + κ)).toFinset = {0, 1, 3} := by
      rw [MultiBohr.toFinset_def, MultiBohr.dilate_freq, MultiBohr.dilate_width]
      exact hset_eq (r := (1 + κ) * (3 / 2 : ℝ))
        (hsqrt2_le.trans (by linarith [hκ_bounds.1])) (by linarith [hκ_bounds.2])
    rw [hB₀_set, hdil_set]
    have hcard_nn : (0 : ℝ) ≤ #({0, 1, 3} : Finset (ZMod 4)) := Nat.cast_nonneg _
    have habs_nn : 0 ≤ |κ| := abs_nonneg κ
    constructor <;> nlinarith
  let X : Finset (ZMod 4) := {0, 1}
  have hX_sub : X ⊆ B₀.toFinset := by rw [hB₀_set]; decide
  have hX_ne : X.Nonempty := ⟨0, by decide⟩
  have hγ_ne : zmod4CharS ≠ 0 := by
    intro h; have h1 := congrArg (fun f : AddChar (ZMod 4) ℂ ↦ f 1) h
    change zmod4CharS 1 = 1 at h1; rw [zmod4CharS_eval.2.1] at h1
    have him := congrArg Complex.im h1; norm_num at him
  have h1_ne_n1 : zmod4CharS ≠ -zmod4CharS := by
    intro h; have hval := congrArg (fun f : AddChar (ZMod 4) ℂ ↦ f 1) h
    rw [AddChar.neg_apply, zmod4CharS.map_neg_eq_conj, zmod4CharS_eval.2.1, Complex.conj_I] at hval
    have him := congrArg Complex.im hval; norm_num at him
  have hγ_spec : zmod4CharS ∈ largeSpectrum X (1 / 2) := by
    rw [mem_largeSpectrum_iff, charSum_def]
    have hpair : (0 : ZMod 4) ≠ 1 := by decide
    have hsum : ∑ a ∈ X, zmod4CharS a = 1 + Complex.I := by
      dsimp [X]; rw [Finset.sum_pair hpair, zmod4CharS_eval.1, zmod4CharS_eval.2.1]
    rw [show #X = 2 from Finset.card_pair hpair, hsum,
      show ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 by
        rw [Complex.norm_def, Complex.normSq_apply]; norm_num]
    linarith [hsqrt2_gt]
  have hdiss1 : DissociatedRel {0} ({zmod4CharS} : Finset (AddChar (ZMod 4) ℂ)) := by
    intro c hc hsum μ
    have hμ_eq : μ = ⟨zmod4CharS, mem_singleton_self _⟩ := Subtype.ext (mem_singleton.mp μ.property)
    subst hμ_eq
    have hsum_eq : ∑ ν : ({zmod4CharS} : Finset _), c ν • ν.val =
        c ⟨zmod4CharS, mem_singleton_self _⟩ • zmod4CharS := by
      rw [Fintype.sum_eq_single (⟨zmod4CharS, mem_singleton_self _⟩ : ({zmod4CharS} : Finset _))]
      intro ν hne; exfalso; exact hne (Subtype.ext (mem_singleton.mp ν.property))
    rw [hsum_eq, mem_singleton] at hsum
    have hmem := hc ⟨zmod4CharS, mem_singleton_self _⟩
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with h | h | h
    · rw [h, neg_one_zsmul, neg_eq_zero] at hsum; exact absurd hsum hγ_ne
    · exact h
    · rw [h, one_zsmul] at hsum; exact absurd hsum hγ_ne
  have hndiss2 : ¬ DissociatedRel {0} ({zmod4CharS,
      -zmod4CharS} : Finset (AddChar (ZMod 4) ℂ)) := by
    intro hdiss
    let Λ₂ : Finset (AddChar (ZMod 4) ℂ) := {zmod4CharS, -zmod4CharS}
    let c : Λ₂ → ℤ := fun _ ↦ 1
    have hsum : ∑ μ : Λ₂, c μ • μ.val = 0 := by
      have hsplit := sum_attach_insert_zsmul
        (show zmod4CharS ∉ ({-zmod4CharS} : Finset _) by simpa [mem_singleton] using h1_ne_n1) c
      change ∑ μ : ↥(insert zmod4CharS ({-zmod4CharS} : Finset _)), c μ • μ.val = 0
      rw [hsplit]
      have htail : ∑ μ : ({-zmod4CharS} : Finset _),
          c ⟨μ.val, mem_insert_of_mem μ.property⟩ • μ.val = -zmod4CharS := by
        rw [Fintype.sum_eq_single (⟨-zmod4CharS, mem_singleton_self _⟩ :
            ({-zmod4CharS} : Finset _))]
        · simp [c]
        · intro μ hne; exfalso; exact hne (Subtype.ext (mem_singleton.mp μ.property))
      rw [htail]; simp [c]
    have hzero := hdiss c (fun _ ↦ by decide) (by rw [hsum]; exact Finset.mem_singleton_self 0)
      ⟨zmod4CharS, mem_insert_self _ _⟩
    norm_num [c] at hzero
  obtain ⟨B''', hB'''_reg, hfreq, _, hsub, hw_le, _, hspec⟩ :=
    multiBohr_spectral_chang B₀ hB₀_reg X hX_sub hX_ne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  exact ⟨B₀, X, zmod4CharS, {zmod4CharS}, {zmod4CharS, -zmod4CharS}, hrank, hB₀_reg, hX_sub, hX_ne,
    hγ_ne, hγ_spec, singleton_nonempty _, hdiss1, hndiss2, B''', hB'''_reg, hfreq, hsub, hw_le,
    hspec⟩

end Witness

end PaperLib.AddChar
