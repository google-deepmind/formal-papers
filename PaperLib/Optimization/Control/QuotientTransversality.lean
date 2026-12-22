module

public import PaperLib.Optimization.Control.EigenstructureAssignment
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quotient Transversality and Singularity Obstructions in Surgical Eigenstructure Assignment

This module characterizes when complex-conjugate surgical column replacement produces a nonsingular
closed-loop right modal matrix $\widehat{V} = V_{(i, j) \leftarrow (\hat{v}, \overline{\hat{v}})}$
as $\hat{v}$ ranges over a complex linear subspace $\mathcal{S} \subseteq \mathbb{C}^n$ of
admissible eigenvector directions, proved under standard Lean axioms:

1. **Subspace nullity bounds**: nontrivial right nullvectors (`Matrix.exists_ne_zero_mulVec_of_lt`)
   for wide matrices $|m| < |q|$ and two-dimensional kernel lower bounds
   (`Matrix.two_le_finrank_ker_of_add_two_le`) when $|m| + 2 \le |q|$.
2. **Unperturbed column span and quotient dimension**: the span `Matrix.unperturbedSpan`
   ($\mathcal{W}_{-ij}$) of columns $\{V_{\bullet, k} : k \notin \{i, j\}\}$, conjugation
   invariance under involution symmetry (`Matrix.star_mem_unperturbedSpan_of_perm`), and the exact
   dimension formulas $\dim \mathcal{W}_{-ij} + 2 = |n|$ and
   $\dim(\mathbb{K}^n / \mathcal{W}_{-ij}) = 2$ (`Matrix.finrank_unperturbedSpan_add_two`,
   `Matrix.finrank_quotient_unperturbedSpan`).
3. **Quotient transversality solvability, converse, and singularity obstruction**: sufficiency of
   $\mathcal{S} + \mathcal{W}_{-ij} = \mathbb{C}^n$ via the real $+1$-eigenspace of the induced
   conjugation involution on $\mathbb{C}^n / \mathcal{W}_{-ij}$
   (`Matrix.exists_isUnit_det_replacePairCols_of_sup_eq_top`), the converse necessity
   (`Matrix.sup_unperturbedSpan_eq_top_of_isUnit_det_replacePairCols`), the exact equivalence for
   conjugation-invariant subspaces (`Matrix.exists_isUnit_det_replacePairCols_iff_sup_eq_top`), and
   universal determinant vanishing when $\mathcal{S} \subseteq \mathcal{W}_{-ij}$
   (`Matrix.det_replacePairCols_eq_zero_of_le_unperturbedSpan`).
4. **Concrete `Fin 4`, `q = 3` benchmarks**: constructive four-state, three-input witnesses for
   both quotient-transversality solvability and nontrivial singularity obstruction
   (`Matrix.exists_quotient_transversality_solvable_fin_four`,
   `Matrix.exists_quotient_singularity_obstruction_fin_four`).

## Main declarations

- `Matrix.exists_ne_zero_mulVec_of_lt`, `Matrix.two_le_finrank_ker_of_add_two_le`.
- `Matrix.unperturbedSpan`, `Matrix.unperturbedSpan_def`, `Matrix.mem_unperturbedSpan_of_ne`,
  `Matrix.star_mem_unperturbedSpan_of_perm`, `Matrix.finrank_unperturbedSpan_add_two`,
  `Matrix.finrank_quotient_unperturbedSpan`.
- `Matrix.exists_isUnit_det_replacePairCols_of_sup_eq_top`,
  `Matrix.sup_unperturbedSpan_eq_top_of_isUnit_det_replacePairCols`,
  `Matrix.exists_isUnit_det_replacePairCols_iff_sup_eq_top`,
  `Matrix.det_replacePairCols_eq_zero_of_le_unperturbedSpan`.
- `Matrix.exists_quotient_transversality_solvable_fin_four`,
  `Matrix.exists_quotient_singularity_obstruction_fin_four`.

## References

* Rajasekhar Anguluri, Abdullah Al Maruf, *Mode Participation and Inter-Area-Observability
  Blocking Controllers for Power Networks*, arXiv:2504.04023 (2025) (source licensed under CC BY
  4.0).
-/

public section

namespace Matrix

/-! ### 1. Subspace nullity bounds for wide matrices -/

section SubspaceNullity

/-- Any wide matrix `M : Matrix m q 𝕜` over a field with `Fintype.card m < Fintype.card q` admits a
nonzero right nullvector `h ≠ 0` satisfying `M *ᵥ h = 0`. -/
theorem exists_ne_zero_mulVec_of_lt {m q 𝕜 : Type*} [Fintype m] [Fintype q] [Field 𝕜]
    (hlt : Fintype.card m < Fintype.card q) (M : Matrix m q 𝕜) :
    ∃ h : q → 𝕜, h ≠ 0 ∧ M *ᵥ h = 0 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hrange : Module.finrank 𝕜 (LinearMap.range M.mulVecLin) ≤ Fintype.card m := by
    simpa [Module.finrank_pi] using Submodule.finrank_le (LinearMap.range M.mulVecLin)
  rw [Module.finrank_pi] at hrn
  have hpos : 0 < Module.finrank 𝕜 (LinearMap.ker M.mulVecLin) := by omega
  have hnt : Nontrivial (LinearMap.ker M.mulVecLin) := Module.finrank_pos_iff.mp hpos
  obtain ⟨h, hhker, hhne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.nontrivial_iff_ne_bot.mp hnt)
  exact ⟨h, hhne, LinearMap.mem_ker.mp hhker⟩

/-- Any matrix `M : Matrix m q 𝕜` over a field with `Fintype.card m + 2 ≤ Fintype.card q` has right
nullspace of dimension at least `2`. -/
theorem two_le_finrank_ker_of_add_two_le {m q 𝕜 : Type*} [Fintype m] [Fintype q] [Field 𝕜]
    (hle : Fintype.card m + 2 ≤ Fintype.card q) (M : Matrix m q 𝕜) :
    2 ≤ Module.finrank 𝕜 (LinearMap.ker M.mulVecLin) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hrange : Module.finrank 𝕜 (LinearMap.range M.mulVecLin) ≤ Fintype.card m := by
    simpa [Module.finrank_pi] using Submodule.finrank_le (LinearMap.range M.mulVecLin)
  rw [Module.finrank_pi] at hrn
  omega

end SubspaceNullity

/-! ### 2. Unperturbed column span, conjugation symmetry, and quotient dimension -/

section UnperturbedSpan

/-- The submodule spanned by the unperturbed columns `{V.col k : k ≠ i ∧ k ≠ j}` of `V`. -/
def unperturbedSpan {n R : Type*} [Semiring R] (V : Matrix n n R) (i j : n) :
    Submodule R (n → R) :=
  Submodule.span R {v | ∃ k : n, k ≠ i ∧ k ≠ j ∧ v = V.col k}

/-- Span formula for `Matrix.unperturbedSpan`. -/
theorem unperturbedSpan_def {n R : Type*} [Semiring R] (V : Matrix n n R) (i j : n) :
    unperturbedSpan V i j = Submodule.span R {v | ∃ k : n, k ≠ i ∧ k ≠ j ∧ v = V.col k} := by
  rfl

/-- Every column `V.col k` with `k ≠ i` and `k ≠ j` belongs to `Matrix.unperturbedSpan V i j`. -/
theorem mem_unperturbedSpan_of_ne {n R : Type*} [Semiring R] (V : Matrix n n R) {i j k : n}
    (hki : k ≠ i) (hkj : k ≠ j) :
    V.col k ∈ unperturbedSpan V i j :=
  Submodule.subset_span ⟨k, hki, hkj, rfl⟩

/-- Entrywise `star` maps `unperturbedSpan V i j` into itself whenever a permutation `σ` swaps `i`
and `j` and maps every remaining column `V.col k` (`k ≠ i`, `k ≠ j`) to `star (V.col k)`. -/
theorem star_mem_unperturbedSpan_of_perm {n R : Type*} [CommSemiring R] [StarRing R]
    (V : Matrix n n R) {i j : n}
    (σ : Equiv.Perm n) (hσi : σ i = j) (hσj : σ j = i)
    (hV : ∀ k, k ≠ i → k ≠ j → V.col (σ k) = star (V.col k)) :
    ∀ w ∈ unperturbedSpan V i j, star w ∈ unperturbedSpan V i j := by
  intro w hw
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨k, hki, hkj, rfl⟩
    have hσki : σ k ≠ i := fun h ↦ hkj (σ.injective (h.trans hσj.symm))
    have hσkj : σ k ≠ j := fun h ↦ hki (σ.injective (h.trans hσi.symm))
    rw [← hV k hki hkj]
    exact mem_unperturbedSpan_of_ne V hσki hσkj
  · simp
  · intro x y _ _ hx hy
    simpa only [star_add] using (unperturbedSpan V i j).add_mem hx hy
  · intro c x _ hx
    have hsmul : star (c • x) = star c • star x := by ext r; simp
    rw [hsmul]
    exact (unperturbedSpan V i j).smul_mem (star c) hx

private theorem unperturbedSpan_eq_span_range {n R : Type*} [Semiring R]
    (V : Matrix n n R) (i j : n) :
    unperturbedSpan V i j =
      Submodule.span R (Set.range fun k : {k : n // k ≠ i ∧ k ≠ j} ↦ V.col k.val) := by
  rw [unperturbedSpan_def]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_range, Subtype.exists]
  exact ⟨fun ⟨k, hki, hkj, hv⟩ ↦ ⟨k, ⟨hki, hkj⟩, hv.symm⟩,
    fun ⟨k, ⟨hki, hkj⟩, hv⟩ ↦ ⟨k, hki, hkj, hv.symm⟩⟩

/-- When `V` has linearly independent columns over a field and `i ≠ j`, the unperturbed span
`unperturbedSpan V i j` has codimension `2`: `finrank (unperturbedSpan V i j) + 2 = card n`. -/
theorem finrank_unperturbedSpan_add_two {n 𝕜 : Type*} [Fintype n] [Field 𝕜]
    (V : Matrix n n 𝕜) (hli : LinearIndependent 𝕜 V.col) {i j : n} (hij : i ≠ j) :
    Module.finrank 𝕜 (unperturbedSpan V i j) + 2 = Fintype.card n := by
  classical
  rw [unperturbedSpan_eq_span_range]
  have hli_sub : LinearIndependent 𝕜 (fun k : {k : n // k ≠ i ∧ k ≠ j} ↦ V.col k.val) :=
    hli.comp Subtype.val Subtype.val_injective
  rw [finrank_span_eq_card hli_sub]
  have hcard_eq : Fintype.card {k : n // k ≠ i ∧ k ≠ j} = ((Finset.univ.erase i).erase j).card := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun k _ ↦ k.val) ?_ ?_ ?_
    · rintro ⟨k, hki, hkj⟩ _
      exact Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro k hk
      rw [Finset.mem_erase, Finset.mem_erase] at hk
      exact ⟨⟨k, hk.2.1, hk.1⟩, Finset.mem_univ _, rfl⟩
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hi_card : (Finset.univ.erase i).card + 1 = Fintype.card n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i⟩)]
  have hj_card : ((Finset.univ.erase i).erase j).card + 1 = (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem hj_mem,
      Nat.sub_add_cancel (Finset.card_pos.mpr ⟨j, hj_mem⟩)]
  omega

/-- When `V` has linearly independent columns over a field and `i ≠ j`, the quotient space
`(n → 𝕜) ⧸ unperturbedSpan V i j` has dimension `2`. -/
theorem finrank_quotient_unperturbedSpan {n 𝕜 : Type*} [Finite n] [Field 𝕜]
    (V : Matrix n n 𝕜) (hli : LinearIndependent 𝕜 V.col) {i j : n} (hij : i ≠ j) :
    Module.finrank 𝕜 ((n → 𝕜) ⧸ unperturbedSpan V i j) = 2 := by
  have := Fintype.ofFinite n
  have hquot := Submodule.finrank_quotient_add_finrank (unperturbedSpan V i j)
  rw [Module.finrank_pi] at hquot
  have hcodim := finrank_unperturbedSpan_add_two V hli hij
  omega

end UnperturbedSpan

/-! ### 3. Quotient transversality solvability, converse, and singularity obstruction -/

section QuotientTransversality

private theorem linearIndependent_quot_pair_of_col {n : Type*} [Finite n]
    (V : Matrix n n ℂ) (hli : LinearIndependent ℂ V.col) {i j : n} (hij : i ≠ j) :
    let W := unperturbedSpan V i j
    LinearIndependent ℂ ![W.mkQ (V.col i), W.mkQ (V.col j)] := by
  classical
  have := Fintype.ofFinite n
  intro W
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmem : c 0 • V.col i + c 1 • V.col j ∈ W := by
    rw [← Submodule.Quotient.mk_eq_zero]
    simpa [Fin.sum_univ_two] using hc
  rw [show W = unperturbedSpan V i j from rfl, unperturbedSpan_eq_span_range,
    Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨g, hg⟩ := hmem
  let d : n → ℂ := fun k ↦
    if hki : k = i then c 0 else if hkj : k = j then c 1 else -g ⟨k, hki, hkj⟩
  have hsum_d : ∑ k : n, d k • V.col k = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hjmem]
    have hdi : d i = c 0 := by simp [d]
    have hdj : d j = c 1 := by simp [d, hij.symm]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, d k • V.col k =
        -(∑ k : {k : n // k ≠ i ∧ k ≠ j}, g k • V.col k.val) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun k hk ↦ ⟨k, ?_, ?_⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ hab ↦ congrArg Subtype.val hab) ?_ ?_
      · rw [Finset.mem_erase, Finset.mem_erase] at hk; exact hk.2.1
      · rw [Finset.mem_erase, Finset.mem_erase] at hk; exact hk.1
      · rintro ⟨k, hki, hkj⟩ _
        exact ⟨k, Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩, rfl⟩
      · intro k hk
        rw [Finset.mem_erase, Finset.mem_erase] at hk
        simp [d, hk.2.1, hk.1]
    rw [hdi, hdj, hrest, hg, ← add_assoc, add_neg_cancel]
  have hd_zero := (Fintype.linearIndependent_iff.mp hli) d hsum_d
  intro idx
  fin_cases idx
  · simpa [d] using hd_zero i
  · simpa [d, hij.symm] using hd_zero j

private theorem exists_real_indep_fixed_of_quot {n : Type*}
    (W : Submodule ℂ (n → ℂ)) (hstar : ∀ w ∈ W, star w ∈ W)
    (q₁ q₂ : (n → ℂ) ⧸ W) (hli : LinearIndependent ℂ ![q₁, q₂]) :
    ∃ p₁ p₂ : (n → ℂ) ⧸ W,
      (∀ u : n → ℂ, W.mkQ u = p₁ → W.mkQ (star u) = p₁) ∧
      (∀ u : n → ℂ, W.mkQ u = p₂ → W.mkQ (star u) = p₂) ∧
      (∀ r₁ r₂ : ℝ, (r₁ : ℂ) • p₁ + (r₂ : ℂ) • p₂ = 0 → r₁ = 0 ∧ r₂ = 0) := by
  let τ : ((n → ℂ) ⧸ W) → ((n → ℂ) ⧸ W) :=
    Quotient.lift (fun u ↦ W.mkQ (star u)) fun u v huv ↦ by
      have huv' : W.mkQ u = W.mkQ v := Quotient.sound huv
      simp only [Submodule.mkQ_apply, Submodule.Quotient.eq] at huv' ⊢
      simpa using hstar (u - v) huv'
  have hτ_mk : ∀ u : n → ℂ, τ (W.mkQ u) = W.mkQ (star u) := fun _ ↦ rfl
  have hτ_add : ∀ x y, τ (x + y) = τ x + τ y := Quotient.ind₂ fun u v ↦ by
    change τ (W.mkQ (u + v)) = τ (W.mkQ u) + τ (W.mkQ v)
    rw [hτ_mk, hτ_mk, hτ_mk, star_add, map_add]
  have hτ_smul : ∀ (c : ℂ) x, τ (c • x) = star c • τ x := fun c ↦ Quotient.ind fun u ↦ by
    change τ (W.mkQ (c • u)) = star c • τ (W.mkQ u)
    rw [hτ_mk, hτ_mk, star_smul, map_smul]
  have hτ_invol : ∀ x, τ (τ x) = x := Quotient.ind fun u ↦ by
    change τ (τ (W.mkQ u)) = W.mkQ u; rw [hτ_mk, hτ_mk, star_star]
  let reQ : ((n → ℂ) ⧸ W) → ((n → ℂ) ⧸ W) := fun x ↦ ((2 : ℂ)⁻¹) • (x + τ x)
  let imQ : ((n → ℂ) ⧸ W) → ((n → ℂ) ⧸ W) := fun x ↦ ((2 : ℂ)⁻¹) • ((-Complex.I) • (x - τ x))
  have hreQ_fix : ∀ x, τ (reQ x) = reQ x := fun x ↦ by
    simp only [reQ, hτ_smul, hτ_add, hτ_invol]
    rw [show star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ by norm_num, add_comm]
  have himQ_fix : ∀ x, τ (imQ x) = imQ x := fun x ↦ by
    have hsub : τ (x - τ x) = -(x - τ x) := by
      rw [sub_eq_add_neg, hτ_add, ← neg_one_smul ℂ (τ x), hτ_smul, hτ_invol]
      simp [add_comm]
    calc τ (imQ x)
        = star (2 : ℂ)⁻¹ • (star (-Complex.I) • τ (x - τ x)) := by simp only [imQ, hτ_smul]
      _ = (2 : ℂ)⁻¹ • (Complex.I • -(x - τ x)) := by
          rw [show star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ by norm_num,
            show star (-Complex.I) = Complex.I by simp, hsub]
      _ = (2 : ℂ)⁻¹ • ((-Complex.I) • (x - τ x)) := by rw [smul_neg, ← neg_smul]
  have hdecomp : ∀ x, reQ x + Complex.I • imQ x = x := fun x ↦ by
    simp only [reQ, imQ, smul_smul]
    have hI2 : Complex.I * ((2 : ℂ)⁻¹ * -Complex.I) = (2 : ℂ)⁻¹ := by
      calc Complex.I * ((2 : ℂ)⁻¹ * -Complex.I)
          = (2 : ℂ)⁻¹ * -(Complex.I * Complex.I) := by ring
        _ = (2 : ℂ)⁻¹ := by rw [Complex.I_mul_I]; ring
    rw [hI2, ← smul_add, add_add_sub_cancel, ← two_smul ℂ x, smul_smul,
      inv_mul_cancel₀ (by norm_num), one_smul]
  have hfix_mk : ∀ p, τ p = p → ∀ u : n → ℂ, W.mkQ u = p → W.mkQ (star u) = p :=
    fun p hp u hu ↦ by rw [← hτ_mk, hu, hp]
  have hlin := Fintype.linearIndependent_iff.mp hli
  have hq₁_ne : q₁ ≠ 0 := fun h0 ↦
    one_ne_zero (hlin ![1, 0] (by simp [Fin.sum_univ_two, h0]) 0)
  let x₁ := reQ q₁; let y₁ := imQ q₁; let x₂ := reQ q₂; let y₂ := imQ q₂
  by_cases hind1 : ∀ r₁ r₂ : ℝ, (r₁ : ℂ) • x₁ + (r₂ : ℂ) • y₁ = 0 → r₁ = 0 ∧ r₂ = 0
  · exact ⟨x₁, y₁, hfix_mk x₁ (hreQ_fix q₁), hfix_mk y₁ (himQ_fix q₁), hind1⟩
  · push Not at hind1
    obtain ⟨r₁, r₂, hcomb1, hne1⟩ := hind1
    have hp₁_exists : ∃ p₁ : (n → ℂ) ⧸ W, τ p₁ = p₁ ∧ p₁ ≠ 0 ∧ ∃ c : ℂ, q₁ = c • p₁ := by
      by_cases hx₁ : x₁ = 0
      · have hy₁ : y₁ ≠ 0 := fun hy ↦ hq₁_ne (by
          rw [← hdecomp q₁]; change x₁ + Complex.I • y₁ = 0; rw [hx₁, hy, smul_zero, add_zero])
        refine ⟨y₁, himQ_fix q₁, hy₁, Complex.I, ?_⟩
        rw [← hdecomp q₁]; change x₁ + Complex.I • y₁ = Complex.I • y₁; rw [hx₁, zero_add]
      · have hr₂ : r₂ ≠ 0 := fun hr2 ↦ by
          rw [hr2, Complex.ofReal_zero, zero_smul, add_zero] at hcomb1
          have hr₁ : r₁ ≠ 0 := by tauto
          exact hx₁ ((smul_eq_zero_iff_right (Complex.ofReal_ne_zero.mpr hr₁)).mp hcomb1)
        refine ⟨x₁, hreQ_fix q₁, hx₁, 1 - Complex.I * ((r₁ : ℂ) / (r₂ : ℂ)), ?_⟩
        have hy₁_eq : y₁ = (-(r₁ : ℂ) / (r₂ : ℂ)) • x₁ := by
          have hr₂C : (r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₂
          calc y₁ = (r₂ : ℂ)⁻¹ • ((r₂ : ℂ) • y₁) := by
                rw [smul_smul, inv_mul_cancel₀ hr₂C, one_smul]
            _ = (r₂ : ℂ)⁻¹ • (-(r₁ : ℂ) • x₁) := by
                rw [eq_neg_of_add_eq_zero_right hcomb1, neg_smul]
            _ = (-(r₁ : ℂ) / (r₂ : ℂ)) • x₁ := by rw [smul_smul, div_eq_inv_mul]
        calc q₁ = x₁ + Complex.I • y₁ := (hdecomp q₁).symm
          _ = (1 + Complex.I * (-(r₁ : ℂ) / (r₂ : ℂ))) • x₁ := by
              rw [hy₁_eq, smul_smul, add_smul, one_smul]
          _ = (1 - Complex.I * ((r₁ : ℂ) / (r₂ : ℂ))) • x₁ := by congr 1; ring
    obtain ⟨p₁, hp₁_fix, hp₁_ne, c₁, hq₁_eq⟩ := hp₁_exists
    have hnot_both : ¬((∃ a : ℝ, x₂ = (a : ℂ) • p₁) ∧ (∃ b : ℝ, y₂ = (b : ℂ) • p₁)) := by
      rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      have hq₂_eq : q₂ = ((a : ℂ) + Complex.I * (b : ℂ)) • p₁ := by
        calc q₂ = x₂ + Complex.I • y₂ := (hdecomp q₂).symm
          _ = ((a : ℂ) + Complex.I * (b : ℂ)) • p₁ := by rw [ha, hb, smul_smul, add_smul]
      have hcomb : ((a : ℂ) + Complex.I * (b : ℂ)) • q₁ + (-c₁) • q₂ = 0 := by
        rw [hq₁_eq, hq₂_eq, smul_smul, smul_smul, ← add_smul]
        rw [show ((a : ℂ) + Complex.I * (b : ℂ)) * c₁ +
            -c₁ * ((a : ℂ) + Complex.I * (b : ℂ)) = 0 by ring, zero_smul]
      have hzero := hlin ![((a : ℂ) + Complex.I * (b : ℂ)), -c₁]
        (by simpa [Fin.sum_univ_two] using hcomb) 1
      have hc₁0 : c₁ = 0 := neg_eq_zero.mp (by simpa using hzero)
      exact hq₁_ne (by rw [hq₁_eq, hc₁0, zero_smul])
    have hind_of_not_mem : ∀ p₂ : (n → ℂ) ⧸ W, (¬∃ a : ℝ, p₂ = (a : ℂ) • p₁) →
        ∀ s₁ s₂ : ℝ, (s₁ : ℂ) • p₁ + (s₂ : ℂ) • p₂ = 0 → s₁ = 0 ∧ s₂ = 0 := by
      intro p₂ hp₂ s₁ s₂ hs
      have hs₂ : s₂ = 0 := by
        by_contra hs2
        have hs2C : (s₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs2
        refine hp₂ ⟨-s₁ / s₂, ?_⟩
        calc p₂ = (s₂ : ℂ)⁻¹ • ((s₂ : ℂ) • p₂) := by
              rw [smul_smul, inv_mul_cancel₀ hs2C, one_smul]
          _ = (s₂ : ℂ)⁻¹ • (-(s₁ : ℂ) • p₁) := by
              rw [eq_neg_of_add_eq_zero_right hs, neg_smul]
          _ = ((-s₁ / s₂ : ℝ) : ℂ) • p₁ := by
              rw [smul_smul, Complex.ofReal_div, Complex.ofReal_neg, div_eq_inv_mul]
      refine ⟨?_, hs₂⟩
      rw [hs₂, Complex.ofReal_zero, zero_smul, add_zero] at hs
      by_contra hs1
      exact hp₁_ne ((smul_eq_zero_iff_right (Complex.ofReal_ne_zero.mpr hs1)).mp hs)
    by_cases hx₂ : ∃ a : ℝ, x₂ = (a : ℂ) • p₁
    · exact ⟨p₁, y₂, hfix_mk p₁ hp₁_fix, hfix_mk y₂ (himQ_fix q₂),
        hind_of_not_mem y₂ (fun hb ↦ hnot_both ⟨hx₂, hb⟩)⟩
    · exact ⟨p₁, x₂, hfix_mk p₁ hp₁_fix, hfix_mk x₂ (hreQ_fix q₂), hind_of_not_mem x₂ hx₂⟩

/-- **Quotient-transversality solvability**: if `V : Matrix n n ℂ` has linearly independent
columns, `i ≠ j`, a permutation `σ` swaps `i` and `j` while conjugating all remaining columns of
`V`, and a complex subspace `S` satisfies `S ⊔ unperturbedSpan V i j = ⊤`, then there exists
`v_hat ∈ S` such that `replacePairCols V i j v_hat (star v_hat)` has unit determinant. -/
theorem exists_isUnit_det_replacePairCols_of_sup_eq_top {n : Type*}
    [Fintype n] [DecidableEq n]
    (V : Matrix n n ℂ) (hli : LinearIndependent ℂ V.col)
    {i j : n} (hij : i ≠ j)
    (σ : Equiv.Perm n) (hσi : σ i = j) (hσj : σ j = i)
    (hV : ∀ k, k ≠ i → k ≠ j → V.col (σ k) = star (V.col k))
    (S : Submodule ℂ (n → ℂ))
    (hsup : S ⊔ unperturbedSpan V i j = ⊤) :
    ∃ v_hat ∈ S, IsUnit (replacePairCols V i j v_hat (star v_hat)).det := by
  let W := unperturbedSpan V i j
  have hstar : ∀ w ∈ W, star w ∈ W := star_mem_unperturbedSpan_of_perm V σ hσi hσj hV
  have hmkQ_zero : ∀ z ∈ W, W.mkQ z = 0 := fun z hz ↦ (Submodule.Quotient.mk_eq_zero W).mpr hz
  obtain ⟨p₁, p₂, hp₁, hp₂, hp_ind⟩ := exists_real_indep_fixed_of_quot W hstar
    (W.mkQ (V.col i)) (W.mkQ (V.col j)) (linearIndependent_quot_pair_of_col V hli hij)
  have hsurj : ∀ p : (n → ℂ) ⧸ W, ∃ u ∈ S, W.mkQ u = p := fun p ↦ by
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective W p
    obtain ⟨u, huS, z, hzW, rfl⟩ := Submodule.mem_sup.mp (hsup.symm ▸ Submodule.mem_top : w ∈ S ⊔ W)
    refine ⟨u, huS, ?_⟩
    change W.mkQ u = W.mkQ (u + z)
    rw [map_add, hmkQ_zero z hzW, add_zero]
  obtain ⟨u₁, hu₁S, hu₁Q⟩ := hsurj p₁
  obtain ⟨u₂, hu₂S, hu₂Q⟩ := hsurj p₂
  let v_hat : n → ℂ := u₁ + Complex.I • u₂
  refine ⟨v_hat, S.add_mem hu₁S (S.smul_mem Complex.I hu₂S), ?_⟩
  rw [← isUnit_iff_isUnit_det, ← linearIndependent_col_iff_isUnit, Fintype.linearIndependent_iff]
  intro c hc
  let V_hat := replacePairCols V i j v_hat (star v_hat)
  have hsplit : ∑ k : n, c k • V_hat.col k =
      c i • v_hat + c j • star v_hat + ∑ k ∈ (Finset.univ.erase i).erase j, c k • V.col k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hjmem]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, c k • V_hat.col k =
        ∑ k ∈ (Finset.univ.erase i).erase j, c k • V.col k :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hk
        rw [replacePairCols_col_ne V hk.2.1 hk.1]
    rw [replacePairCols_col_left, replacePairCols_col_right V hij, hrest, add_assoc]
  have hrest_mem : ∑ k ∈ (Finset.univ.erase i).erase j, c k • V.col k ∈ W :=
    Submodule.sum_mem W fun k hk ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hk
      exact W.smul_mem (c k) (mem_unperturbedSpan_of_ne V hk.2.1 hk.1)
  have hQ0 : c i • W.mkQ v_hat + c j • W.mkQ (star v_hat) = 0 := by
    have hmk := congr_arg W.mkQ hc
    change W.mkQ (∑ k : n, c k • V_hat.col k) = 0 at hmk
    rwa [hsplit, map_add, map_add, map_smul, map_smul, hmkQ_zero _ hrest_mem, add_zero] at hmk
  have hv_Q : W.mkQ v_hat = p₁ + Complex.I • p₂ := by
    dsimp only [v_hat]; rw [map_add, map_smul, hu₁Q, hu₂Q]
  have hstar_v_Q : W.mkQ (star v_hat) = p₁ - Complex.I • p₂ := by
    rw [show star v_hat = star u₁ + (-Complex.I) • star u₂ by simp [v_hat],
      map_add, map_smul, hp₁ u₁ hu₁Q, hp₂ u₂ hu₂Q, neg_smul, sub_eq_add_neg]
  rw [hv_Q, hstar_v_Q] at hQ0
  have hp12 : (c i + c j) • p₁ + (Complex.I * (c i - c j)) • p₂ = 0 := by
    calc (c i + c j) • p₁ + (Complex.I * (c i - c j)) • p₂
        = c i • (p₁ + Complex.I • p₂) + c j • (p₁ - Complex.I • p₂) := by module
      _ = 0 := hQ0
  have hab_zero : ∀ a b : ℂ, a • p₁ + b • p₂ = 0 → a = 0 ∧ b = 0 := fun a b hab ↦ by
    obtain ⟨w₁, hw₁⟩ := Submodule.Quotient.mk_surjective W p₁
    obtain ⟨w₂, hw₂⟩ := Submodule.Quotient.mk_surjective W p₂
    have hw₁' : W.mkQ w₁ = p₁ := hw₁
    have hw₂' : W.mkQ w₂ = p₂ := hw₂
    have hconj_comb : ∀ x y : ℂ, x • p₁ + y • p₂ = 0 → star x • p₁ + star y • p₂ = 0 :=
      fun x y hxy ↦ by
        have hw_mem : x • w₁ + y • w₂ ∈ W := by
          rw [← Submodule.Quotient.mk_eq_zero]
          change W.mkQ (x • w₁ + y • w₂) = 0
          rw [map_add, map_smul, map_smul, hw₁', hw₂', hxy]
        have hst := hmkQ_zero _ (hstar (x • w₁ + y • w₂) hw_mem)
        rwa [star_add, star_smul, star_smul, map_add, map_smul, map_smul,
          hp₁ w₁ hw₁', hp₂ w₂ hw₂'] at hst
    have hconj := hconj_comb a b hab
    have hIhab : (Complex.I * a) • p₁ + (Complex.I * b) • p₂ = 0 := by
      rw [← smul_smul, ← smul_smul, ← smul_add, hab, smul_zero]
    have hIconj := hconj_comb (Complex.I * a) (Complex.I * b) hIhab
    have hre_comb : ((2 * a.re : ℝ) : ℂ) • p₁ + ((2 * b.re : ℝ) : ℂ) • p₂ = 0 := by
      have h2re : ∀ z : ℂ, ((2 * z.re : ℝ) : ℂ) = z + star z := fun z ↦ by
        apply Complex.ext <;> simp [two_mul]
      rw [h2re a, h2re b, add_smul, add_smul]
      calc (a • p₁ + star a • p₁) + (b • p₂ + star b • p₂)
          = (a • p₁ + b • p₂) + (star a • p₁ + star b • p₂) := by module
        _ = 0 := by rw [hab, hconj, add_zero]
    have him_comb : ((-2 * a.im : ℝ) : ℂ) • p₁ + ((-2 * b.im : ℝ) : ℂ) • p₂ = 0 := by
      have h2im : ∀ z : ℂ, ((-2 * z.im : ℝ) : ℂ) = Complex.I * z + star (Complex.I * z) :=
        fun z ↦ by apply Complex.ext <;> simp; ring
      rw [h2im a, h2im b, add_smul, add_smul]
      calc ((Complex.I * a) • p₁ + star (Complex.I * a) • p₁) +
              ((Complex.I * b) • p₂ + star (Complex.I * b) • p₂)
          = ((Complex.I * a) • p₁ + (Complex.I * b) • p₂) +
              (star (Complex.I * a) • p₁ + star (Complex.I * b) • p₂) := by module
        _ = 0 := by rw [hIhab, hIconj, add_zero]
    obtain ⟨hare, hbre⟩ := hp_ind (2 * a.re) (2 * b.re) hre_comb
    obtain ⟨haim, hbim⟩ := hp_ind (-2 * a.im) (-2 * b.im) him_comb
    have ha_re : a.re = 0 := by linarith
    have ha_im : a.im = 0 := by linarith
    have hb_re : b.re = 0 := by linarith
    have hb_im : b.im = 0 := by linarith
    exact ⟨Complex.ext ha_re ha_im, Complex.ext hb_re hb_im⟩
  obtain ⟨hadd, hsub⟩ := hab_zero (c i + c j) (Complex.I * (c i - c j)) hp12
  have hsub' : c i - c j = 0 := by
    simpa [← mul_assoc] using congr_arg (-Complex.I * ·) hsub
  have hci : c i = 0 :=
    (mul_eq_zero.mp (show 2 * c i = 0 by linear_combination hadd + hsub')).resolve_left
      (by norm_num)
  have hcj : c j = 0 := by linear_combination hadd - hci
  have hrest0 : ∑ k : n, (if k = i then 0 else if k = j then 0 else c k) • V.col k = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hjmem]
    have h3 : ∑ k ∈ (Finset.univ.erase i).erase j,
        (if k = i then (0 : ℂ) else if k = j then 0 else c k) • V.col k =
        ∑ k ∈ (Finset.univ.erase i).erase j, c k • V.col k :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hk
        simp [hk.1, hk.2.1]
    simp only [↓reduceIte, zero_smul, zero_add, hij.symm, h3]
    rwa [hsplit, hci, hcj, zero_smul, zero_smul, zero_add, zero_add] at hc
  have hcoeff := (Fintype.linearIndependent_iff.mp hli)
    (fun k ↦ if k = i then 0 else if k = j then 0 else c k) hrest0
  intro k
  rcases eq_or_ne k i with rfl | hki
  · exact hci
  · rcases eq_or_ne k j with rfl | hkj
    · exact hcj
    · simpa [hki, hkj] using hcoeff k

/-- **Quotient-transversality necessity**: if `v_hat ∈ S`, `star v_hat ∈ S`, and
`replacePairCols V i j v_hat (star v_hat)` has unit determinant, then
`S ⊔ unperturbedSpan V i j = ⊤`. -/
theorem sup_unperturbedSpan_eq_top_of_isUnit_det_replacePairCols {n R : Type*}
    [Fintype n] [DecidableEq n] [CommRing R] [Star R]
    (V : Matrix n n R) (i j : n) {S : Submodule R (n → R)} {v_hat : n → R}
    (hv : v_hat ∈ S) (hstar_v : star v_hat ∈ S)
    (hdet : IsUnit (replacePairCols V i j v_hat (star v_hat)).det) :
    S ⊔ unperturbedSpan V i j = ⊤ := by
  let V_hat := replacePairCols V i j v_hat (star v_hat)
  have hcol_mem : ∀ k : n, V_hat.col k ∈ S ⊔ unperturbedSpan V i j := fun k ↦ by
    rcases eq_or_ne k i with rfl | hki
    · rw [replacePairCols_col_left]
      exact Submodule.mem_sup_left hv
    · rcases eq_or_ne k j with rfl | hkj
      · rw [replacePairCols_col_right V (Ne.symm hki)]
        exact Submodule.mem_sup_left hstar_v
      · rw [replacePairCols_col_ne V hki hkj]
        exact Submodule.mem_sup_right (mem_unperturbedSpan_of_ne V hki hkj)
  rw [eq_top_iff]
  intro x _
  let c : n → R := V_hat⁻¹ *ᵥ x
  have hx_eq : x = ∑ k : n, c k • V_hat.col k := by
    have hmul : V_hat *ᵥ c = x := by
      rw [mulVec_mulVec, mul_nonsing_inv V_hat hdet, one_mulVec]
    rw [← hmul]
    ext r
    simp [mulVec, dotProduct, col, mul_comm]
  rw [hx_eq]
  exact Submodule.sum_mem _ fun k _ ↦ (S ⊔ unperturbedSpan V i j).smul_mem (c k) (hcol_mem k)

/-- **Exact quotient-transversality equivalence** for conjugation-invariant subspaces `S`: there
exists `v_hat ∈ S` such that `replacePairCols V i j v_hat (star v_hat)` has unit determinant if
and only if `S ⊔ unperturbedSpan V i j = ⊤`. -/
theorem exists_isUnit_det_replacePairCols_iff_sup_eq_top {n : Type*}
    [Fintype n] [DecidableEq n]
    (V : Matrix n n ℂ) (hli : LinearIndependent ℂ V.col)
    {i j : n} (hij : i ≠ j)
    (σ : Equiv.Perm n) (hσi : σ i = j) (hσj : σ j = i)
    (hV : ∀ k, k ≠ i → k ≠ j → V.col (σ k) = star (V.col k))
    (S : Submodule ℂ (n → ℂ)) (hS_star : ∀ v ∈ S, star v ∈ S) :
    (∃ v_hat ∈ S, IsUnit (replacePairCols V i j v_hat (star v_hat)).det) ↔
      S ⊔ unperturbedSpan V i j = ⊤ :=
  ⟨fun ⟨v_hat, hv, hdet⟩ ↦
    sup_unperturbedSpan_eq_top_of_isUnit_det_replacePairCols V i j hv (hS_star v_hat hv) hdet,
   exists_isUnit_det_replacePairCols_of_sup_eq_top V hli hij σ hσi hσj hV S⟩

/-- **Singularity obstruction**: over a field equipped with `Star`, if `S ≤ unperturbedSpan V i j`
and `unperturbedSpan V i j` is closed under entrywise `star`, then every `v_hat ∈ S` produces a
singular matrix `replacePairCols V i j v_hat (star v_hat)`. -/
theorem det_replacePairCols_eq_zero_of_le_unperturbedSpan {n 𝕜 : Type*}
    [Fintype n] [DecidableEq n] [Field 𝕜] [Star 𝕜]
    (V : Matrix n n 𝕜) (i j : n)
    (hstar : ∀ w ∈ unperturbedSpan V i j, star w ∈ unperturbedSpan V i j)
    (S : Submodule 𝕜 (n → 𝕜)) (hS : S ≤ unperturbedSpan V i j)
    {v_hat : n → 𝕜} (hv : v_hat ∈ S) :
    (replacePairCols V i j v_hat (star v_hat)).det = 0 := by
  let V_hat := replacePairCols V i j v_hat (star v_hat)
  have hcol_mem : ∀ k : n, V_hat.col k ∈ unperturbedSpan V i j := fun k ↦ by
    rcases eq_or_ne k i with rfl | hki
    · rw [replacePairCols_col_left]; exact hS hv
    · rcases eq_or_ne k j with rfl | hkj
      · rw [replacePairCols_col_right V (Ne.symm hki)]; exact hstar v_hat (hS hv)
      · rw [replacePairCols_col_ne V hki hkj]; exact mem_unperturbedSpan_of_ne V hki hkj
  have hspan_le : Submodule.span 𝕜 (Set.range V_hat.col) ≤ unperturbedSpan V i j := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact hcol_mem k
  have hfin_le : Module.finrank 𝕜 (unperturbedSpan V i j) ≤
      Fintype.card {k : n // k ≠ i ∧ k ≠ j} := by
    rw [unperturbedSpan_eq_span_range]
    exact finrank_range_le_card _
  have hcard_lt : Fintype.card {k : n // k ≠ i ∧ k ≠ j} < Fintype.card n := by
    refine Fintype.card_lt_of_injective_of_notMem (b := i) Subtype.val Subtype.val_injective ?_
    rintro ⟨⟨k, hki, _⟩, h⟩
    exact hki h
  by_contra hdet
  have hli : LinearIndependent 𝕜 V_hat.col :=
    linearIndependent_col_iff_isUnit.mpr ((isUnit_iff_isUnit_det V_hat).mpr (Ne.isUnit hdet))
  have hcard_eq : Fintype.card n = Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range V_hat.col)) :=
    linearIndependent_iff_card_eq_finrank_span.mp hli
  have hcol_le := Submodule.finrank_mono hspan_le
  omega

end QuotientTransversality

/-! ### 4. Concrete `Fin 4`, `q = 3` solvability and obstruction benchmarks -/

section ConcreteBenchmarks

private def witnessRightModal : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![1, 1, 0, 0], ![Complex.I, -Complex.I, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

private theorem witnessRightModal_det : witnessRightModal.det = -2 * Complex.I := by
  simp [witnessRightModal, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
    Fin.sum_univ_two, Fin.succAbove]
  ring

private theorem witnessRightModal_linearIndependent :
    LinearIndependent ℂ witnessRightModal.col := by
  rw [linearIndependent_col_iff_isUnit, isUnit_iff_isUnit_det, witnessRightModal_det]
  exact Ne.isUnit (by simp)

private theorem witnessRightModal_conj_cols :
    ∀ k : Fin 4, k ≠ 0 → k ≠ 1 →
      witnessRightModal.col (Equiv.swap (0 : Fin 4) 1 k) = star (witnessRightModal.col k) := by
  intro k hk0 hk1
  fin_cases k
  · exact False.elim (hk0 rfl)
  · exact False.elim (hk1 rfl)
  · dsimp; rw [show Equiv.swap (0 : Fin 4) 1 2 = 2 by decide]
    ext r; fin_cases r <;> simp [witnessRightModal, col]
  · dsimp; rw [show Equiv.swap (0 : Fin 4) 1 3 = 3 by decide]
    ext r; fin_cases r <;> simp [witnessRightModal, col]

private def witnessTransversalSubspace : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {v | v 3 = 0}
  add_mem' {a b} ha hb := by
    change a 3 + b 3 = 0; rw [show a 3 = 0 from ha, show b 3 = 0 from hb, add_zero]
  zero_mem' := rfl
  smul_mem' c {x} ha := by
    change c * x 3 = 0; rw [show x 3 = 0 from ha, mul_zero]

private def witnessObstructedSubspace : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {v | v 0 = 0 ∧ v 1 = 0}
  add_mem' {a b} ha hb := by
    refine ⟨?_, ?_⟩
    · change a 0 + b 0 = 0; rw [show a 0 = 0 from ha.1, show b 0 = 0 from hb.1, add_zero]
    · change a 1 + b 1 = 0; rw [show a 1 = 0 from ha.2, show b 1 = 0 from hb.2, add_zero]
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c {x} ha := by
    refine ⟨?_, ?_⟩
    · change c * x 0 = 0; rw [show x 0 = 0 from ha.1, mul_zero]
    · change c * x 1 = 0; rw [show x 1 = 0 from ha.2, mul_zero]

/-- Concrete `Fin 4`, `q = 3` benchmark for quotient-transversality solvability: a three-input
assignable eigenvector kernel matrix `N₁ : Matrix (Fin 4) (Fin 3) ℂ` and a conjugation-invariant
admissible subspace `S ≤ LinearMap.range N₁.mulVecLin` satisfying `S ⊔ unperturbedSpan V 0 1 = ⊤`
and admitting `v_hat ∈ S` with `v_hat 3 = 0` and
`IsUnit (replacePairCols V 0 1 v_hat (star v_hat)).det`. -/
theorem exists_quotient_transversality_solvable_fin_four :
    ∃ (V : Matrix (Fin 4) (Fin 4) ℂ) (N₁ : Matrix (Fin 4) (Fin 3) ℂ)
      (S : Submodule ℂ (Fin 4 → ℂ)),
      LinearIndependent ℂ V.col ∧
      S ≤ LinearMap.range N₁.mulVecLin ∧
      S ⊔ unperturbedSpan V 0 1 = ⊤ ∧
      ∃ v_hat ∈ S, v_hat 3 = 0 ∧ IsUnit (replacePairCols V 0 1 v_hat (star v_hat)).det := by
  let N₁ : Matrix (Fin 4) (Fin 3) ℂ :=
    Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]
  have hS_range : witnessTransversalSubspace ≤ LinearMap.range N₁.mulVecLin := by
    intro v hv
    refine ⟨![v 0, v 1, v 2], ?_⟩
    ext r
    fin_cases r
    · simp [N₁, mulVec, dotProduct, Fin.sum_univ_three]
    · simp [N₁, mulVec, dotProduct, Fin.sum_univ_three]
    · simp [N₁, mulVec, dotProduct, Fin.sum_univ_three]
    · simpa [N₁, mulVec, dotProduct, Fin.sum_univ_three] using (show v 3 = 0 from hv).symm
  have hsup : witnessTransversalSubspace ⊔ unperturbedSpan witnessRightModal 0 1 = ⊤ := by
    rw [eq_top_iff]
    intro v _
    let u : Fin 4 → ℂ := ![v 0, v 1, v 2, 0]
    have hu : u ∈ witnessTransversalSubspace := rfl
    have hv3 : v - u = v 3 • witnessRightModal.col 3 := by
      ext r; fin_cases r <;> simp [u, witnessRightModal, col]
    have hwu : v - u ∈ unperturbedSpan witnessRightModal 0 1 := by
      rw [hv3]
      exact (unperturbedSpan witnessRightModal 0 1).smul_mem (v 3)
        (mem_unperturbedSpan_of_ne witnessRightModal (by decide) (by decide))
    rw [show v = u + (v - u) from (add_sub_cancel u v).symm]
    exact Submodule.add_mem_sup hu hwu
  obtain ⟨v_hat, hv_mem, hunit⟩ := exists_isUnit_det_replacePairCols_of_sup_eq_top
    witnessRightModal witnessRightModal_linearIndependent (by decide)
    (Equiv.swap (0 : Fin 4) 1) (Equiv.swap_apply_left 0 1) (Equiv.swap_apply_right 0 1)
    witnessRightModal_conj_cols witnessTransversalSubspace hsup
  exact ⟨witnessRightModal, N₁, witnessTransversalSubspace, witnessRightModal_linearIndependent,
    hS_range, hsup, v_hat, hv_mem, hv_mem, hunit⟩

/-- Concrete `Fin 4`, `q = 3` benchmark for the quotient singularity obstruction: a three-input
assignable eigenvector kernel matrix `N₁ : Matrix (Fin 4) (Fin 3) ℂ` and a nontrivial
two-dimensional subspace `S ≤ LinearMap.range N₁.mulVecLin` (`S ≠ ⊥`) contained in
`unperturbedSpan V 0 1` such that every `v_hat ∈ S` produces
`(replacePairCols V 0 1 v_hat (star v_hat)).det = 0`. -/
theorem exists_quotient_singularity_obstruction_fin_four :
    ∃ (V : Matrix (Fin 4) (Fin 4) ℂ) (N₁ : Matrix (Fin 4) (Fin 3) ℂ)
      (S : Submodule ℂ (Fin 4 → ℂ)),
      LinearIndependent ℂ V.col ∧
      S ≤ LinearMap.range N₁.mulVecLin ∧
      S ≠ ⊥ ∧
      S ≤ unperturbedSpan V 0 1 ∧
      ∀ v_hat ∈ S, (replacePairCols V 0 1 v_hat (star v_hat)).det = 0 := by
  let N₁ : Matrix (Fin 4) (Fin 3) ℂ :=
    Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  have hS_range : witnessObstructedSubspace ≤ LinearMap.range N₁.mulVecLin := by
    intro v hv
    refine ⟨![0, v 2, v 3], ?_⟩
    ext r
    fin_cases r
    · simpa [N₁, mulVec, dotProduct, Fin.sum_univ_three] using (show v 0 = 0 from hv.1).symm
    · simpa [N₁, mulVec, dotProduct, Fin.sum_univ_three] using (show v 1 = 0 from hv.2).symm
    · simp [N₁, mulVec, dotProduct, Fin.sum_univ_three]
    · simp [N₁, mulVec, dotProduct, Fin.sum_univ_three]
  have hS_ne_bot : witnessObstructedSubspace ≠ ⊥ := by
    intro hbot
    let e₂ : Fin 4 → ℂ := ![0, 0, 1, 0]
    have he₂ : e₂ ∈ witnessObstructedSubspace := ⟨rfl, rfl⟩
    rw [hbot, Submodule.mem_bot] at he₂
    have h10 := congr_fun he₂ 2
    simp [e₂] at h10
  have hS_le : witnessObstructedSubspace ≤ unperturbedSpan witnessRightModal 0 1 := by
    intro v hv
    have hv_eq : v = v 2 • witnessRightModal.col 2 + v 3 • witnessRightModal.col 3 := by
      ext r
      fin_cases r
      · simp [show v 0 = 0 from hv.1, witnessRightModal, col]
      · simp [show v 1 = 0 from hv.2, witnessRightModal, col]
      · simp [witnessRightModal, col]
      · simp [witnessRightModal, col]
    rw [hv_eq]
    exact (unperturbedSpan witnessRightModal 0 1).add_mem
      ((unperturbedSpan witnessRightModal 0 1).smul_mem (v 2)
        (mem_unperturbedSpan_of_ne witnessRightModal (by decide) (by decide)))
      ((unperturbedSpan witnessRightModal 0 1).smul_mem (v 3)
        (mem_unperturbedSpan_of_ne witnessRightModal (by decide) (by decide)))
  refine ⟨witnessRightModal, N₁, witnessObstructedSubspace, witnessRightModal_linearIndependent,
    hS_range, hS_ne_bot, hS_le, fun v_hat hv ↦ ?_⟩
  exact det_replacePairCols_eq_zero_of_le_unperturbedSpan witnessRightModal 0 1
    (star_mem_unperturbedSpan_of_perm witnessRightModal (Equiv.swap (0 : Fin 4) 1)
      (Equiv.swap_apply_left 0 1) (Equiv.swap_apply_right 0 1) witnessRightModal_conj_cols)
    witnessObstructedSubspace hS_le hv

end ConcreteBenchmarks

end Matrix

end
