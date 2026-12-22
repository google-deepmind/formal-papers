module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Topology.Algebra.Polynomial

/-!
# Complex Uniform Sup-Norm and Polynomial/Rational Minimax Errors

This module defines the uniform supremum norm on subsets of $\mathbb{C}$ together with the
minimax polynomial and type-$(n, n)$ rational best-approximation errors on subsets $K \subseteq
\mathbb{C}$, and establishes their basic algebraic, monotonicity, and scaling APIs alongside
concrete exact and lower-bound witnesses on the closed unit disk.

## Main declarations

* `Complex.supNormOn`, `Complex.supNormOn_def`, `Complex.supNormOn_empty`,
  `Complex.supNormOn_zero`, `Complex.supNormOn_nonneg`, `Complex.norm_le_supNormOn_of_bddAbove`,
  `Complex.norm_le_supNormOn`, `Complex.supNormOn_le`, `Complex.supNormOn_mono`,
  `Complex.supNormOn_mono_of_isCompact`, `Complex.supNormOn_congr`,
  `Complex.supNormOn_add_le_of_bddAbove`, `Complex.supNormOn_add_le`, `Complex.supNormOn_smul`,
  `Complex.supNormOn_neg`: uniform supremum norm on subsets of $\mathbb{C}$.
* `Complex.polyBestError`, `Complex.polyBestError_def`, `Complex.polyBestError_nonneg`,
  `Complex.polyBestError_le_of_poly`, `Complex.polyBestError_le_supNormOn`,
  `Complex.polyBestError_anti`, `Complex.polyBestError_congr`, `Complex.polyBestError_zero`,
  `Complex.polyBestError_empty`, `Complex.polyBestError_eq_zero_of_poly`,
  `Complex.polyBestError_smul`, `Complex.polyBestError_neg`,
  `Complex.polyBestError_add_le_supNormOn`, `Complex.polyBestError_add_le`,
  `Complex.polyBestError_mono_set`: polynomial minimax error $E_n(f, K)$ and basic properties.
* `Complex.ratBestError`, `Complex.ratBestError_def`, `Complex.ratBestError_nonneg`,
  `Complex.ratBestError_le_of_rat`, `Complex.ratBestError_le_polyBestError`,
  `Complex.ratBestError_le_supNormOn`, `Complex.ratBestError_anti`, `Complex.ratBestError_congr`,
  `Complex.ratBestError_zero`, `Complex.ratBestError_empty`, `Complex.ratBestError_eq_zero_of_rat`,
  `Complex.ratBestError_smul`, `Complex.ratBestError_neg`,
  `Complex.ratBestError_add_le_supNormOn`, `Complex.ratBestError_add_le`,
  `Complex.ratBestError_mono_set`: type-$(n, n)$ rational minimax error $E_{n,n}(f, K)$ and basic
  properties.
* `Complex.polyBestError_closedBall_id_zero`, `Complex.polyBestError_closedBall_id_one`,
  `Complex.ratBestError_closedBall_inv_sub_two_one`,
  `Complex.ratBestError_closedBall_inv_sub_two_zero_ge`: concrete positive and negative minimax
  approximation witnesses on $\overline{B(0, 1)}$.

## References

* Lloyd N. Trefethen, *Rational approximation*, arXiv:2501.00902 (2025) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Metric Polynomial Set

namespace Complex

/-! ### 1. Uniform Supremum Norm on Subsets of $\mathbb{C}$ -/

section SupNormOn

/-- Uniform supremum norm $\sup_{z \in K} \|f(z)\|$ of `f : ℂ → ℂ` on a subset `K : Set ℂ`,
totalized to `0` by `sSup` when `K = ∅` or `f` is unbounded on `K`. -/
noncomputable def supNormOn (K : Set ℂ) (f : ℂ → ℂ) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖f z‖) '' K)

/-- Definitional formula for `Complex.supNormOn`. -/
theorem supNormOn_def (K : Set ℂ) (f : ℂ → ℂ) :
    supNormOn K f = sSup ((fun z : ℂ ↦ ‖f z‖) '' K) :=
  rfl

/-- The uniform supremum norm on the empty set vanishes. -/
@[simp, grind =]
theorem supNormOn_empty (f : ℂ → ℂ) : supNormOn ∅ f = 0 := by
  simp [supNormOn_def]

/-- The uniform supremum norm of a function is always nonnegative. -/
theorem supNormOn_nonneg (K : Set ℂ) (f : ℂ → ℂ) : 0 ≤ supNormOn K f :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

/-- Upper bound on `Complex.supNormOn` from a uniform nonnegative pointwise bound on `K`. -/
theorem supNormOn_le {K : Set ℂ} {f : ℂ → ℂ} {C : ℝ}
    (hf : ∀ z ∈ K, ‖f z‖ ≤ C) (hC : 0 ≤ C) : supNormOn K f ≤ C :=
  Real.sSup_le (fun _ ⟨z, hz, hr⟩ ↦ hr ▸ hf z hz) hC

/-- The uniform supremum norm of the zero function vanishes on every set `K`. -/
@[simp, grind =]
theorem supNormOn_zero (K : Set ℂ) : supNormOn K 0 = 0 :=
  le_antisymm (supNormOn_le (fun _ _ ↦ by simp) le_rfl) (supNormOn_nonneg K 0)

/-- Pointwise norm bound by `Complex.supNormOn` assuming boundedness on `K`. -/
theorem norm_le_supNormOn_of_bddAbove {K : Set ℂ} {f : ℂ → ℂ}
    (hbdd : BddAbove ((fun z : ℂ ↦ ‖f z‖) '' K)) {z : ℂ} (hz : z ∈ K) :
    ‖f z‖ ≤ supNormOn K f :=
  le_csSup hbdd ⟨z, hz, rfl⟩

private lemma bddAbove_norm_image_of_isCompact {K : Set ℂ} {f : ℂ → ℂ}
    (hK : IsCompact K) (hf : ContinuousOn f K) :
    BddAbove ((fun z : ℂ ↦ ‖f z‖) '' K) :=
  (hK.image_of_continuousOn hf.norm).bddAbove

/-- Pointwise norm bound by `Complex.supNormOn` for a continuous function on a compact set `K`. -/
theorem norm_le_supNormOn {K : Set ℂ} {f : ℂ → ℂ}
    (hK : IsCompact K) (hf : ContinuousOn f K) {z : ℂ} (hz : z ∈ K) :
    ‖f z‖ ≤ supNormOn K f :=
  norm_le_supNormOn_of_bddAbove (bddAbove_norm_image_of_isCompact hK hf) hz

/-- Set monotonicity of `Complex.supNormOn` assuming boundedness on the larger set `K₂`. -/
theorem supNormOn_mono {K₁ K₂ : Set ℂ} {f : ℂ → ℂ} (hK : K₁ ⊆ K₂)
    (hbdd : BddAbove ((fun z : ℂ ↦ ‖f z‖) '' K₂)) :
    supNormOn K₁ f ≤ supNormOn K₂ f :=
  supNormOn_le (fun _ hz ↦ norm_le_supNormOn_of_bddAbove hbdd (hK hz)) (supNormOn_nonneg K₂ f)

/-- Set monotonicity of `Complex.supNormOn` for a continuous function on a compact superset `K₂`. -/
theorem supNormOn_mono_of_isCompact {K₁ K₂ : Set ℂ} {f : ℂ → ℂ} (hK : K₁ ⊆ K₂)
    (hK₂ : IsCompact K₂) (hf : ContinuousOn f K₂) :
    supNormOn K₁ f ≤ supNormOn K₂ f :=
  supNormOn_mono hK (bddAbove_norm_image_of_isCompact hK₂ hf)

/-- Congruence of `Complex.supNormOn` under pointwise equality on `K`. -/
theorem supNormOn_congr {K : Set ℂ} {f g : ℂ → ℂ} (h : EqOn f g K) :
    supNormOn K f = supNormOn K g := by
  rw [supNormOn_def, supNormOn_def, Set.image_congr fun z hz ↦ congrArg norm (h hz)]

/-- Triangle inequality for `Complex.supNormOn` assuming boundedness of `f` and `g` on `K`. -/
theorem supNormOn_add_le_of_bddAbove {K : Set ℂ} {f g : ℂ → ℂ}
    (hf : BddAbove ((fun z : ℂ ↦ ‖f z‖) '' K))
    (hg : BddAbove ((fun z : ℂ ↦ ‖g z‖) '' K)) :
    supNormOn K (f + g) ≤ supNormOn K f + supNormOn K g :=
  supNormOn_le
    (fun z hz ↦ (norm_add_le (f z) (g z)).trans
      (add_le_add (norm_le_supNormOn_of_bddAbove hf hz)
        (norm_le_supNormOn_of_bddAbove hg hz)))
    (add_nonneg (supNormOn_nonneg K f) (supNormOn_nonneg K g))

/-- Triangle inequality for `Complex.supNormOn` for continuous functions on a compact set `K`. -/
theorem supNormOn_add_le {K : Set ℂ} {f g : ℂ → ℂ}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    supNormOn K (f + g) ≤ supNormOn K f + supNormOn K g :=
  supNormOn_add_le_of_bddAbove
    (bddAbove_norm_image_of_isCompact hK hf)
    (bddAbove_norm_image_of_isCompact hK hg)

private lemma supNormOn_smul_le (K : Set ℂ) (c : ℂ) (f : ℂ → ℂ) :
    supNormOn K (c • f) ≤ ‖c‖ * supNormOn K f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · by_cases hbdd : BddAbove ((fun z : ℂ ↦ ‖f z‖) '' K)
    · refine supNormOn_le (fun z hz ↦ ?_) (mul_nonneg (norm_nonneg c) (supNormOn_nonneg K f))
      simpa [Pi.smul_apply, smul_eq_mul, norm_mul] using
        mul_le_mul_of_nonneg_left (norm_le_supNormOn_of_bddAbove hbdd hz) (norm_nonneg c)
    · have hnb : ¬ BddAbove ((fun z : ℂ ↦ ‖(c • f) z‖) '' K) := by
        intro ⟨M, hM⟩
        apply hbdd
        refine ⟨M / ‖c‖, fun _ ⟨w, hw, hr⟩ ↦ ?_⟩
        rw [← hr, le_div_iff₀' (norm_pos_iff.mpr hc)]
        simpa [Pi.smul_apply, smul_eq_mul, norm_mul] using hM ⟨w, hw, rfl⟩
      rw [supNormOn_def, supNormOn_def, Real.sSup_of_not_bddAbove hnb,
        Real.sSup_of_not_bddAbove hbdd, mul_zero]

/-- Positive homogeneity of `Complex.supNormOn` under scalar multiplication by `c : ℂ`. -/
theorem supNormOn_smul (K : Set ℂ) (c : ℂ) (f : ℂ → ℂ) :
    supNormOn K (c • f) = ‖c‖ * supNormOn K f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · refine le_antisymm (supNormOn_smul_le K c f) ?_
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hinv := supNormOn_smul_le K c⁻¹ (c • f)
    rw [inv_smul_smul₀ hc, norm_inv] at hinv
    have hmul := mul_le_mul_of_nonneg_left hinv hc_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hmul

/-- Symmetry of `Complex.supNormOn` under negation. -/
theorem supNormOn_neg (K : Set ℂ) (f : ℂ → ℂ) : supNormOn K (-f) = supNormOn K f := by
  rw [supNormOn_def, supNormOn_def]
  simp only [Pi.neg_apply, norm_neg]

end SupNormOn

/-! ### 2. Polynomial Minimax Approximation Error -/

section PolyBestError

/-- Polynomial minimax best-approximation error $E_n(f, K)$ on `K : Set ℂ` by complex polynomials
of degree at most `n`. -/
noncomputable def polyBestError (K : Set ℂ) (n : ℕ) (f : ℂ → ℂ) : ℝ :=
  sInf { e : ℝ | ∃ p : ℂ[X], p.natDegree ≤ n ∧ e = supNormOn K (fun z ↦ f z - p.eval z) }

/-- Definitional formula for `Complex.polyBestError`. -/
theorem polyBestError_def (K : Set ℂ) (n : ℕ) (f : ℂ → ℂ) :
    polyBestError K n f =
      sInf { e : ℝ | ∃ p : ℂ[X], p.natDegree ≤ n ∧
        e = supNormOn K (fun z ↦ f z - p.eval z) } :=
  rfl

/-- The polynomial minimax error is always nonnegative. -/
theorem polyBestError_nonneg (K : Set ℂ) (n : ℕ) (f : ℂ → ℂ) :
    0 ≤ polyBestError K n f :=
  Real.sInf_nonneg fun _ ⟨_, _, he⟩ ↦ he ▸ supNormOn_nonneg K _

/-- Every polynomial `p` of degree at most `n` gives an upper bound on `Complex.polyBestError`. -/
theorem polyBestError_le_of_poly {K : Set ℂ} {n : ℕ} {f : ℂ → ℂ}
    (p : ℂ[X]) (hp : p.natDegree ≤ n) :
    polyBestError K n f ≤ supNormOn K (fun z ↦ f z - p.eval z) :=
  csInf_le ⟨0, fun _ ⟨_, _, he⟩ ↦ he ▸ supNormOn_nonneg K _⟩ ⟨p, hp, rfl⟩

/-- The polynomial minimax error is bounded above by the uniform norm of `f` on `K`
(via the zero polynomial approximant). -/
theorem polyBestError_le_supNormOn (K : Set ℂ) (n : ℕ) (f : ℂ → ℂ) :
    polyBestError K n f ≤ supNormOn K f := by
  simpa using polyBestError_le_of_poly (K := K) (n := n) (f := f) 0 (Nat.zero_le n)

/-- Antitonicity of `Complex.polyBestError` in the degree bound `n`. -/
theorem polyBestError_anti {K : Set ℂ} {m n : ℕ} {f : ℂ → ℂ} (hmn : m ≤ n) :
    polyBestError K n f ≤ polyBestError K m f :=
  csInf_le_csInf
    ⟨0, fun _ ⟨_, _, he⟩ ↦ he ▸ supNormOn_nonneg K _⟩
    ⟨supNormOn K f, 0, Nat.zero_le m, by simp⟩
    fun _ ⟨p, hp, he⟩ ↦ ⟨p, hp.trans hmn, he⟩

/-- Congruence of `Complex.polyBestError` under pointwise equality on `K`. -/
theorem polyBestError_congr {K : Set ℂ} {n : ℕ} {f g : ℂ → ℂ} (h : EqOn f g K) :
    polyBestError K n f = polyBestError K n g := by
  simp only [polyBestError_def]
  congr 1
  ext e
  constructor <;> rintro ⟨p, hp, rfl⟩ <;> refine ⟨p, hp, ?_⟩
  · exact supNormOn_congr fun z hz ↦ by simp [h hz]
  · exact supNormOn_congr fun z hz ↦ by simp [h hz]

/-- The polynomial minimax error of the zero function vanishes. -/
@[simp, grind =]
theorem polyBestError_zero (K : Set ℂ) (n : ℕ) : polyBestError K n 0 = 0 :=
  le_antisymm ((polyBestError_le_supNormOn K n 0).trans (by simp))
    (polyBestError_nonneg K n 0)

/-- The polynomial minimax error on the empty set vanishes. -/
@[simp, grind =]
theorem polyBestError_empty (n : ℕ) (f : ℂ → ℂ) : polyBestError ∅ n f = 0 :=
  le_antisymm ((polyBestError_le_supNormOn ∅ n f).trans (by simp))
    (polyBestError_nonneg ∅ n f)

/-- If `f` agrees on `K` with a polynomial of degree at most `n`, its minimax error vanishes. -/
theorem polyBestError_eq_zero_of_poly {K : Set ℂ} {n : ℕ} {f : ℂ → ℂ}
    (p : ℂ[X]) (hp : p.natDegree ≤ n) (hf : EqOn f (fun z ↦ p.eval z) K) :
    polyBestError K n f = 0 := by
  refine le_antisymm ?_ (polyBestError_nonneg K n f)
  calc
    polyBestError K n f ≤ supNormOn K (fun z ↦ f z - p.eval z) :=
      polyBestError_le_of_poly p hp
    _ = supNormOn K 0 := supNormOn_congr fun z hz ↦ by simp [hf hz]
    _ = 0 := supNormOn_zero K

private lemma polyBestError_smul_le (K : Set ℂ) (n : ℕ) (c : ℂ) (f : ℂ → ℂ) :
    polyBestError K n (c • f) ≤ ‖c‖ * polyBestError K n f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    rw [← div_le_iff₀' hc_pos]
    refine le_csInf ⟨supNormOn K f, 0, Nat.zero_le n, by simp⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    rw [div_le_iff₀' hc_pos]
    calc
      polyBestError K n (c • f) ≤ supNormOn K (fun z ↦ (c • f) z - (C c * p).eval z) :=
        polyBestError_le_of_poly (C c * p) ((natDegree_C_mul_le c p).trans hp)
      _ = supNormOn K (c • (fun z ↦ f z - p.eval z)) :=
        supNormOn_congr fun z _ ↦ by
          simp [Pi.smul_apply, smul_eq_mul, mul_sub]
      _ = ‖c‖ * supNormOn K (fun z ↦ f z - p.eval z) := supNormOn_smul K c _

/-- Positive homogeneity of `Complex.polyBestError` under scalar multiplication by `c : ℂ`. -/
theorem polyBestError_smul (K : Set ℂ) (n : ℕ) (c : ℂ) (f : ℂ → ℂ) :
    polyBestError K n (c • f) = ‖c‖ * polyBestError K n f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · refine le_antisymm (polyBestError_smul_le K n c f) ?_
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hinv := polyBestError_smul_le K n c⁻¹ (c • f)
    rw [inv_smul_smul₀ hc, norm_inv] at hinv
    have hmul := mul_le_mul_of_nonneg_left hinv hc_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hmul

/-- Symmetry of `Complex.polyBestError` under negation. -/
theorem polyBestError_neg (K : Set ℂ) (n : ℕ) (f : ℂ → ℂ) :
    polyBestError K n (-f) = polyBestError K n f := by
  simpa [neg_one_smul] using polyBestError_smul K n (-1) f

/-- Perturbation bound for `Complex.polyBestError` by `Complex.supNormOn` on a compact set `K`. -/
theorem polyBestError_add_le_supNormOn {K : Set ℂ} {n : ℕ} {f g : ℂ → ℂ}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    polyBestError K n (f + g) ≤ polyBestError K n f + supNormOn K g := by
  rw [← sub_le_iff_le_add]
  refine le_csInf ⟨supNormOn K f, 0, Nat.zero_le n, by simp⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [sub_le_iff_le_add]
  have hfp : ContinuousOn (fun z ↦ f z - p.eval z) K := hf.sub p.continuous.continuousOn
  calc
    polyBestError K n (f + g) ≤ supNormOn K (fun z ↦ (f + g) z - p.eval z) :=
      polyBestError_le_of_poly p hp
    _ = supNormOn K ((fun z ↦ f z - p.eval z) + g) :=
      supNormOn_congr fun z _ ↦ by simp [Pi.add_apply]; ring
    _ ≤ supNormOn K (fun z ↦ f z - p.eval z) + supNormOn K g :=
      supNormOn_add_le hK hfp hg

/-- Subadditivity of `Complex.polyBestError` at combined degree `m + n` for continuous functions on
a compact set `K`. -/
theorem polyBestError_add_le {K : Set ℂ} {m n : ℕ} {f g : ℂ → ℂ}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    polyBestError K (m + n) (f + g) ≤ polyBestError K m f + polyBestError K n g := by
  rw [← sub_le_iff_le_add]
  refine le_csInf ⟨supNormOn K f, 0, Nat.zero_le m, by simp⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  refine le_csInf ⟨supNormOn K g, 0, Nat.zero_le n, by simp⟩ ?_
  rintro _ ⟨q, hq, rfl⟩
  rw [sub_le_iff_le_add']
  have hpq : (p + q).natDegree ≤ m + n :=
    (natDegree_add_le p q).trans (max_le (hp.trans (Nat.le_add_right m n))
      (hq.trans (Nat.le_add_left n m)))
  have hfp : ContinuousOn (fun z ↦ f z - p.eval z) K := hf.sub p.continuous.continuousOn
  have hgq : ContinuousOn (fun z ↦ g z - q.eval z) K := hg.sub q.continuous.continuousOn
  calc
    polyBestError K (m + n) (f + g)
        ≤ supNormOn K (fun z ↦ (f + g) z - (p + q).eval z) :=
      polyBestError_le_of_poly (p + q) hpq
    _ = supNormOn K ((fun z ↦ f z - p.eval z) + (fun z ↦ g z - q.eval z)) :=
      supNormOn_congr fun z _ ↦ by simp [Pi.add_apply]; ring
    _ ≤ supNormOn K (fun z ↦ f z - p.eval z) + supNormOn K (fun z ↦ g z - q.eval z) :=
      supNormOn_add_le hK hfp hgq

/-- Set monotonicity of `Complex.polyBestError` for a continuous function on a compact superset
`K₂`. -/
theorem polyBestError_mono_set {K₁ K₂ : Set ℂ} {n : ℕ} {f : ℂ → ℂ}
    (hK : K₁ ⊆ K₂) (hK₂ : IsCompact K₂) (hf : ContinuousOn f K₂) :
    polyBestError K₁ n f ≤ polyBestError K₂ n f := by
  refine le_csInf ⟨supNormOn K₂ f, 0, Nat.zero_le n, by simp⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  exact (polyBestError_le_of_poly p hp).trans
    (supNormOn_mono_of_isCompact hK hK₂ (hf.sub p.continuous.continuousOn))

end PolyBestError

/-! ### 3. Type-$(n, n)$ Rational Minimax Approximation Error -/

section RatBestError

/-- Type-$(n, n)$ rational minimax best-approximation error $E_{n,n}(f, K)$ on `K : Set ℂ` by
quotients `p / q` of complex polynomials of degree at most `n` with `q ≠ 0` and `q.eval z ≠ 0` on
`K`. -/
noncomputable def ratBestError (K : Set ℂ) (n : ℕ) (f : ℂ → ℂ) : ℝ :=
  sInf { e : ℝ | ∃ p q : ℂ[X], p.natDegree ≤ n ∧ q.natDegree ≤ n ∧ q ≠ 0 ∧
    (∀ z ∈ K, q.eval z ≠ 0) ∧ e = supNormOn K (fun z ↦ f z - p.eval z / q.eval z) }

/-- Definitional formula for `Complex.ratBestError`. -/
theorem ratBestError_def (K : Set ℂ) (n : ℕ) (f : ℂ → ℂ) :
    ratBestError K n f =
      sInf { e : ℝ | ∃ p q : ℂ[X], p.natDegree ≤ n ∧ q.natDegree ≤ n ∧ q ≠ 0 ∧
        (∀ z ∈ K, q.eval z ≠ 0) ∧
        e = supNormOn K (fun z ↦ f z - p.eval z / q.eval z) } :=
  rfl

/-- The rational minimax error is always nonnegative. -/
theorem ratBestError_nonneg (K : Set ℂ) (n : ℕ) (f : ℂ → ℂ) :
    0 ≤ ratBestError K n f :=
  Real.sInf_nonneg fun _ ⟨_, _, _, _, _, _, he⟩ ↦ he ▸ supNormOn_nonneg K _

/-- Every pole-free type-$(n, n)$ rational function `p / q` on `K` gives an upper bound on
`Complex.ratBestError`. -/
theorem ratBestError_le_of_rat {K : Set ℂ} {n : ℕ} {f : ℂ → ℂ}
    (p q : ℂ[X]) (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) (hq0 : q ≠ 0)
    (hqK : ∀ z ∈ K, q.eval z ≠ 0) :
    ratBestError K n f ≤ supNormOn K (fun z ↦ f z - p.eval z / q.eval z) :=
  csInf_le ⟨0, fun _ ⟨_, _, _, _, _, _, he⟩ ↦ he ▸ supNormOn_nonneg K _⟩
    ⟨p, q, hp, hq, hq0, hqK, rfl⟩

/-- The type-$(n, n)$ rational minimax error is bounded above by the degree-`n` polynomial minimax
error. -/
theorem ratBestError_le_polyBestError (K : Set ℂ) (n : ℕ) (f : ℂ → ℂ) :
    ratBestError K n f ≤ polyBestError K n f := by
  refine le_csInf ⟨supNormOn K f, 0, Nat.zero_le n, by simp⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  simpa using ratBestError_le_of_rat (K := K) (n := n) (f := f)
    p 1 hp (by simp) one_ne_zero (fun _ _ ↦ by simp)

/-- The rational minimax error is bounded above by the uniform norm of `f` on `K`. -/
theorem ratBestError_le_supNormOn (K : Set ℂ) (n : ℕ) (f : ℂ → ℂ) :
    ratBestError K n f ≤ supNormOn K f :=
  (ratBestError_le_polyBestError K n f).trans (polyBestError_le_supNormOn K n f)

/-- Antitonicity of `Complex.ratBestError` in the degree bound `n`. -/
theorem ratBestError_anti {K : Set ℂ} {m n : ℕ} {f : ℂ → ℂ} (hmn : m ≤ n) :
    ratBestError K n f ≤ ratBestError K m f :=
  csInf_le_csInf
    ⟨0, fun _ ⟨_, _, _, _, _, _, he⟩ ↦ he ▸ supNormOn_nonneg K _⟩
    ⟨supNormOn K f, 0, 1, Nat.zero_le m, by simp, one_ne_zero, fun _ _ ↦ by simp, by simp⟩
    fun _ ⟨p, q, hp, hq, hq0, hqK, he⟩ ↦ ⟨p, q, hp.trans hmn, hq.trans hmn, hq0, hqK, he⟩

/-- Congruence of `Complex.ratBestError` under pointwise equality on `K`. -/
theorem ratBestError_congr {K : Set ℂ} {n : ℕ} {f g : ℂ → ℂ} (h : EqOn f g K) :
    ratBestError K n f = ratBestError K n g := by
  simp only [ratBestError_def]
  congr 1
  ext e
  constructor <;> rintro ⟨p, q, hp, hq, hq0, hqK, rfl⟩ <;>
    refine ⟨p, q, hp, hq, hq0, hqK, ?_⟩
  · exact supNormOn_congr fun z hz ↦ by simp [h hz]
  · exact supNormOn_congr fun z hz ↦ by simp [h hz]

/-- The rational minimax error of the zero function vanishes. -/
@[simp, grind =]
theorem ratBestError_zero (K : Set ℂ) (n : ℕ) : ratBestError K n 0 = 0 :=
  le_antisymm ((ratBestError_le_supNormOn K n 0).trans (by simp))
    (ratBestError_nonneg K n 0)

/-- The rational minimax error on the empty set vanishes. -/
@[simp, grind =]
theorem ratBestError_empty (n : ℕ) (f : ℂ → ℂ) : ratBestError ∅ n f = 0 :=
  le_antisymm ((ratBestError_le_supNormOn ∅ n f).trans (by simp))
    (ratBestError_nonneg ∅ n f)

/-- If `f` agrees on `K` with a pole-free type-$(n, n)$ rational function `p / q`, its rational
minimax error vanishes. -/
theorem ratBestError_eq_zero_of_rat {K : Set ℂ} {n : ℕ} {f : ℂ → ℂ}
    (p q : ℂ[X]) (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) (hq0 : q ≠ 0)
    (hqK : ∀ z ∈ K, q.eval z ≠ 0) (hf : EqOn f (fun z ↦ p.eval z / q.eval z) K) :
    ratBestError K n f = 0 := by
  refine le_antisymm ?_ (ratBestError_nonneg K n f)
  calc
    ratBestError K n f ≤ supNormOn K (fun z ↦ f z - p.eval z / q.eval z) :=
      ratBestError_le_of_rat p q hp hq hq0 hqK
    _ = supNormOn K 0 := supNormOn_congr fun z hz ↦ by simp [hf hz]
    _ = 0 := supNormOn_zero K

private lemma ratBestError_smul_le (K : Set ℂ) (n : ℕ) (c : ℂ) (f : ℂ → ℂ) :
    ratBestError K n (c • f) ≤ ‖c‖ * ratBestError K n f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    rw [← div_le_iff₀' hc_pos]
    refine le_csInf
      ⟨supNormOn K f, 0, 1, Nat.zero_le n, by simp, one_ne_zero, fun _ _ ↦ by simp, by simp⟩ ?_
    rintro _ ⟨p, q, hp, hq, hq0, hqK, rfl⟩
    rw [div_le_iff₀' hc_pos]
    calc
      ratBestError K n (c • f)
          ≤ supNormOn K (fun z ↦ (c • f) z - (C c * p).eval z / q.eval z) :=
        ratBestError_le_of_rat (C c * p) q ((natDegree_C_mul_le c p).trans hp) hq hq0 hqK
      _ = supNormOn K (c • (fun z ↦ f z - p.eval z / q.eval z)) :=
        supNormOn_congr fun z _ ↦ by
          simp [Pi.smul_apply, smul_eq_mul, mul_div_assoc, mul_sub]
      _ = ‖c‖ * supNormOn K (fun z ↦ f z - p.eval z / q.eval z) := supNormOn_smul K c _

/-- Positive homogeneity of `Complex.ratBestError` under scalar multiplication by `c : ℂ`. -/
theorem ratBestError_smul (K : Set ℂ) (n : ℕ) (c : ℂ) (f : ℂ → ℂ) :
    ratBestError K n (c • f) = ‖c‖ * ratBestError K n f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · refine le_antisymm (ratBestError_smul_le K n c f) ?_
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hinv := ratBestError_smul_le K n c⁻¹ (c • f)
    rw [inv_smul_smul₀ hc, norm_inv] at hinv
    have hmul := mul_le_mul_of_nonneg_left hinv hc_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hmul

/-- Symmetry of `Complex.ratBestError` under negation. -/
theorem ratBestError_neg (K : Set ℂ) (n : ℕ) (f : ℂ → ℂ) :
    ratBestError K n (-f) = ratBestError K n f := by
  simpa [neg_one_smul] using ratBestError_smul K n (-1) f

/-- Perturbation bound for `Complex.ratBestError` by `Complex.supNormOn` on a compact set `K`. -/
theorem ratBestError_add_le_supNormOn {K : Set ℂ} {n : ℕ} {f g : ℂ → ℂ}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    ratBestError K n (f + g) ≤ ratBestError K n f + supNormOn K g := by
  rw [← sub_le_iff_le_add]
  refine le_csInf
    ⟨supNormOn K f, 0, 1, Nat.zero_le n, by simp, one_ne_zero, fun _ _ ↦ by simp, by simp⟩ ?_
  rintro _ ⟨p, q, hp, hq, hq0, hqK, rfl⟩
  rw [sub_le_iff_le_add]
  have hfp : ContinuousOn (fun z ↦ f z - p.eval z / q.eval z) K :=
    hf.sub (p.continuous.continuousOn.div q.continuous.continuousOn hqK)
  calc
    ratBestError K n (f + g) ≤ supNormOn K (fun z ↦ (f + g) z - p.eval z / q.eval z) :=
      ratBestError_le_of_rat p q hp hq hq0 hqK
    _ = supNormOn K ((fun z ↦ f z - p.eval z / q.eval z) + g) :=
      supNormOn_congr fun z _ ↦ by simp [Pi.add_apply]; ring
    _ ≤ supNormOn K (fun z ↦ f z - p.eval z / q.eval z) + supNormOn K g :=
      supNormOn_add_le hK hfp hg

/-- Subadditivity of `Complex.ratBestError` at combined degree `m + n` for continuous functions on
a compact set `K`. -/
theorem ratBestError_add_le {K : Set ℂ} {m n : ℕ} {f g : ℂ → ℂ}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    ratBestError K (m + n) (f + g) ≤ ratBestError K m f + ratBestError K n g := by
  rw [← sub_le_iff_le_add]
  refine le_csInf
    ⟨supNormOn K f, 0, 1, Nat.zero_le m, by simp, one_ne_zero, fun _ _ ↦ by simp, by simp⟩ ?_
  rintro _ ⟨p₁, q₁, hp₁, hq₁, hq₁0, hq₁K, rfl⟩
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  refine le_csInf
    ⟨supNormOn K g, 0, 1, Nat.zero_le n, by simp, one_ne_zero, fun _ _ ↦ by simp, by simp⟩ ?_
  rintro _ ⟨p₂, q₂, hp₂, hq₂, hq₂0, hq₂K, rfl⟩
  rw [sub_le_iff_le_add']
  have hp_deg : (p₁ * q₂ + p₂ * q₁).natDegree ≤ m + n := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (add_le_add hp₁ hq₂)
    · exact natDegree_mul_le.trans (by rw [add_comm m n]; exact add_le_add hp₂ hq₁)
  have hq_deg : (q₁ * q₂).natDegree ≤ m + n :=
    natDegree_mul_le.trans (add_le_add hq₁ hq₂)
  have hq_ne : q₁ * q₂ ≠ 0 := mul_ne_zero hq₁0 hq₂0
  have hq_K : ∀ z ∈ K, (q₁ * q₂).eval z ≠ 0 := fun z hz ↦ by
    rw [eval_mul]
    exact mul_ne_zero (hq₁K z hz) (hq₂K z hz)
  have hf₁ : ContinuousOn (fun z ↦ f z - p₁.eval z / q₁.eval z) K :=
    hf.sub (p₁.continuous.continuousOn.div q₁.continuous.continuousOn hq₁K)
  have hg₂ : ContinuousOn (fun z ↦ g z - p₂.eval z / q₂.eval z) K :=
    hg.sub (p₂.continuous.continuousOn.div q₂.continuous.continuousOn hq₂K)
  calc
    ratBestError K (m + n) (f + g)
        ≤ supNormOn K (fun z ↦ (f + g) z - (p₁ * q₂ + p₂ * q₁).eval z / (q₁ * q₂).eval z) :=
      ratBestError_le_of_rat (p₁ * q₂ + p₂ * q₁) (q₁ * q₂) hp_deg hq_deg hq_ne hq_K
    _ = supNormOn K ((fun z ↦ f z - p₁.eval z / q₁.eval z) +
          (fun z ↦ g z - p₂.eval z / q₂.eval z)) :=
      supNormOn_congr fun z hz ↦ by
        have h1 : q₁.eval z ≠ 0 := hq₁K z hz
        have h2 : q₂.eval z ≠ 0 := hq₂K z hz
        simp only [Pi.add_apply, eval_add, eval_mul]
        field_simp [h1, h2]
        ring
    _ ≤ supNormOn K (fun z ↦ f z - p₁.eval z / q₁.eval z) +
          supNormOn K (fun z ↦ g z - p₂.eval z / q₂.eval z) :=
      supNormOn_add_le hK hf₁ hg₂

/-- Set monotonicity of `Complex.ratBestError` for a continuous function on a compact superset
`K₂`. -/
theorem ratBestError_mono_set {K₁ K₂ : Set ℂ} {n : ℕ} {f : ℂ → ℂ}
    (hK : K₁ ⊆ K₂) (hK₂ : IsCompact K₂) (hf : ContinuousOn f K₂) :
    ratBestError K₁ n f ≤ ratBestError K₂ n f := by
  refine le_csInf
    ⟨supNormOn K₂ f, 0, 1, Nat.zero_le n, by simp, one_ne_zero, fun _ _ ↦ by simp, by simp⟩ ?_
  rintro _ ⟨p, q, hp, hq, hq0, hqK₂, rfl⟩
  have hqK₁ : ∀ z ∈ K₁, q.eval z ≠ 0 := fun z hz ↦ hqK₂ z (hK hz)
  have hcont : ContinuousOn (fun z ↦ f z - p.eval z / q.eval z) K₂ :=
    hf.sub (p.continuous.continuousOn.div q.continuous.continuousOn hqK₂)
  exact (ratBestError_le_of_rat p q hp hq hq0 hqK₁).trans
    (supNormOn_mono_of_isCompact hK hK₂ hcont)

end RatBestError

/-! ### 4. Concrete Positive and Negative Witnesses on the Closed Unit Disk -/

section Witnesses

private lemma half_norm_sub_le_supNormOn_sub_const {K : Set ℂ} {f : ℂ → ℂ}
    (hK : IsCompact K) (hf : ContinuousOn f K) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ K) (hz₂ : z₂ ∈ K)
    (c : ℂ) :
    ‖f z₁ - f z₂‖ / 2 ≤ supNormOn K (fun z ↦ f z - c) := by
  have hcont : ContinuousOn (fun z ↦ f z - c) K := hf.sub continuousOn_const
  have h1 : ‖f z₁ - c‖ ≤ supNormOn K (fun z ↦ f z - c) := norm_le_supNormOn hK hcont hz₁
  have h2 : ‖f z₂ - c‖ ≤ supNormOn K (fun z ↦ f z - c) := norm_le_supNormOn hK hcont hz₂
  have htri : ‖f z₁ - f z₂‖ ≤ 2 * supNormOn K (fun z ↦ f z - c) := by
    calc
      ‖f z₁ - f z₂‖ = ‖(f z₁ - c) - (f z₂ - c)‖ := by ring_nf
      _ ≤ ‖f z₁ - c‖ + ‖f z₂ - c‖ := norm_sub_le _ _
      _ ≤ supNormOn K (fun z ↦ f z - c) + supNormOn K (fun z ↦ f z - c) := add_le_add h1 h2
      _ = 2 * supNormOn K (fun z ↦ f z - c) := by ring
  linarith

/-- On the closed unit disk, the degree-`0` polynomial minimax error of $z \mapsto z$ equals `1`. -/
theorem polyBestError_closedBall_id_zero :
    polyBestError (closedBall 0 1) 0 (fun z ↦ z) = 1 := by
  refine le_antisymm ?_ ?_
  · calc
      polyBestError (closedBall 0 1) 0 (fun z ↦ z)
          ≤ supNormOn (closedBall 0 1) (fun z ↦ z) :=
        polyBestError_le_supNormOn (closedBall 0 1) 0 (fun z ↦ z)
      _ ≤ 1 := supNormOn_le (fun z hz ↦ by simpa [mem_closedBall, dist_zero_right] using hz)
        zero_le_one
  · refine le_csInf ⟨supNormOn (closedBall 0 1) (fun z ↦ z), 0, le_rfl, by simp⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    rw [eq_C_of_natDegree_le_zero hp]
    simp only [eval_C]
    have h := half_norm_sub_le_supNormOn_sub_const (f := fun z : ℂ ↦ z)
      (isCompact_closedBall (0 : ℂ) 1) continuousOn_id (z₁ := (1 : ℂ)) (z₂ := (-1 : ℂ))
      (by simp [mem_closedBall, dist_zero_right])
      (by simp [mem_closedBall, dist_zero_right]) (p.coeff 0)
    have hdiff : ‖(1 : ℂ) - (-1 : ℂ)‖ = 2 := by
      rw [show (1 : ℂ) - (-1 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
      norm_num
    rw [hdiff] at h
    linarith

/-- On the closed unit disk, the degree-`1` polynomial minimax error of $z \mapsto z$ vanishes. -/
theorem polyBestError_closedBall_id_one :
    polyBestError (closedBall 0 1) 1 (fun z ↦ z) = 0 :=
  polyBestError_eq_zero_of_poly X (by simp) fun z _ ↦ by simp

private lemma sub_two_ne_zero_of_mem_closedBall {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    z - 2 ≠ 0 := by
  intro h0
  have hz1 : ‖z‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hz
  have hz2 : z = 2 := sub_eq_zero.mp h0
  subst hz2
  norm_num at hz1

/-- On the closed unit disk, the degree-`1` rational minimax error of $z \mapsto (z - 2)^{-1}$
vanishes. -/
theorem ratBestError_closedBall_inv_sub_two_one :
    ratBestError (closedBall 0 1) 1 (fun z ↦ (z - 2)⁻¹) = 0 := by
  refine ratBestError_eq_zero_of_rat 1 (X - C 2) (by simp) (by simp)
    (X_sub_C_ne_zero 2) ?_ ?_
  · intro z hz heq
    exact sub_two_ne_zero_of_mem_closedBall hz (by simpa using heq)
  · intro z _
    simp [one_div]

/-- On the closed unit disk, the degree-`0` rational minimax error of $z \mapsto (z - 2)^{-1}$ is
at least `1 / 3`. -/
theorem ratBestError_closedBall_inv_sub_two_zero_ge :
    1 / 3 ≤ ratBestError (closedBall 0 1) 0 (fun z ↦ (z - 2)⁻¹) := by
  refine le_csInf
    ⟨supNormOn (closedBall 0 1) (fun z ↦ (z - 2)⁻¹), 0, 1, le_rfl, by simp,
      one_ne_zero, fun _ _ ↦ by simp, by simp⟩ ?_
  rintro _ ⟨p, q, hp, hq, _, _, rfl⟩
  rw [eq_C_of_natDegree_le_zero hp, eq_C_of_natDegree_le_zero hq]
  simp only [eval_C]
  have hcont : ContinuousOn (fun z : ℂ ↦ (z - 2)⁻¹) (closedBall 0 1) :=
    (continuousOn_id.sub continuousOn_const).inv₀ fun _ hz ↦ sub_two_ne_zero_of_mem_closedBall hz
  have h := half_norm_sub_le_supNormOn_sub_const (isCompact_closedBall (0 : ℂ) 1) hcont
    (z₁ := (1 : ℂ)) (z₂ := (-1 : ℂ))
    (by simp [mem_closedBall, dist_zero_right])
    (by simp [mem_closedBall, dist_zero_right]) (p.coeff 0 / q.coeff 0)
  have hdiff : ‖((1 : ℂ) - 2)⁻¹ - ((-1 : ℂ) - 2)⁻¹‖ = 2 / 3 := by
    rw [show ((1 : ℂ) - 2)⁻¹ - ((-1 : ℂ) - 2)⁻¹ = ((-2 / 3 : ℝ) : ℂ) by norm_num,
      Complex.norm_real]
    norm_num
  rw [hdiff] at h
  linarith

end Witnesses

end Complex
