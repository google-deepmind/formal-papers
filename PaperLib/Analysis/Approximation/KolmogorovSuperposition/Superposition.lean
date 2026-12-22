module

public import PaperLib.Analysis.Approximation.KolmogorovSuperposition.Defs

import PaperLib.Analysis.Approximation.KolmogorovSuperposition.ContractionSeries
import PaperLib.Analysis.Approximation.KolmogorovSuperposition.GridSeparation
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.TietzeExtension

/-!
# The Kolmogorov–Arnold Superposition Theorem and Dense Dictionary Approximation

This module proves the Kolmogorov–Arnold–Lorentz–Kahane superposition theorem unconditionally under
standard Lean axioms on `C(Fin d → I, ℝ)` (`I := unitInterval = Set.Icc (0 : ℝ) 1`) for arbitrary
dimension `d : ℕ` — including the factored Lorentz–Kahane single-outer form with universal monotone
`[0, 1]`-valued inner profiles `ψ₀ : Fin (2 * d + 1) → C(I, ℝ)` and positive weights
`μ : Fin d → ℝ` summing to at most `1` — together with its affine rescalings to cubes `[a, b]^d`
and arbitrary compact boxes `∏ p, [a p, b p]`, its Tietze extension to finite families of
continuous functions on arbitrary compact sets `K ⊆ ℝ^d`, its real-domain extension on `[0, 1]^d`,
and the universal uniform approximation corollary for locally uniformly dense univariate function
classes `S : Set (ℝ → ℝ)`.

The proof combines the Baire-category multi-scale shifted-grid separation theorem of
`PaperLib.Analysis.Approximation.KolmogorovSuperposition.GridSeparation` with the metric
`infDist` interpolation and uniform geometric-series iteration engine of
`PaperLib.Analysis.Approximation.KolmogorovSuperposition.ContractionSeries`.

## Main declarations

* `ContinuousMap.exists_factored_kolmogorovSuperposition`: Lorentz–Kahane factored single-outer
  Kolmogorov–Arnold superposition theorem on `C(Fin d → I, ℝ)` for every `d : ℕ`.
* `ContinuousMap.exists_universal_inner_kolmogorovSuperposition`: for every `d : ℕ`, there exist
  `(2 * d + 1) * d` monotone continuous inner coordinate functions
  `φ : Fin (2 * d + 1) → Fin d → C(I, ℝ)` (independent of `f`) such that every continuous function
  `f : C(Fin d → I, ℝ)` admits `2 * d + 1` continuous outer functions
  `Φ : Fin (2 * d + 1) → C(ℝ, ℝ)` satisfying `f = kolmogorovSuperposition Φ φ`.
* `ContinuousMap.kolmogorov_arnold_superposition`: for every `d : ℕ` and every continuous function
  `f : C(Fin d → I, ℝ)`, there exist `2 * d + 1` continuous outer functions
  `Φ : Fin (2 * d + 1) → C(ℝ, ℝ)` and `(2 * d + 1) * d` continuous inner coordinate functions
  `φ : Fin (2 * d + 1) → Fin d → C(I, ℝ)` such that `f = kolmogorovSuperposition Φ φ`.
* `ContinuousMap.exists_factored_kolmogorovSuperposition_cube`: affine-rescaled factored
  single-outer superposition theorem on any nondegenerate compact cube `[a, b]^d` (`a < b`).
* `ContinuousMap.exists_kolmogorovSuperposition_piIcc_common_outer`: universal monotone inner
  functions `ψ : Fin (2 * d + 1) → Fin d → C(ℝ, ℝ)` and shared outer function `Φ : C(ℝ, ℝ)` on any
  compact product box `(p : Fin d) → Set.Icc (a p) (b p)`.
* `ContinuousMap.exists_kolmogorovSuperposition_compact`: Tietze-extended Kolmogorov superposition
  for finite families `G : Fin r → C(K, ℝ)` on any compact `K ⊆ ℝ^d` with universal monotone inner
  functions and a single continuous outer function per component `k`.
* `ContinuousMap.exists_kolmogorovEval_eq_on_unitCube`: for every `d : ℕ` and every
  `f : (Fin d → ℝ) → ℝ` continuous on `[0, 1]^d`, there exist continuous univariate functions
  `Φ : Fin (2 * d + 1) → ℝ → ℝ` and `φ : Fin (2 * d + 1) → Fin d → ℝ → ℝ` such that
  `f x = kolmogorovEval Φ φ x` for all `x ∈ [0, 1]^d`.
* `ContinuousMap.exists_kolmogorovEval_eq_of_continuous`: global-continuity specialization of
  `exists_kolmogorovEval_eq_on_unitCube`.
* `ContinuousMap.exists_kolmogorovEval_sub_lt_of_continuousOn_of_dense_Icc`: for every `d : ℕ`,
  every `f : (Fin d → ℝ) → ℝ` continuous on `[0, 1]^d`, every univariate class `S : Set (ℝ → ℝ)`
  uniformly dense in continuous functions on every compact interval `[a, b]`, and every `ε > 0`,
  there exist `Φ_hat q ∈ S` and `φ_hat q p ∈ S` such that
  `|f x - kolmogorovEval Φ_hat φ_hat x| < ε` for all `x ∈ [0, 1]^d`.
* `ContinuousMap.exists_kolmogorovEval_sub_lt_of_continuous_of_dense_Icc`: global-continuity
  specialization of `exists_kolmogorovEval_sub_lt_of_continuousOn_of_dense_Icc`.

## References

* Shao-Ting Chiu, Siu Wun Cheung, Ulisses Braga-Neto, Chak Shing Lee, Rui Peng Li,
  *Free-RBF-KAN: Kolmogorov-Arnold Networks with Adaptive Radial Basis Functions for Efficient
  Function Learning*, arXiv:2601.07760 (2026) (source licensed under CC BY 4.0).
-/

public section

open unitInterval

namespace ContinuousMap

/-- **Factored Lorentz–Kahane Kolmogorov–Arnold Superposition Theorem** (Kolmogorov 1957;
Lorentz 1966, *Approximation of Functions*, Chapter 11, Theorem 1; Kahane 1975, *J. Approx. Theory*
**13**, 229–234): for every dimension `d : ℕ`, there exist `2 * d + 1` monotone continuous inner
profiles `ψ₀ : Fin (2 * d + 1) → C(I, ℝ)` taking values in `[0, 1]` and positive weights
`μ : Fin d → ℝ` summing to at most `1` such that every `f : C(Fin d → I, ℝ)` admits a *single*
continuous outer function `Φ : C(ℝ, ℝ)` satisfying
`f = kolmogorovSuperposition (fun _ ↦ Φ) (fun q p ↦ (μ p) • ψ₀ q)`. -/
theorem exists_factored_kolmogorovSuperposition (d : ℕ) :
    ∃ (ψ₀ : Fin (2 * d + 1) → C(I, ℝ)) (μ : Fin d → ℝ),
      (∀ q, Monotone (ψ₀ q)) ∧
      (∀ q t, ψ₀ q t ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ p, 0 < μ p) ∧ (∑ p, μ p ≤ 1) ∧
      ∀ f : C(Fin d → I, ℝ), ∃ Φ : C(ℝ, ℝ),
        f = kolmogorovSuperposition (fun _ ↦ Φ) (fun q p ↦ (μ p) • ψ₀ q) := by
  obtain ⟨ψ₀, μ, hmono, hrange, hμ_pos, hμ_sum, hcover⟩ :=
    exists_factored_separating_box_cover_kolmogorovInnerSum d
  exact ⟨ψ₀, μ, hmono, hrange, hμ_pos, hμ_sum, fun f ↦
    exists_single_outer_kolmogorovSuperposition_of_separating_cover hcover f⟩

/-- **Universal-Inner-Function Kolmogorov–Arnold Superposition Theorem** (Kolmogorov 1957,
*Dokl. Akad. Nauk SSSR* **114**, 953–956; Lorentz 1966, *Approximation of Functions*, Chapter 11,
Theorem 1; Kahane 1975, *J. Approx. Theory* **13**, 229–234):
for every integer `d : ℕ`, there exist `(2 * d + 1) * d` monotone continuous inner coordinate
functions `φ : Fin (2 * d + 1) → Fin d → C(I, ℝ)` depending only on `d` such that every continuous
function `f : C(Fin d → I, ℝ)` admits `2 * d + 1` continuous outer functions
`Φ : Fin (2 * d + 1) → C(ℝ, ℝ)` with `f = kolmogorovSuperposition Φ φ`. -/
theorem exists_universal_inner_kolmogorovSuperposition (d : ℕ) :
    ∃ φ : Fin (2 * d + 1) → Fin d → C(I, ℝ),
      (∀ q p, Monotone (φ q p)) ∧
      ∀ f : C(Fin d → I, ℝ),
        ∃ Φ : Fin (2 * d + 1) → C(ℝ, ℝ), f = kolmogorovSuperposition Φ φ := by
  obtain ⟨ψ₀, μ, hmono, _, hμ_pos, _, hrep⟩ := exists_factored_kolmogorovSuperposition d
  refine ⟨fun q p ↦ (μ p) • ψ₀ q,
    fun q p _ _ hab ↦ mul_le_mul_of_nonneg_left (hmono q hab) (hμ_pos p).le, fun f ↦ ?_⟩
  obtain ⟨Φ, hf⟩ := hrep f
  exact ⟨fun _ ↦ Φ, hf⟩

/-- **Kolmogorov–Arnold Superposition Theorem** (Kolmogorov 1957, *Dokl. Akad. Nauk SSSR* **114**,
953–956; Arnol'd 1957, *Dokl. Akad. Nauk SSSR* **114**, 679–681; Lorentz 1966, *Approximation of
Functions*, Chapter 11, Theorem 1):
for every integer `d : ℕ` and every continuous function `f : C(Fin d → I, ℝ)` on the
`d`-dimensional unit cube `Fin d → I`, there exist `2 * d + 1` continuous outer functions
`Φ : Fin (2 * d + 1) → C(ℝ, ℝ)` and `(2 * d + 1) * d` continuous inner coordinate functions
`φ : Fin (2 * d + 1) → Fin d → C(I, ℝ)` such that `f = kolmogorovSuperposition Φ φ`. -/
theorem kolmogorov_arnold_superposition {d : ℕ} (f : C(Fin d → I, ℝ)) :
    ∃ (Φ : Fin (2 * d + 1) → C(ℝ, ℝ)) (φ : Fin (2 * d + 1) → Fin d → C(I, ℝ)),
      f = kolmogorovSuperposition Φ φ := by
  obtain ⟨φ, _, hφ⟩ := exists_universal_inner_kolmogorovSuperposition d
  obtain ⟨Φ, hf⟩ := hφ f
  exact ⟨Φ, φ, hf⟩

/-- **Factored Kolmogorov–Arnold superposition on arbitrary compact cubes `[a, b]^d`** (`a < b`):
obtained by affine rescaling `t ↦ (t - a) / (b - a)` from the unit-cube theorem. -/
theorem exists_factored_kolmogorovSuperposition_cube (d : ℕ) {a b : ℝ} (hab : a < b) :
    ∃ (ψ₀ : Fin (2 * d + 1) → C(Set.Icc a b, ℝ)) (μ : Fin d → ℝ),
      (∀ q, Monotone (ψ₀ q)) ∧ (∀ q t, ψ₀ q t ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ p, 0 < μ p) ∧ (∑ p, μ p ≤ 1) ∧
      ∀ f : C(Fin d → Set.Icc a b, ℝ), ∃ Φ : C(ℝ, ℝ),
        ∀ y : Fin d → Set.Icc a b,
          f y = ∑ q : Fin (2 * d + 1), Φ (∑ p : Fin d, μ p * ψ₀ q (y p)) := by
  obtain ⟨ψ₀u, μ, hmono, hrange, hμ_pos, hμ_sum, hrep⟩ := exists_factored_kolmogorovSuperposition d
  have hba : 0 < b - a := sub_pos.mpr hab
  let fwd : Set.Icc a b → I := fun t ↦
    ⟨(t.val - a) / (b - a), div_nonneg (sub_nonneg.mpr t.property.1) hba.le,
      (div_le_one hba).mpr (sub_le_sub_right t.property.2 a)⟩
  have hfwd_cont : Continuous fwd := Continuous.subtype_mk
    (((continuous_subtypeVal.sub continuous_const).div_const _)) _
  have hfwd_mono : Monotone fwd := fun _ _ ht ↦
    div_le_div_of_nonneg_right (sub_le_sub_right (Subtype.coe_le_coe.mpr ht) a) hba.le
  let bwd : I → Set.Icc a b := fun u ↦
    ⟨a + (b - a) * u.val, by nlinarith [u.property.1, hba], by nlinarith [u.property.2, hba]⟩
  have hbwd_cont : Continuous bwd := Continuous.subtype_mk
    (continuous_const.add (continuous_const.mul continuous_subtypeVal)) _
  have hbwd_fwd : ∀ t : Set.Icc a b, bwd (fwd t) = t := fun t ↦ by
    ext; simp only [fwd, bwd]; field_simp [hba.ne']; ring
  let ψ₀ : Fin (2 * d + 1) → C(Set.Icc a b, ℝ) := fun q ↦
    ⟨fun t ↦ ψ₀u q (fwd t), (ψ₀u q).continuous.comp hfwd_cont⟩
  refine ⟨ψ₀, μ, fun q _ _ ht ↦ hmono q (hfwd_mono ht), fun q t ↦ hrange q (fwd t),
    hμ_pos, hμ_sum, fun f ↦ ?_⟩
  let fu : C(Fin d → I, ℝ) :=
    ⟨fun u ↦ f (fun p ↦ bwd (u p)),
      f.continuous.comp (continuous_pi fun p ↦ hbwd_cont.comp (continuous_apply p))⟩
  obtain ⟨Φ, hΦ⟩ := hrep fu
  refine ⟨Φ, fun y ↦ ?_⟩
  have hval := congrArg (fun g : C(Fin d → I, ℝ) ↦ g (fun p ↦ fwd (y p))) hΦ
  simpa [fu, hbwd_fwd, ψ₀, kolmogorovSuperposition_apply, smul_eq_mul] using hval

/-- **Kolmogorov superposition on an arbitrary compact box with monotone universal inner functions
and shared outer function**: given `a b : Fin d → ℝ` with `a p ≤ b p` for all `p`, there exist
universal continuous monotone inner functions `ψ : Fin (2 * d + 1) → Fin d → C(ℝ, ℝ)` such that
every continuous function on `∏ p, Set.Icc (a p) (b p)` admits a single continuous outer function
`Φ : C(ℝ, ℝ)` with `f x = ∑ q, Φ (∑ p, ψ q p (x p : ℝ))`. -/
theorem exists_kolmogorovSuperposition_piIcc_common_outer {d : ℕ}
    (a b : Fin d → ℝ) (hab : ∀ p, a p ≤ b p) :
    ∃ ψ : Fin (2 * d + 1) → Fin d → C(ℝ, ℝ),
      (∀ q p, Monotone (ψ q p)) ∧
      ∀ f : C((p : Fin d) → Set.Icc (a p) (b p), ℝ),
        ∃ Φ : C(ℝ, ℝ), ∀ x : (p : Fin d) → Set.Icc (a p) (b p),
          f x = ∑ q : Fin (2 * d + 1), Φ (∑ p : Fin d, ψ q p (x p : ℝ)) := by
  obtain ⟨ψ₀, μ, hmono, _, hμ_pos, _, hrep⟩ := exists_factored_kolmogorovSuperposition d
  let ψu : Fin (2 * d + 1) → Fin d → C(ℝ, ℝ) := fun q p ↦
    ⟨fun t ↦ μ p * ψ₀ q (Set.projIcc (0 : ℝ) 1 zero_le_one t),
      continuous_const.mul ((ψ₀ q).continuous.comp continuous_projIcc)⟩
  have hψu_mono : ∀ q p, Monotone (ψu q p) := fun q p _ _ hst ↦
    mul_le_mul_of_nonneg_left (hmono q (Set.monotone_projIcc zero_le_one hst)) (hμ_pos p).le
  let toUnit : Fin d → C(ℝ, ℝ) := fun p ↦
    if _ : a p < b p then ⟨fun t ↦ (t - a p) / (b p - a p), by fun_prop⟩ else 0
  have htoUnit_mono : ∀ p, Monotone (toUnit p) := fun p s t hst ↦ by
    dsimp [toUnit]; split_ifs with hlt
    · exact div_le_div_of_nonneg_right (sub_le_sub_right hst (a p)) (sub_pos.mpr hlt).le
    · exact le_rfl
  let fromUnit : ∀ p : Fin d, C(I, Set.Icc (a p) (b p)) := fun p ↦
    ⟨fun s ↦ ⟨a p + (b p - a p) * (s : ℝ), by
      have hs := s.property
      have hba : 0 ≤ b p - a p := sub_nonneg.mpr (hab p)
      exact ⟨by linarith [mul_nonneg hba hs.1], by
        have hle : (b p - a p) * (s : ℝ) ≤ b p - a p := by
          simpa using mul_le_mul_of_nonneg_left hs.2 hba
        linarith⟩⟩, by fun_prop⟩
  refine ⟨fun q p ↦ (ψu q p).comp (toUnit p),
    fun q p _ _ hst ↦ hψu_mono q p (htoUnit_mono p hst), fun f ↦ ?_⟩
  let F : C(Fin d → I, ℝ) :=
    ⟨fun u ↦ f (fun p ↦ fromUnit p (u p)),
      f.continuous.comp (continuous_pi fun p ↦ (fromUnit p).continuous.comp (continuous_apply p))⟩
  obtain ⟨Φ, hΦ⟩ := hrep F
  refine ⟨Φ, fun x ↦ ?_⟩
  have htoUnit_mem : ∀ p : Fin d, toUnit p (x p : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun p ↦ by
    have hx := (x p).property
    dsimp [toUnit]; split_ifs with hlt
    · have hba : 0 < b p - a p := sub_pos.mpr hlt
      exact ⟨div_nonneg (sub_nonneg.mpr hx.1) hba.le,
        div_le_one_of_le₀ (sub_le_sub_right hx.2 _) hba.le⟩
    · exact ⟨le_rfl, zero_le_one⟩
  let u : Fin d → I := fun p ↦ ⟨toUnit p (x p : ℝ), htoUnit_mem p⟩
  have hinv : (fun p ↦ fromUnit p (u p)) = x := by
    ext p
    change a p + (b p - a p) * toUnit p (x p : ℝ) = (x p : ℝ)
    dsimp [toUnit]; split_ifs with hlt
    · simp only [ContinuousMap.coe_mk]
      have hba : b p - a p ≠ 0 := (sub_pos.mpr hlt).ne'
      field_simp [hba]; ring
    · simp only [FunLike.coe_zero, Pi.zero_apply]
      have heq : a p = b p := le_antisymm (hab p) (not_lt.mp hlt)
      have hx := (x p).property
      linarith [hx.1, hx.2]
  have hFx : F u = f x := congrArg f hinv
  have hval := congrArg (fun g : C(Fin d → I, ℝ) ↦ g u) hΦ
  rw [hFx, kolmogorovSuperposition_apply] at hval
  refine hval.trans (Finset.sum_congr rfl fun q _ ↦ congrArg Φ (Finset.sum_congr rfl fun p _ ↦ ?_))
  change μ p * ψ₀ q (u p) = μ p * ψ₀ q (Set.projIcc (0 : ℝ) 1 zero_le_one (toUnit p (x p)))
  congr 2
  exact (Set.projIcc_of_mem zero_le_one (htoUnit_mem p)).symm

/-- **Kolmogorov–Arnold superposition theorem on arbitrary compact sets `K ⊆ ℝ^d`**:
using Tietze extension onto an enclosing compact cube `[a, b]^d ⊇ K`, every finite family
`G : Fin r → C(K, ℝ)` is represented exactly by shared continuous monotone inner functions
`ψ : Fin (2 * d + 1) → Fin d → C(Set.Icc a b, ℝ)` (independent of `r`, `G`, and `k`) and a
single continuous outer function `Φ k : C(ℝ, ℝ)` per component `k`. -/
theorem exists_kolmogorovSuperposition_compact {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsCompact K) :
    ∃ a b : ℝ, a < b ∧
      ∃ (hKB : K ⊆ Set.pi Set.univ (fun _ ↦ Set.Icc a b))
        (ψ : Fin (2 * d + 1) → Fin d → C(Set.Icc a b, ℝ)),
        (∀ q p, Monotone (ψ q p)) ∧
        ∀ {r : ℕ} (G : Fin r → C(K, ℝ)), ∃ Φ : Fin r → C(ℝ, ℝ),
          ∀ (y : Fin d → ℝ) (hy : y ∈ K) (k : Fin r),
            G k ⟨y, hy⟩ = ∑ q : Fin (2 * d + 1),
              Φ k (∑ p : Fin d, ψ q p ⟨y p, hKB hy p (Set.mem_univ p)⟩) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Fin d → ℝ)
  let M : ℝ := max 1 R
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hab : -M < M := by linarith
  have hKB : K ⊆ Set.pi Set.univ (fun _ ↦ Set.Icc (-M) M) := fun y hy p _ ↦
    abs_le.mp ((norm_le_pi_norm y p).trans ((mem_closedBall_zero_iff.mp (hR hy)).trans
      (le_max_right _ _)))
  obtain ⟨ψ₀, μ, hmono, _, hμ_pos, _, hrep⟩ := exists_factored_kolmogorovSuperposition_cube d hab
  let ψ : Fin (2 * d + 1) → Fin d → C(Set.Icc (-M) M, ℝ) := fun q p ↦
    ⟨fun t ↦ μ p * ψ₀ q t, continuous_const.mul (ψ₀ q).continuous⟩
  refine ⟨-M, M, hab, hKB, ψ, fun q p _ _ ht ↦ mul_le_mul_of_nonneg_left (hmono q ht)
    (hμ_pos p).le, fun {r} G ↦ ?_⟩
  have hK_closed : IsClosed K := hK.isClosed
  have hex : ∀ k : Fin r, ∃ Φ : C(ℝ, ℝ), ∀ (y : Fin d → ℝ) (hy : y ∈ K),
      G k ⟨y, hy⟩ = ∑ q : Fin (2 * d + 1),
        Φ (∑ p : Fin d, ψ q p ⟨y p, hKB hy p (Set.mem_univ p)⟩) := fun k ↦ by
    obtain ⟨Gext, hGext⟩ := (G k).exists_restrict_eq hK_closed
    let Gcube : C(Fin d → Set.Icc (-M) M, ℝ) :=
      ⟨fun y ↦ Gext (fun p ↦ (y p).val),
        Gext.continuous.comp
          (continuous_pi fun p ↦ continuous_subtypeVal.comp (continuous_apply p))⟩
    obtain ⟨Φ, hΦ⟩ := hrep Gcube
    refine ⟨Φ, fun y hy ↦ ?_⟩
    have hres : Gext y = G k ⟨y, hy⟩ := by
      simpa using congrArg (fun h : C(K, ℝ) ↦ h ⟨y, hy⟩) hGext
    simpa [Gcube, ψ, hres] using hΦ (fun p ↦ ⟨y p, hKB hy p (Set.mem_univ p)⟩)
  choose Φ hΦ using hex
  exact ⟨Φ, fun y hy k ↦ hΦ k y hy⟩

/-- **Real-domain Kolmogorov–Arnold Superposition Theorem on `[0, 1]^d ⊆ Fin d → ℝ`**:
for every `d : ℕ` and every function `f : (Fin d → ℝ) → ℝ` that is continuous on the unit cube
`{x : Fin d → ℝ | ∀ p, x p ∈ Set.Icc (0 : ℝ) 1}`, there exist continuous univariate outer functions
`Φ : Fin (2 * d + 1) → ℝ → ℝ` and continuous univariate inner coordinate functions
`φ : Fin (2 * d + 1) → Fin d → ℝ → ℝ` such that `f x = kolmogorovEval Φ φ x` for all
`x ∈ [0, 1]^d`. -/
theorem exists_kolmogorovEval_eq_on_unitCube {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContinuousOn f {x : Fin d → ℝ | ∀ p, x p ∈ Set.Icc (0 : ℝ) 1}) :
    ∃ (Φ : Fin (2 * d + 1) → ℝ → ℝ) (φ : Fin (2 * d + 1) → Fin d → ℝ → ℝ),
      (∀ q, Continuous (Φ q)) ∧ (∀ q p, Continuous (φ q p)) ∧
      ∀ x : Fin d → ℝ, (∀ p, x p ∈ Set.Icc (0 : ℝ) 1) →
        f x = kolmogorovEval Φ φ x := by
  let incl : (Fin d → I) → (Fin d → ℝ) := fun y p ↦ (y p : ℝ)
  have hincl_cont : Continuous incl := by
    dsimp [incl]
    fun_prop
  have hincl_mem : ∀ y : Fin d → I, incl y ∈ {x : Fin d → ℝ | ∀ p, x p ∈ Set.Icc (0 : ℝ) 1} :=
    fun y p ↦ (y p).property
  let f_I : C(Fin d → I, ℝ) := ⟨f ∘ incl, hf.comp_continuous hincl_cont hincl_mem⟩
  obtain ⟨Φ, φ_I, hf_I⟩ := kolmogorov_arnold_superposition f_I
  refine ⟨fun q ↦ ⇑(Φ q), fun q p t ↦ φ_I q p (Set.projIcc (0 : ℝ) 1 zero_le_one t),
    fun q ↦ (Φ q).continuous,
    fun q p ↦ (φ_I q p).continuous.comp continuous_projIcc,
    fun x hx ↦ ?_⟩
  let y : Fin d → I := fun p ↦ ⟨x p, hx p⟩
  have hxy : incl y = x := rfl
  have hval : f x = kolmogorovSuperposition Φ φ_I y := by
    have h1 := congrArg (fun g : C(Fin d → I, ℝ) ↦ g y) hf_I
    simpa [f_I, hxy] using h1
  rw [hval, kolmogorovSuperposition_eq_kolmogorovEval]

/-- **Real-domain Kolmogorov–Arnold Superposition Theorem for globally continuous functions**:
for every `d : ℕ` and every continuous function `f : (Fin d → ℝ) → ℝ`, there exist continuous
univariate functions `Φ : Fin (2 * d + 1) → ℝ → ℝ` and `φ : Fin (2 * d + 1) → Fin d → ℝ → ℝ` such
that `f x = kolmogorovEval Φ φ x` for all `x ∈ [0, 1]^d`. -/
theorem exists_kolmogorovEval_eq_of_continuous {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : Continuous f) :
    ∃ (Φ : Fin (2 * d + 1) → ℝ → ℝ) (φ : Fin (2 * d + 1) → Fin d → ℝ → ℝ),
      (∀ q, Continuous (Φ q)) ∧ (∀ q p, Continuous (φ q p)) ∧
      ∀ x : Fin d → ℝ, (∀ p, x p ∈ Set.Icc (0 : ℝ) 1) →
        f x = kolmogorovEval Φ φ x :=
  exists_kolmogorovEval_eq_on_unitCube hf.continuousOn

/-- **Universal uniform approximation on `[0, 1]^d` by Kolmogorov superpositions from a locally
uniformly dense univariate class**:
given any function `f : (Fin d → ℝ) → ℝ` continuous on `[0, 1]^d` and any family `S : Set (ℝ → ℝ)`
that is uniformly dense in continuous functions on every compact interval `[a, b]`, for every
`ε > 0` there exist outer functions `Φ_hat q ∈ S` and inner coordinate functions `φ_hat q p ∈ S`
such that `|f x - kolmogorovEval Φ_hat φ_hat x| < ε` for all `x ∈ [0, 1]^d`. -/
theorem exists_kolmogorovEval_sub_lt_of_continuousOn_of_dense_Icc {d : ℕ}
    {f : (Fin d → ℝ) → ℝ}
    (hf : ContinuousOn f {x : Fin d → ℝ | ∀ p, x p ∈ Set.Icc (0 : ℝ) 1})
    {S : Set (ℝ → ℝ)}
    (hS : ∀ (a b : ℝ) (g : ℝ → ℝ), Continuous g → ∀ ε > 0,
      ∃ h ∈ S, ∀ t ∈ Set.Icc a b, |g t - h t| < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ_hat : Fin (2 * d + 1) → ℝ → ℝ) (φ_hat : Fin (2 * d + 1) → Fin d → ℝ → ℝ),
      (∀ q, Φ_hat q ∈ S) ∧ (∀ q p, φ_hat q p ∈ S) ∧
      ∀ x : Fin d → ℝ, (∀ p, x p ∈ Set.Icc (0 : ℝ) 1) →
        |f x - kolmogorovEval Φ_hat φ_hat x| < ε := by
  obtain ⟨Φ, φ, hΦ, hφ, hfeq⟩ := exists_kolmogorovEval_eq_on_unitCube hf
  obtain ⟨Φ_hat, φ_hat, hΦ_hat, hφ_hat, happrox⟩ :=
    exists_kolmogorovEval_sub_lt_of_dense_Icc hΦ hφ hS hε
  refine ⟨Φ_hat, φ_hat, hΦ_hat, hφ_hat, fun x hx ↦ ?_⟩
  rw [hfeq x hx]
  exact happrox x hx

/-- **Universal uniform approximation on `[0, 1]^d` for globally continuous functions**:
specialization of `exists_kolmogorovEval_sub_lt_of_continuousOn_of_dense_Icc` to `Continuous f`. -/
theorem exists_kolmogorovEval_sub_lt_of_continuous_of_dense_Icc {d : ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf : Continuous f)
    {S : Set (ℝ → ℝ)}
    (hS : ∀ (a b : ℝ) (g : ℝ → ℝ), Continuous g → ∀ ε > 0,
      ∃ h ∈ S, ∀ t ∈ Set.Icc a b, |g t - h t| < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ_hat : Fin (2 * d + 1) → ℝ → ℝ) (φ_hat : Fin (2 * d + 1) → Fin d → ℝ → ℝ),
      (∀ q, Φ_hat q ∈ S) ∧ (∀ q p, φ_hat q p ∈ S) ∧
      ∀ x : Fin d → ℝ, (∀ p, x p ∈ Set.Icc (0 : ℝ) 1) →
        |f x - kolmogorovEval Φ_hat φ_hat x| < ε :=
  exists_kolmogorovEval_sub_lt_of_continuousOn_of_dense_Icc hf.continuousOn hS hε

end ContinuousMap
