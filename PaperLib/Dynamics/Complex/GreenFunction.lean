module

public import PaperLib.Dynamics.Complex.FatouJulia
public import PaperLib.Dynamics.Complex.Multiplier.Basin
public import PaperLib.Dynamics.Polynomial.PostcriticallyFinite
public import TauCeti.Analysis.Complex.PolynomialHull.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax

/-!
# Escape Radii, Filled Julia Sets, and the Dynamical Green's Function

This module develops planar polynomial hulls and polynomial convexity over $\mathbb{C}$ (bridged to
`TauCeti.polynomialHull` and `TauCeti.IsPolynomiallyConvex`), polynomial escape radii $R_P$, filled
Julia sets $K(P)$, escaping sets $I(P)$, quantitative escape bounds for degree $d \ge 2$, Fatou
containment of periodic attracting basins for entire maps, the boundary identity
$\mathcal{J}(P) = \partial K(P)$ and Fatou decomposition $\mathcal{F}(P) = \mathrm{int}(K(P)) \cup
I(P)$, and the dynamical Green's function $G_P$ with uniform convergence, functional equations,
zero/positivity loci, logarithmic pole asymptotics at $\infty$, and monomial evaluations.

## Main declarations

- `Complex.polynomialHull`, `Complex.IsPolynomiallyConvex`,
  `Complex.isPolynomiallyConvex_iff_tauCeti`
- `Polynomial.escapeRadius`, `Polynomial.filledJuliaSet`, `Polynomial.escapingSet`
- `Polynomial.half_norm_leadingCoeff_mul_pow_le_norm_eval`,
  `Polynomial.two_pow_mul_norm_le_norm_iterate_eval`,
  `Polynomial.mem_filledJuliaSet_iff_forall_norm_iterate_le`,
  `Polynomial.mem_escapingSet_iff_tendsto_norm_atTop`
- `Polynomial.preimage_filledJuliaSet`, `Polynomial.filledJuliaSet_polyIterate`,
  `Polynomial.IsLinearConjugacy.image_filledJuliaSet`, `Polynomial.isCompact_filledJuliaSet`,
  `Polynomial.isPolynomiallyConvex_filledJuliaSet`
- `Dynamics.IsAttractingPeriodicPt.cycleAttractingBasin_subset_fatouSet`,
  `Dynamics.IsAttractingFixedPt.attractingBasin_subset_fatouSet`,
  `Polynomial.juliaSet_eval_eq_frontier_filledJuliaSet`, `Polynomial.fatouSet_eval_eq`
- `Polynomial.greenApprox`, `Polynomial.dynamicalGreen`, `Polynomial.tendstoUniformly_greenApprox`,
  `Polynomial.dynamicalGreen_eval`, `Polynomial.dynamicalGreen_polyIterate`,
  `Polynomial.IsLinearConjugacy.dynamicalGreen_eq`, `Polynomial.dynamicalGreen_eq_zero_iff`,
  `Polynomial.tendsto_dynamicalGreen_sub_log_norm`, `Polynomial.dynamicalGreen_X_pow`

## References

* Suzanne Boyd, Alexander J. Mitchell, *The Boundedness Locus and baby Mandelbrot sets for some
  generalized McMullen maps*, arXiv:2206.10102 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Polynomial Set
open scoped Polynomial Topology

/-! ### Planar Polynomial Hull and Polynomial Convexity -/

namespace Complex

/-- Univariate polynomial hull of $K \subseteq \mathbb{C}$. -/
def polynomialHull (K : Set ℂ) : Set ℂ :=
  {z : ℂ | ∀ (Q : ℂ[X]) (c : ℝ), (∀ w ∈ K, ‖Q.eval w‖ ≤ c) → ‖Q.eval z‖ ≤ c}

/-- Definitional unfolding of `Complex.polynomialHull`. -/
theorem polynomialHull_def (K : Set ℂ) :
    polynomialHull K =
      {z : ℂ | ∀ (Q : ℂ[X]) (c : ℝ), (∀ w ∈ K, ‖Q.eval w‖ ≤ c) → ‖Q.eval z‖ ≤ c} := rfl

/-- Membership characterization for `Complex.polynomialHull`. -/
@[simp, grind =] theorem mem_polynomialHull_iff {K : Set ℂ} {z : ℂ} :
    z ∈ polynomialHull K ↔ ∀ (Q : ℂ[X]) (c : ℝ), (∀ w ∈ K, ‖Q.eval w‖ ≤ c) → ‖Q.eval z‖ ≤ c :=
  Iff.rfl

/-- Every subset $K \subseteq \mathbb{C}$ is contained in its polynomial hull. -/
theorem subset_polynomialHull (K : Set ℂ) : K ⊆ polynomialHull K := fun _ hz _ _ hc ↦ hc _ hz

/-- `Complex.polynomialHull` is monotone with respect to set inclusion. -/
theorem polynomialHull_mono {K L : Set ℂ} (hKL : K ⊆ L) : polynomialHull K ⊆ polynomialHull L :=
  fun _ hz Q c hc ↦ hz Q c fun w hw ↦ hc w (hKL hw)

/-- A subset $K \subseteq \mathbb{C}$ is polynomially convex if `polynomialHull K ⊆ K`. -/
def IsPolynomiallyConvex (K : Set ℂ) : Prop := polynomialHull K ⊆ K

/-- Definitional unfolding of `Complex.IsPolynomiallyConvex`. -/
theorem isPolynomiallyConvex_def (K : Set ℂ) : IsPolynomiallyConvex K = (polynomialHull K ⊆ K) :=
  rfl

/-- Characterization of `Complex.IsPolynomiallyConvex`. -/
@[simp, grind =] theorem isPolynomiallyConvex_iff {K : Set ℂ} :
    IsPolynomiallyConvex K ↔ polynomialHull K ⊆ K := Iff.rfl

/-- Bridge between `Complex.polynomialHull` and `TauCeti.polynomialHull` on $\mathbb{C}^1$. -/
theorem mem_polynomialHull_iff_tauCeti {K : Set ℂ} {z : ℂ} :
    z ∈ polynomialHull K ↔
      (fun _ : Unit ↦ z) ∈ TauCeti.polynomialHull ((fun w (_ : Unit) ↦ w) '' K) := by
  rw [mem_polynomialHull_iff, TauCeti.mem_polynomialHull_iff]
  let e : MvPolynomial Unit ℂ ≃ₐ[ℂ] ℂ[X] := MvPolynomial.uniqueAlgEquiv ℂ Unit
  have heval (p : MvPolynomial Unit ℂ) (a : ℂ) :
      MvPolynomial.eval (fun _ : Unit ↦ a) p = (e p).eval a :=
    (MvPolynomial.eval₂_const_uniqueAlgEquiv (R := ℂ) (S := ℂ) (σ := Unit)
      (f := p) (φ := RingHom.id ℂ) (a := a)).symm
  have heval_symm (Q : ℂ[X]) (a : ℂ) :
      MvPolynomial.eval (fun _ : Unit ↦ a) (e.symm Q) = Q.eval a :=
    MvPolynomial.eval₂_const_uniqueAlgEquiv_symm (R := ℂ) (S := ℂ) (σ := Unit)
      (f := Q) (φ := RingHom.id ℂ) (a := a)
  refine ⟨fun hz p c hp ↦ (heval p z).symm ▸
    hz (e p) c fun w hw ↦ (heval p w) ▸ hp (fun _ ↦ w) (mem_image_of_mem _ hw),
    fun hz Q c hQ ↦ heval_symm Q z ▸
      hz (e.symm Q) c (by rintro _ ⟨w, hw, rfl⟩; rw [heval_symm Q w]; exact hQ w hw)⟩

/-- Equivalence between `Complex.IsPolynomiallyConvex` and `TauCeti.IsPolynomiallyConvex`. -/
theorem isPolynomiallyConvex_iff_tauCeti {K : Set ℂ} :
    IsPolynomiallyConvex K ↔ TauCeti.IsPolynomiallyConvex ((fun z (_ : Unit) ↦ z) '' K) := by
  rw [isPolynomiallyConvex_iff, TauCeti.isPolynomiallyConvex_iff]
  have hinj : Function.Injective (fun z : ℂ ↦ fun _ : Unit ↦ z) := fun _ _ h ↦ congr_fun h ()
  refine ⟨fun hK f hf ↦ ?_, fun hK z hz ↦
    hinj.mem_set_image.mp (hK (mem_polynomialHull_iff_tauCeti.mp hz))⟩
  have hfeq : f = fun _ : Unit ↦ f () := funext fun u ↦ congr_arg f (Subsingleton.elim u ())
  rw [hfeq] at hf ⊢; exact mem_image_of_mem _ (hK (mem_polynomialHull_iff_tauCeti.mpr hf))

/-- Arbitrary intersections of polynomially convex sets in $\mathbb{C}$ are polynomially convex. -/
theorem isPolynomiallyConvex_iInter {κ : Sort*} {K : κ → Set ℂ}
    (hK : ∀ i, IsPolynomiallyConvex (K i)) : IsPolynomiallyConvex (⋂ i, K i) :=
  fun _ hz ↦ mem_iInter.mpr fun i ↦ hK i (polynomialHull_mono (iInter_subset K i) hz)

/-- Every polynomial sublevel set $\{z \in \mathbb{C} \mid \lVert Q(z) \rVert \le c\}$ is convex. -/
theorem isPolynomiallyConvex_setOf_norm_eval_le (Q : ℂ[X]) (c : ℝ) :
    IsPolynomiallyConvex {z : ℂ | ‖Q.eval z‖ ≤ c} := fun _ hz ↦ hz Q c fun _ hw ↦ hw

/-- Supremum characterization of `Complex.polynomialHull` on nonempty compact sets. -/
theorem mem_polynomialHull_iff_forall_norm_eval_le_sSup {K : Set ℂ} (hK_comp : IsCompact K)
    (hK_ne : K.Nonempty) {z : ℂ} :
    z ∈ polynomialHull K ↔ ∀ Q : ℂ[X], ‖Q.eval z‖ ≤ sSup ((fun w ↦ ‖Q.eval w‖) '' K) := by
  rw [mem_polynomialHull_iff]
  refine ⟨fun hz Q ↦ hz Q _ fun w hw ↦
    le_csSup (hK_comp.image Q.continuous.norm).bddAbove (mem_image_of_mem _ hw),
    fun hz Q c hc ↦ (hz Q).trans (csSup_le (hK_ne.image _)
      (by rintro _ ⟨w, hw, rfl⟩; exact hc w hw))⟩

/-- Supremum membership rule for nonempty compact polynomially convex subsets of $\mathbb{C}$. -/
theorem IsPolynomiallyConvex.mem_of_forall_norm_eval_le_sSup {K : Set ℂ}
    (hK : IsPolynomiallyConvex K) (hK_comp : IsCompact K) (hK_ne : K.Nonempty) {z : ℂ}
    (hz : ∀ Q : ℂ[X], ‖Q.eval z‖ ≤ sSup ((fun w ↦ ‖Q.eval w‖) '' K)) : z ∈ K :=
  hK ((mem_polynomialHull_iff_forall_norm_eval_le_sSup hK_comp hK_ne).mpr hz)

/-- Every closed disc $\overline{B}(z_0, r) \subseteq \mathbb{C}$ is polynomially convex. -/
theorem isPolynomiallyConvex_closedBall (z₀ : ℂ) (r : ℝ) :
    IsPolynomiallyConvex (closedBall z₀ r) := by
  have heq : closedBall z₀ r = {z : ℂ | ‖(X - C z₀).eval z‖ ≤ r} := by
    ext z; simp [mem_closedBall, dist_eq_norm]
  exact heq ▸ isPolynomiallyConvex_setOf_norm_eval_le (X - C z₀) r

/-- By the maximum modulus principle, $0 \in \mathrm{polynomialHull}(S^1)$. -/
theorem mem_polynomialHull_sphere_zero_one : (0 : ℂ) ∈ polynomialHull (sphere (0 : ℂ) 1) :=
  fun Q _ hc ↦ norm_le_of_forall_mem_frontier_norm_le isBounded_ball Q.differentiable.diffContOnCl
    ((frontier_ball (0 : ℂ) one_ne_zero).symm ▸ hc) (subset_closure (mem_ball_self zero_lt_one))

/-- The unit circle $S^1 \subseteq \mathbb{C}$ is not polynomially convex. -/
theorem not_isPolynomiallyConvex_sphere_zero_one : ¬ IsPolynomiallyConvex (sphere (0 : ℂ) 1) :=
  fun hconv ↦ by have h := hconv mem_polynomialHull_sphere_zero_one; simp at h

/-- Witnesses for `Complex.IsPolynomiallyConvex`: $\overline{B}(0, 1)$ vs $S^1$. -/
theorem exists_isPolynomiallyConvex_and_not_isPolynomiallyConvex :
    (∃ K : Set ℂ, K.Nonempty ∧ IsCompact K ∧ IsPolynomiallyConvex K) ∧
      ∃ K : Set ℂ, K.Nonempty ∧ IsCompact K ∧ ¬ IsPolynomiallyConvex K :=
  ⟨⟨closedBall 0 1, nonempty_closedBall.mpr zero_le_one, isCompact_closedBall 0 1,
      isPolynomiallyConvex_closedBall 0 1⟩,
    ⟨sphere 0 1, ⟨1, by simp⟩, isCompact_sphere 0 1, not_isPolynomiallyConvex_sphere_zero_one⟩⟩

end Complex

/-! ### Escape Radius, Filled Julia Set, and Escaping Set -/

namespace Polynomial

/-- Explicit escape radius $R_P > 2$ of $P \in \mathbb{C}[X]$ (with $0 / 0 = 0$ when $P = 0$). -/
noncomputable def escapeRadius (P : ℂ[X]) : ℝ :=
  max 2 ((2 * ∑ k ∈ Finset.range P.natDegree, ‖P.coeff k‖ + 4) / ‖P.leadingCoeff‖) + 1

/-- Definitional unfolding of `Polynomial.escapeRadius`. -/
theorem escapeRadius_def (P : ℂ[X]) :
    P.escapeRadius =
      max 2 ((2 * ∑ k ∈ Finset.range P.natDegree, ‖P.coeff k‖ + 4) / ‖P.leadingCoeff‖) + 1 := rfl

/-- For every $P \in \mathbb{C}[X]$, $2 < R_P$. -/
theorem two_lt_escapeRadius (P : ℂ[X]) : 2 < P.escapeRadius := by
  rw [escapeRadius_def]
  linarith [le_max_left 2
    ((2 * ∑ k ∈ Finset.range P.natDegree, ‖P.coeff k‖ + 4) / ‖P.leadingCoeff‖)]

/-- For every $P \in \mathbb{C}[X]$, $1 < R_P$. -/
theorem one_lt_escapeRadius (P : ℂ[X]) : 1 < P.escapeRadius := by linarith [P.two_lt_escapeRadius]

/-- For every $P \in \mathbb{C}[X]$, $0 < R_P$. -/
theorem escapeRadius_pos (P : ℂ[X]) : 0 < P.escapeRadius := by linarith [P.two_lt_escapeRadius]

/-- The escape radius of the zero polynomial equals $3$. -/
@[simp, grind =] theorem escapeRadius_zero : (0 : ℂ[X]).escapeRadius = 3 := by
  simp [escapeRadius_def]; norm_num

/-- Escape radius of a constant polynomial $C(c) \in \mathbb{C}[X]$ (with $R_0 = 3$ at $c = 0$). -/
theorem escapeRadius_C (c : ℂ) : (C c).escapeRadius = max 2 (4 / ‖c‖) + 1 := by
  simp [escapeRadius_def]

/-- Filled Julia set $K(P)$ of bounded forward orbits of $P \in \mathbb{C}[X]$. -/
def filledJuliaSet (P : ℂ[X]) : Set ℂ :=
  {z : ℂ | Bornology.IsBounded (Set.range fun n : ℕ ↦ P.eval^[n] z)}

/-- Definitional unfolding of `Polynomial.filledJuliaSet`. -/
theorem filledJuliaSet_def (P : ℂ[X]) :
    P.filledJuliaSet = {z : ℂ | Bornology.IsBounded (Set.range fun n : ℕ ↦ P.eval^[n] z)} := rfl

/-- Membership characterization for `Polynomial.filledJuliaSet`. -/
@[simp, grind =] theorem mem_filledJuliaSet_iff {P : ℂ[X]} {z : ℂ} :
    z ∈ P.filledJuliaSet ↔ Bornology.IsBounded (Set.range fun n : ℕ ↦ P.eval^[n] z) := Iff.rfl

/-- Every constant polynomial $C(c) \in \mathbb{C}[X]$ has filled Julia set $\mathbb{C}$. -/
@[simp] theorem filledJuliaSet_C (c : ℂ) : (C c).filledJuliaSet = Set.univ := by
  refine eq_univ_of_forall fun z ↦ mem_filledJuliaSet_iff.mpr
    ((({z, c} : Set ℂ).toFinite.isBounded).subset ?_)
  rintro _ ⟨_ | n, rfl⟩; · exact mem_insert z {c}
  dsimp only
  have hconst : (C c).eval^[n + 1] z = c := by
    induction n with
    | zero => simp
    | succ k _ => rw [Function.iterate_succ_apply', eval_C]
  rw [hconst]; exact mem_insert_of_mem z (mem_singleton c)

/-- The zero polynomial has filled Julia set $\mathbb{C}$. -/
@[simp] theorem filledJuliaSet_zero : (0 : ℂ[X]).filledJuliaSet = Set.univ := by
  simpa only [C_0] using filledJuliaSet_C 0

/-- Escaping set $I(P) := \mathbb{C} \setminus K(P)$ of $P \in \mathbb{C}[X]$. -/
def escapingSet (P : ℂ[X]) : Set ℂ := (P.filledJuliaSet)ᶜ

/-- Definitional unfolding of `Polynomial.escapingSet`. -/
theorem escapingSet_def (P : ℂ[X]) : P.escapingSet = (P.filledJuliaSet)ᶜ := rfl

/-- Membership characterization for `Polynomial.escapingSet`. -/
@[simp, grind =] theorem mem_escapingSet_iff {P : ℂ[X]} {z : ℂ} :
    z ∈ P.escapingSet ↔ z ∉ P.filledJuliaSet := Iff.rfl

/-- The complement of the filled Julia set $K(P)$ is the escaping set $I(P)$. -/
@[simp] theorem compl_filledJuliaSet (P : ℂ[X]) : (P.filledJuliaSet)ᶜ = P.escapingSet := rfl

/-- The complement of the escaping set $I(P)$ is the filled Julia set $K(P)$. -/
@[simp] theorem compl_escapingSet (P : ℂ[X]) : (P.escapingSet)ᶜ = P.filledJuliaSet :=
  compl_compl P.filledJuliaSet

/-- `Polynomial.filledJuliaSet` and `Polynomial.escapingSet` are disjoint. -/
theorem disjoint_filledJuliaSet_escapingSet (P : ℂ[X]) :
    Disjoint P.filledJuliaSet P.escapingSet := disjoint_compl_right

/-- The filled Julia set $K(P)$ and escaping set $I(P)$ partition $\mathbb{C}$. -/
@[simp] theorem filledJuliaSet_union_escapingSet (P : ℂ[X]) :
    P.filledJuliaSet ∪ P.escapingSet = Set.univ := union_compl_self P.filledJuliaSet

/-! ### Quantitative Escape Estimates and Orbit Characterizations -/

section EscapeEstimates
private lemma leadingCoeff_norm_pos_of_one_le_natDegree {P : ℂ[X]} (hd : 1 ≤ P.natDegree) :
    0 < ‖P.leadingCoeff‖ :=
  norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr fun h0 ↦ by rw [h0, natDegree_zero] at hd; omega)

private lemma norm_eval_sub_leadingCoeff_mul_pow_le {P : ℂ[X]} (hd : 1 ≤ P.natDegree) {z : ℂ}
    (hz : 1 ≤ ‖z‖) : ‖P.eval z - P.leadingCoeff * z ^ P.natDegree‖ ≤
      (∑ k ∈ Finset.range P.natDegree, ‖P.coeff k‖) * ‖z‖ ^ (P.natDegree - 1) := by
  have hsum : P.eval z - P.leadingCoeff * z ^ P.natDegree =
      ∑ k ∈ Finset.range P.natDegree, P.coeff k * z ^ k := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, coeff_natDegree, add_sub_cancel_right]
  rw [hsum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hk_lt : k < P.natDegree := Finset.mem_range.mp hk
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (by omega)) (norm_nonneg _)

private lemma coeff_sum_and_four_le_of_escapeRadius_le {P : ℂ[X]} (hd : 1 ≤ P.natDegree) {z : ℂ}
    (hz : P.escapeRadius ≤ ‖z‖) :
    2 * (∑ k ∈ Finset.range P.natDegree, ‖P.coeff k‖) + 4 ≤ ‖P.leadingCoeff‖ * ‖z‖ := by
  have ha : 0 < ‖P.leadingCoeff‖ := leadingCoeff_norm_pos_of_one_le_natDegree hd
  have hmax := le_max_right 2
    ((2 * ∑ k ∈ Finset.range P.natDegree, ‖P.coeff k‖ + 4) / ‖P.leadingCoeff‖)
  rw [escapeRadius_def] at hz
  have hdiv : (2 * ∑ k ∈ Finset.range P.natDegree, ‖P.coeff k‖ + 4) / ‖P.leadingCoeff‖ ≤ ‖z‖ :=
    hmax.trans (by linarith)
  simpa only [mul_comm] using (div_le_iff₀ ha).mp hdiv

private lemma norm_eval_sub_leading_le_half {P : ℂ[X]} (hd : 2 ≤ P.natDegree) {z : ℂ}
    (hz : P.escapeRadius ≤ ‖z‖) : ‖P.eval z - P.leadingCoeff * z ^ P.natDegree‖ ≤
      (1 / 2 : ℝ) * ‖P.leadingCoeff‖ * ‖z‖ ^ P.natDegree := by
  have hcoeff := coeff_sum_and_four_le_of_escapeRadius_le (by omega) hz
  calc ‖P.eval z - P.leadingCoeff * z ^ P.natDegree‖
      ≤ (∑ k ∈ Finset.range P.natDegree, ‖P.coeff k‖) * ‖z‖ ^ (P.natDegree - 1) :=
        norm_eval_sub_leadingCoeff_mul_pow_le (by omega) (P.one_lt_escapeRadius.le.trans hz)
    _ ≤ ((1 / 2 : ℝ) * ‖P.leadingCoeff‖ * ‖z‖) * ‖z‖ ^ (P.natDegree - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (norm_nonneg z) _)
    _ = (1 / 2 : ℝ) * ‖P.leadingCoeff‖ * ‖z‖ ^ P.natDegree := by
        rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]

/-- Lower dominant-term bound outside $R_P$ for $\mathrm{natDegree}(P) \ge 2$. -/
theorem half_norm_leadingCoeff_mul_pow_le_norm_eval {P : ℂ[X]} (hd : 2 ≤ P.natDegree) {z : ℂ}
    (hz : P.escapeRadius ≤ ‖z‖) :
    (1 / 2 : ℝ) * ‖P.leadingCoeff‖ * ‖z‖ ^ P.natDegree ≤ ‖P.eval z‖ := by
  have htri := norm_add_le (P.eval z) (P.leadingCoeff * z ^ P.natDegree - P.eval z)
  rw [add_sub_cancel, norm_sub_rev, norm_mul, norm_pow] at htri
  linarith [norm_eval_sub_leading_le_half hd hz]

/-- Upper dominant-term bound outside $R_P$ for $\mathrm{natDegree}(P) \ge 2$. -/
theorem norm_eval_le_three_halves_norm_leadingCoeff_mul_pow {P : ℂ[X]} (hd : 2 ≤ P.natDegree)
    {z : ℂ} (hz : P.escapeRadius ≤ ‖z‖) :
    ‖P.eval z‖ ≤ (3 / 2 : ℝ) * ‖P.leadingCoeff‖ * ‖z‖ ^ P.natDegree := by
  have htri := norm_add_le (P.leadingCoeff * z ^ P.natDegree)
    (P.eval z - P.leadingCoeff * z ^ P.natDegree)
  rw [add_sub_cancel, norm_mul, norm_pow] at htri
  linarith [norm_eval_sub_leading_le_half hd hz]

/-- Doubling expansion $2 \lVert z \rVert \le \lVert P(z) \rVert$ outside $R_P$ ($d \ge 2$). -/
theorem two_mul_norm_le_norm_eval {P : ℂ[X]} (hd : 2 ≤ P.natDegree) {z : ℂ}
    (hz : P.escapeRadius ≤ ‖z‖) : 2 * ‖z‖ ≤ ‖P.eval z‖ := by
  have hcoeff := coeff_sum_and_four_le_of_escapeRadius_le (by omega) hz
  have hsum0 : 0 ≤ ∑ k ∈ Finset.range P.natDegree, ‖P.coeff k‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  calc 2 * ‖z‖ ≤ ((1 / 2 : ℝ) * (‖P.leadingCoeff‖ * ‖z‖)) * ‖z‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)
    _ = (1 / 2 : ℝ) * ‖P.leadingCoeff‖ * ‖z‖ ^ 2 := by ring
    _ ≤ (1 / 2 : ℝ) * ‖P.leadingCoeff‖ * ‖z‖ ^ P.natDegree :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (P.one_lt_escapeRadius.le.trans hz) hd)
          (by positivity)
    _ ≤ ‖P.eval z‖ := half_norm_leadingCoeff_mul_pow_le_norm_eval hd hz

/-- Orbit growth $2^n \lVert z \rVert \le \lVert P^{[n]}(z) \rVert$ outside $R_P$ ($d \ge 2$). -/
theorem two_pow_mul_norm_le_norm_iterate_eval {P : ℂ[X]} (hd : 2 ≤ P.natDegree) {z : ℂ}
    (hz : P.escapeRadius ≤ ‖z‖) (n : ℕ) : 2 ^ n * ‖z‖ ≤ ‖P.eval^[n] z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hR_le : P.escapeRadius ≤ ‖P.eval^[n] z‖ :=
      (one_mul P.escapeRadius).symm.le.trans <|
        (mul_le_mul (one_le_pow₀ (by norm_num)) hz P.escapeRadius_pos.le (by positivity)).trans ih
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (two_mul_norm_le_norm_eval hd hR_le)

/-- Escape-threshold criterion $z \in K(P) \iff \forall n, \lVert P^{[n]}(z) \rVert \le R_P$. -/
theorem mem_filledJuliaSet_iff_forall_norm_iterate_le {P : ℂ[X]} (hd : 2 ≤ P.natDegree) {z : ℂ} :
    z ∈ P.filledJuliaSet ↔ ∀ n : ℕ, ‖P.eval^[n] z‖ ≤ P.escapeRadius := by
  rw [mem_filledJuliaSet_iff]
  refine ⟨fun hbdd n ↦ ?_, fun hle ↦
    (isBounded_closedBall (x := (0 : ℂ)) (r := P.escapeRadius)).subset ?_⟩
  · by_contra hlt; push Not at hlt
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
    have htend : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k * ‖P.eval^[n] z‖) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const
        (P.escapeRadius_pos.trans_le hlt.le)
    obtain ⟨k, hk⟩ := ((Filter.tendsto_atTop.mp htend) (C + 1)).exists
    have hgrow : 2 ^ k * ‖P.eval^[n] z‖ ≤ ‖P.eval^[k + n] z‖ := by
      simpa only [Function.iterate_add_apply] using
        two_pow_mul_norm_le_norm_iterate_eval hd hlt.le k
    linarith [hC (P.eval^[k + n] z) ⟨k + n, rfl⟩]
  · rintro _ ⟨n, rfl⟩; simpa [mem_closedBall, dist_zero_right] using hle n

/-- Existential escape-radius characterization of $I(P)$ for $\mathrm{natDegree}(P) \ge 2$. -/
theorem mem_escapingSet_iff_exists_escapeRadius_lt {P : ℂ[X]} (hd : 2 ≤ P.natDegree) {z : ℂ} :
    z ∈ P.escapingSet ↔ ∃ n : ℕ, P.escapeRadius < ‖P.eval^[n] z‖ := by
  rw [mem_escapingSet_iff, mem_filledJuliaSet_iff_forall_norm_iterate_le hd]; push Not; rfl

/-- Escape criterion $z \in I(P) \iff \lim_{n \to \infty} \lVert P^{[n]}(z) \rVert = +\infty$. -/
theorem mem_escapingSet_iff_tendsto_norm_atTop {P : ℂ[X]} (hd : 2 ≤ P.natDegree) {z : ℂ} :
    z ∈ P.escapingSet ↔ Tendsto (fun n : ℕ ↦ ‖P.eval^[n] z‖) atTop atTop := by
  rw [mem_escapingSet_iff_exists_escapeRadius_lt hd]
  refine ⟨?_, fun htend ↦ ?_⟩
  · rintro ⟨n₀, hn₀⟩
    have htend : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k * ‖P.eval^[n₀] z‖) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const
        (P.escapeRadius_pos.trans_le hn₀.le)
    rw [Filter.tendsto_atTop] at htend ⊢
    intro M; obtain ⟨K, hK⟩ := eventually_atTop.mp (htend M)
    refine eventually_atTop.mpr ⟨K + n₀, fun n hn ↦ ?_⟩
    rw [(Nat.sub_add_cancel (by omega) : n - n₀ + n₀ = n).symm, Function.iterate_add_apply]
    exact (hK (n - n₀) (by omega)).trans (two_pow_mul_norm_le_norm_iterate_eval hd hn₀.le (n - n₀))
  · obtain ⟨n, hn⟩ := ((Filter.tendsto_atTop.mp htend) (P.escapeRadius + 1)).exists
    exact ⟨n, by linarith⟩

end EscapeEstimates

/-! ### Invariance, Compactness, and Polynomial Convexity of Filled Julia Sets -/

section InvarianceAndTopology

/-- Complete invariance $P^{-1}(K(P)) = K(P)$ for every $P \in \mathbb{C}[X]$. -/
@[simp] theorem preimage_filledJuliaSet (P : ℂ[X]) :
    P.eval ⁻¹' P.filledJuliaSet = P.filledJuliaSet := by
  ext z; simp only [mem_preimage, mem_filledJuliaSet_iff]
  refine ⟨fun hfz ↦ ((Bornology.isBounded_singleton (x := z)).union hfz).subset ?_,
    fun hz ↦ hz.subset (by rintro _ ⟨n, rfl⟩; exact ⟨n + 1, Function.iterate_succ_apply ..⟩)⟩
  rintro _ ⟨_ | n, rfl⟩
  · exact Or.inl (mem_singleton z)
  · exact Or.inr ⟨n, (Function.iterate_succ_apply P.eval n z).symm⟩

/-- Complete invariance $P^{-1}(I(P)) = I(P)$ for every $P \in \mathbb{C}[X]$. -/
@[simp] theorem preimage_escapingSet (P : ℂ[X]) : P.eval ⁻¹' P.escapingSet = P.escapingSet := by
  rw [escapingSet_def, preimage_compl, preimage_filledJuliaSet]

/-- Polynomial composition-iterate invariance $K(P^{[m]}) = K(P)$ for $m \ge 1$. -/
theorem filledJuliaSet_polyIterate (P : ℂ[X]) {m : ℕ} (hm : 1 ≤ m) :
    (P.polyIterate m).filledJuliaSet = P.filledJuliaSet := by
  have heval : (P.polyIterate m).eval = P.eval^[m] := _root_.funext (fun x ↦ P.eval_polyIterate m x)
  ext z; simp only [mem_filledJuliaSet_iff, heval]
  refine ⟨fun hsub ↦ ?_, fun hfull ↦ hfull.subset
    (by rintro _ ⟨q, rfl⟩; exact ⟨m * q, congr_fun (Function.iterate_mul P.eval m q) z⟩)⟩
  obtain ⟨C, hC⟩ := hsub.subset_closedBall 0
  refine ((Bornology.isBounded_biUnion_finset (Finset.range m)).mpr fun r _ ↦
    ((isCompact_closedBall (0 : ℂ) C).image (P.continuous.iterate r)).isBounded).subset ?_
  rintro _ ⟨n, rfl⟩; dsimp only
  rw [(Nat.mod_add_div n m).symm, Function.iterate_add_apply, Function.iterate_mul]
  exact mem_biUnion (Finset.mem_range.mpr (Nat.mod_lt n (by omega)))
    (mem_image_of_mem _ (hC ⟨n / m, rfl⟩))

private lemma ringInverse_linear_cancel {a : ℂ} (ha : a ≠ 0) (b z : ℂ) :
    Ring.inverse a * (a * z + b) + -Ring.inverse a * b = z := by
  rw [Ring.inverse_eq_inv]
  calc a⁻¹ * (a * z + b) + -a⁻¹ * b = a⁻¹ * a * z + (a⁻¹ * b - a⁻¹ * b) := by ring
    _ = z := by rw [inv_mul_cancel₀ ha, one_mul, sub_self, add_zero]

private lemma mapsTo_filledJuliaSet_of_isLinearConjugacy {P Q : ℂ[X]} {a b : ℂ}
    (h : P.IsLinearConjugacy Q a b) :
    Set.MapsTo (fun z : ℂ ↦ a * z + b) P.filledJuliaSet Q.filledJuliaSet := by
  intro z hz
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (mem_filledJuliaSet_iff.mp hz)
  rw [mem_filledJuliaSet_iff, isBounded_iff_forall_norm_le]
  refine ⟨‖a‖ * C + ‖b‖, ?_⟩
  rintro _ ⟨n, rfl⟩; dsimp only; rw [← h.iterate_eval_eq n z]
  exact (norm_add_le _ _).trans (by rw [norm_mul]; gcongr; exact hC _ ⟨n, rfl⟩)

/-- Affine-conjugacy preimage invariance $(z \mapsto a z + b)^{-1}(K(Q)) = K(P)$. -/
theorem IsLinearConjugacy.preimage_filledJuliaSet {P Q : ℂ[X]} {a b : ℂ}
    (h : P.IsLinearConjugacy Q a b) :
    (fun z : ℂ ↦ a * z + b) ⁻¹' Q.filledJuliaSet = P.filledJuliaSet := by
  refine Subset.antisymm (fun z hz ↦ ?_) (mapsTo_filledJuliaSet_of_isLinearConjugacy h)
  have hz' : Ring.inverse a * (a * z + b) + -Ring.inverse a * b ∈ P.filledJuliaSet :=
    mapsTo_filledJuliaSet_of_isLinearConjugacy h.symm hz
  rwa [ringInverse_linear_cancel h.1.ne_zero b z] at hz'

/-- Affine-conjugacy equivariance $(z \mapsto a z + b)(K(P)) = K(Q)$. -/
theorem IsLinearConjugacy.image_filledJuliaSet {P Q : ℂ[X]} {a b : ℂ}
    (h : P.IsLinearConjugacy Q a b) :
    (fun z : ℂ ↦ a * z + b) '' P.filledJuliaSet = Q.filledJuliaSet := by
  have hsurj : Function.Surjective (fun z : ℂ ↦ a * z + b) := fun w ↦
    ⟨a⁻¹ * (w - b),
      by dsimp; rw [← mul_assoc, mul_inv_cancel₀ h.1.ne_zero, one_mul, sub_add_cancel]⟩
  rw [← h.preimage_filledJuliaSet, hsurj.image_preimage]

/-- Sublevel-intersection representation of $K(P)$ for $\mathrm{natDegree}(P) \ge 2$. -/
theorem filledJuliaSet_eq_iInter {P : ℂ[X]} (hd : 2 ≤ P.natDegree) :
    P.filledJuliaSet = ⋂ n : ℕ, {z : ℂ | ‖(P.polyIterate n).eval z‖ ≤ P.escapeRadius} := by
  ext z
  simp only [mem_filledJuliaSet_iff_forall_norm_iterate_le hd, mem_iInter, mem_ofPred_eq,
    eval_polyIterate]

/-- For $\mathrm{natDegree}(P) \ge 2$, $K(P) \subseteq \overline{B}(0, R_P)$. -/
theorem filledJuliaSet_subset_closedBall {P : ℂ[X]} (hd : 2 ≤ P.natDegree) :
    P.filledJuliaSet ⊆ closedBall 0 P.escapeRadius := fun _ hz ↦ by
  simpa [mem_closedBall, dist_zero_right] using
    (mem_filledJuliaSet_iff_forall_norm_iterate_le hd).mp hz 0

/-- For $\mathrm{natDegree}(P) \ge 2$, the filled Julia set $K(P)$ is nonempty. -/
theorem filledJuliaSet_nonempty {P : ℂ[X]} (hd : 2 ≤ P.natDegree) :
    P.filledJuliaSet.Nonempty := by
  have hdeg : (P - X).natDegree = P.natDegree :=
    natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X]; omega)
  obtain ⟨z₀, hz₀⟩ := Complex.exists_root (f := P - X) (natDegree_pos_iff_degree_pos.mp (by omega))
  have hfix : Function.IsFixedPt P.eval z₀ := sub_eq_zero.mp (by simpa [IsRoot.def] using hz₀)
  refine ⟨z₀, mem_filledJuliaSet_iff.mpr ((Bornology.isBounded_singleton (x := z₀)).subset ?_)⟩
  rintro _ ⟨n, rfl⟩; exact mem_singleton_iff.mpr (hfix.iterate n)

/-- For $\mathrm{natDegree}(P) \ge 2$, the filled Julia set $K(P)$ is closed in $\mathbb{C}$. -/
theorem isClosed_filledJuliaSet {P : ℂ[X]} (hd : 2 ≤ P.natDegree) : IsClosed P.filledJuliaSet :=
  filledJuliaSet_eq_iInter hd ▸
    isClosed_iInter fun n ↦ isClosed_le (P.polyIterate n).continuous.norm continuous_const

/-- For $\mathrm{natDegree}(P) \ge 2$, the filled Julia set $K(P)$ is bounded in $\mathbb{C}$. -/
theorem isBounded_filledJuliaSet {P : ℂ[X]} (hd : 2 ≤ P.natDegree) :
    Bornology.IsBounded P.filledJuliaSet :=
  isBounded_closedBall.subset (filledJuliaSet_subset_closedBall hd)

/-- For $\mathrm{natDegree}(P) \ge 2$, the filled Julia set $K(P)$ is compact. -/
theorem isCompact_filledJuliaSet {P : ℂ[X]} (hd : 2 ≤ P.natDegree) : IsCompact P.filledJuliaSet :=
  (isCompact_closedBall 0 P.escapeRadius).of_isClosed_subset
    (isClosed_filledJuliaSet hd) (filledJuliaSet_subset_closedBall hd)

/-- For $\mathrm{natDegree}(P) \ge 2$, the filled Julia set $K(P)$ is polynomially convex. -/
theorem isPolynomiallyConvex_filledJuliaSet {P : ℂ[X]} (hd : 2 ≤ P.natDegree) :
    Complex.IsPolynomiallyConvex P.filledJuliaSet :=
  filledJuliaSet_eq_iInter hd ▸ Complex.isPolynomiallyConvex_iInter fun n ↦
    Complex.isPolynomiallyConvex_setOf_norm_eval_le (P.polyIterate n) P.escapeRadius

/-- Supremum polynomial-convexity criterion for $K(P)$ when $\mathrm{natDegree}(P) \ge 2$. -/
theorem mem_filledJuliaSet_of_forall_norm_eval_le_sSup {P : ℂ[X]} (hd : 2 ≤ P.natDegree) {z : ℂ}
    (hz : ∀ Q : ℂ[X], ‖Q.eval z‖ ≤ sSup ((fun w ↦ ‖Q.eval w‖) '' P.filledJuliaSet)) :
    z ∈ P.filledJuliaSet :=
  (isPolynomiallyConvex_filledJuliaSet hd).mem_of_forall_norm_eval_le_sSup
    (isCompact_filledJuliaSet hd) (filledJuliaSet_nonempty hd) hz

/-- For $\mathrm{natDegree}(P) \ge 2$, the escaping set $I(P)$ is open in $\mathbb{C}$. -/
theorem isOpen_escapingSet {P : ℂ[X]} (hd : 2 ≤ P.natDegree) : IsOpen P.escapingSet :=
  (isClosed_filledJuliaSet hd).isOpen_compl

/-- For $\mathrm{natDegree}(P) \ge 2$, the escaping set $I(P)$ is nonempty. -/
theorem escapingSet_nonempty {P : ℂ[X]} (hd : 2 ≤ P.natDegree) : P.escapingSet.Nonempty := by
  refine ⟨((P.escapeRadius + 1 : ℝ) : ℂ),
    (mem_escapingSet_iff_exists_escapeRadius_lt hd).mpr ⟨0, ?_⟩⟩
  simp only [Function.iterate_zero_apply, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [P.escapeRadius_pos] : 0 ≤ P.escapeRadius + 1)]
  linarith

end InvarianceAndTopology

end Polynomial

/-! ### Periodic Attracting Basins in the Fatou Set and Polynomial Boundary Theorem -/

namespace Dynamics
private lemma preimage_iterate_fatouSet_subset {g : ℂ → ℂ} (hg : Differentiable ℂ g) (k : ℕ) :
    g^[k] ⁻¹' fatouSet g ⊆ fatouSet g := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ, preimage_comp]
    exact (preimage_mono ih).trans (preimage_fatouSet_subset hg)

/-- For entire $g$, attracting $p$-cycles have $\mathcal{A}_p(g, z_0) \subseteq \mathcal{F}(g)$. -/
theorem IsAttractingPeriodicPt.cycleAttractingBasin_subset_fatouSet {g : ℂ → ℂ} {p : ℕ} {z₀ : ℂ}
    (hg : Differentiable ℂ g) (hper : IsAttractingPeriodicPt g p z₀) :
    cycleAttractingBasin g p z₀ ⊆ fatouSet g := by
  obtain ⟨hp, hfix⟩ := isAttractingPeriodicPt_iff.mp hper
  obtain ⟨r, hr, hmaps, -, -, _⟩ := hfix.exists_ball_mapsTo_and_norm_iterate_le
    (ρ := (‖deriv (g^[p]) z₀‖ + 1) / 2) (by linarith [hfix.norm_deriv_lt_one])
    (by linarith [hfix.norm_deriv_lt_one])
  have hB_bdd : Bornology.IsBounded (⋃ q ∈ Finset.range p, (g^[q]) '' closedBall z₀ r) :=
    (Bornology.isBounded_biUnion_finset (Finset.range p)).mpr fun q _ ↦
      ((isCompact_closedBall z₀ r).image (hg.continuous.iterate q)).isBounded
  have hball_fatou : ball z₀ r ⊆ fatouSet g :=
    subset_fatouSet_of_mapsTo_bounded hg isOpen_ball hB_bdd fun n w hw ↦ by
      rw [(Nat.mod_add_div n p).symm, Function.iterate_add_apply, Function.iterate_mul]
      exact mem_biUnion (Finset.mem_range.mpr (Nat.mod_lt n hp))
        (mem_image_of_mem _ (ball_subset_closedBall (hmaps.iterate (n / p) hw)))
  intro z hz
  obtain ⟨j, hj, hzj⟩ := mem_cycleAttractingBasin_iff.mp hz
  rw [attractingBasin_iterate_eq_preimage hg.continuous hfix.isFixedPt hj.le] at hzj
  obtain ⟨N, hN⟩ := ((mem_attractingBasin_iff.mp hzj).eventually (ball_mem_nhds z₀ hr)).exists
  refine preimage_iterate_fatouSet_subset hg (p * N + (p - j)) ?_
  change g^[p * N + (p - j)] z ∈ fatouSet g
  rw [Function.iterate_add_apply, Function.iterate_mul]; exact hball_fatou hN

/-- For entire $g$, attracting fixed points have $\mathcal{A}(g, z_0) \subseteq \mathcal{F}(g)$. -/
theorem IsAttractingFixedPt.attractingBasin_subset_fatouSet {g : ℂ → ℂ} {z₀ : ℂ}
    (hg : Differentiable ℂ g) (hfix : IsAttractingFixedPt g z₀) :
    attractingBasin g z₀ ⊆ fatouSet g :=
  cycleAttractingBasin_one g z₀ ▸
    (isAttractingPeriodicPt_one_iff.mpr hfix).cycleAttractingBasin_subset_fatouSet hg

end Dynamics

namespace Polynomial

section FatouJuliaDecomposition
private lemma escapingSet_subset_fatouSet {P : ℂ[X]} (hd : 2 ≤ P.natDegree) :
    P.escapingSet ⊆ Dynamics.fatouSet P.eval := by
  have hW_fatou : {w : ℂ | P.escapeRadius < ‖w‖} ⊆ Dynamics.fatouSet P.eval :=
    Dynamics.subset_fatouSet_of_tendstoLocallyUniformlyCoboundedOn P.differentiable
      (isOpen_lt continuous_const continuous_norm) <|
      Dynamics.tendstoLocallyUniformlyCoboundedOn_iff.mpr fun _ hKW _ M ↦ by
        have htend : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k * P.escapeRadius) atTop atTop :=
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const P.escapeRadius_pos
        filter_upwards [(Filter.tendsto_atTop.mp htend) M] with k hk z hzK
        exact hk.trans ((mul_le_mul_of_nonneg_left (hKW hzK).le (by positivity)).trans
          (two_pow_mul_norm_le_norm_iterate_eval hd (hKW hzK).le k))
  intro z hz
  obtain ⟨N, hN⟩ := (mem_escapingSet_iff_exists_escapeRadius_lt hd).mp hz
  have hiter : ∀ k : ℕ, P.eval^[k] ⁻¹' Dynamics.fatouSet P.eval ⊆ Dynamics.fatouSet P.eval := by
    intro k; induction k with
    | zero => exact Subset.rfl
    | succ k ih =>
      rw [Function.iterate_succ, preimage_comp]
      exact (preimage_mono ih).trans (Dynamics.preimage_fatouSet_subset P.differentiable)
  exact hiter N (hW_fatou hN)

private lemma frontier_filledJuliaSet_subset_juliaSet {P : ℂ[X]} (hd : 2 ≤ P.natDegree) :
    frontier P.filledJuliaSet ⊆ Dynamics.juliaSet P.eval := by
  intro z₀ hz₀
  have hz₀_K : z₀ ∈ P.filledJuliaSet := (isClosed_filledJuliaSet hd).closure_eq ▸ hz₀.1
  rw [Dynamics.mem_juliaSet_iff, Dynamics.mem_fatouSet_iff, Dynamics.isExtendedNormalAt_iff]
  rintro ⟨V, hVo, _, hz₀V, hVext⟩
  obtain ⟨φ, hφ, ⟨h, _, hh_conv⟩ | hesc⟩ :=
    Dynamics.isExtendedNormalOn_iff.mp hVext (fun n ↦ P.eval^[n]) (fun n ↦ ⟨n, rfl⟩)
  · obtain ⟨w, hwV, hw_notK⟩ := not_subset.mp fun hsub ↦ hz₀.2 (interior_maximal hsub hVo hz₀V)
    exact not_tendsto_nhds_of_tendsto_atTop
      (((mem_escapingSet_iff_tendsto_norm_atTop hd).mp hw_notK).comp hφ.tendsto_atTop) _
      (hh_conv.tendsto_at hwV).norm
  · obtain ⟨k, hk⟩ := ((Dynamics.tendstoLocallyUniformlyCoboundedOn_iff.mp hesc)
      {z₀} (singleton_subset_iff.mpr hz₀V) isCompact_singleton (P.escapeRadius + 1)).exists
    linarith [hk z₀ (mem_singleton z₀),
      (mem_filledJuliaSet_iff_forall_norm_iterate_le hd).mp hz₀_K (φ k)]

/-- Fatou decomposition $\mathcal{F}(P) = \mathrm{int}(K(P)) \cup I(P)$ for degree $d \ge 2$. -/
theorem fatouSet_eval_eq {P : ℂ[X]} (hd : 2 ≤ P.natDegree) :
    Dynamics.fatouSet P.eval = interior P.filledJuliaSet ∪ P.escapingSet := by
  have hint_sub : interior P.filledJuliaSet ⊆ Dynamics.fatouSet P.eval :=
    Dynamics.subset_fatouSet_of_mapsTo_bounded (B := closedBall 0 P.escapeRadius) P.differentiable
      isOpen_interior isBounded_closedBall fun n _ hz ↦ by
        simpa [mem_closedBall, dist_zero_right] using
          (mem_filledJuliaSet_iff_forall_norm_iterate_le hd).mp (interior_subset hz) n
  refine Subset.antisymm (fun z hz ↦ ?_) (union_subset hint_sub (escapingSet_subset_fatouSet hd))
  by_cases hzK : z ∈ P.filledJuliaSet
  · exact Or.inl (by_contra fun hz_nint ↦
      (Dynamics.mem_juliaSet_iff.mp
        (frontier_filledJuliaSet_subset_juliaSet hd ⟨subset_closure hzK, hz_nint⟩)) hz)
  · exact Or.inr hzK

/-- Boundary identity $\mathcal{J}(P) = \partial K(P)$ for $\mathrm{natDegree}(P) \ge 2$. -/
theorem juliaSet_eval_eq_frontier_filledJuliaSet {P : ℂ[X]} (hd : 2 ≤ P.natDegree) :
    Dynamics.juliaSet P.eval = frontier P.filledJuliaSet := by
  refine Subset.antisymm (fun z hz ↦ ?_) (frontier_filledJuliaSet_subset_juliaSet hd)
  rw [Dynamics.mem_juliaSet_iff, fatouSet_eval_eq hd, mem_union, mem_escapingSet_iff, not_or,
    Classical.not_not] at hz
  exact ⟨subset_closure hz.2, hz.1⟩

/-- For $\mathrm{natDegree}(P) \ge 2$, the polynomial Julia set $\mathcal{J}(P)$ is nonempty. -/
theorem juliaSet_eval_nonempty {P : ℂ[X]} (hd : 2 ≤ P.natDegree) :
    (Dynamics.juliaSet P.eval).Nonempty := by
  rw [juliaSet_eval_eq_frontier_filledJuliaSet hd, nonempty_frontier_iff]
  refine ⟨filledJuliaSet_nonempty hd, fun huniv ↦ ?_⟩
  obtain ⟨w, hw⟩ := escapingSet_nonempty hd
  exact (mem_escapingSet_iff.mp hw) (huniv ▸ mem_univ w)

/-- For $\mathrm{natDegree}(P) \ge 2$, the polynomial Julia set $\mathcal{J}(P)$ is compact. -/
theorem isCompact_juliaSet_eval {P : ℂ[X]} (hd : 2 ≤ P.natDegree) :
    IsCompact (Dynamics.juliaSet P.eval) :=
  juliaSet_eval_eq_frontier_filledJuliaSet hd ▸
    (isCompact_filledJuliaSet hd).of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans (isClosed_filledJuliaSet hd).closure_eq.subset)

/-- For $\mathrm{natDegree}(P) \ge 2$, $\mathrm{int}(\mathcal{J}(P)) = \emptyset$. -/
theorem interior_juliaSet_eval {P : ℂ[X]} (hd : 2 ≤ P.natDegree) :
    interior (Dynamics.juliaSet P.eval) = ∅ := by
  rw [juliaSet_eval_eq_frontier_filledJuliaSet hd]
  have hsub := frontier_subset_closure.trans (isClosed_filledJuliaSet hd).closure_eq.subset
  exact eq_empty_of_forall_notMem fun _ hz ↦ (interior_subset hz).2 (interior_mono hsub hz)

end FatouJuliaDecomposition

/-! ### Dynamical Green's Function and Escape-Rate Approximants -/

section DynamicalGreen

/-- Escape-rate approximant $g_{P,n}(z) := d^{-n} \log \max(1, \lVert P^{[n]}(z) \rVert)$. -/
noncomputable def greenApprox (P : ℂ[X]) (n : ℕ) (z : ℂ) : ℝ :=
  ((P.natDegree : ℝ)⁻¹) ^ n * Real.log (max 1 ‖P.eval^[n] z‖)

/-- Definitional unfolding of `Polynomial.greenApprox`. -/
theorem greenApprox_def (P : ℂ[X]) (n : ℕ) (z : ℂ) :
    P.greenApprox n z = ((P.natDegree : ℝ)⁻¹) ^ n * Real.log (max 1 ‖P.eval^[n] z‖) := rfl

/-- The $0$-th escape-rate approximant equals $\log \max(1, \lVert z \rVert)$. -/
@[simp, grind =] theorem greenApprox_zero (P : ℂ[X]) (z : ℂ) :
    P.greenApprox 0 z = Real.log (max 1 ‖z‖) := by simp [greenApprox_def]

/-- Every escape-rate approximant `Polynomial.greenApprox` is nonnegative on $\mathbb{C}$. -/
theorem greenApprox_nonneg (P : ℂ[X]) (n : ℕ) (z : ℂ) : 0 ≤ P.greenApprox n z :=
  mul_nonneg (by positivity) (Real.log_nonneg (le_max_left 1 _))

private lemma continuous_log_max_one_norm : Continuous (fun w : ℂ ↦ Real.log (max 1 ‖w‖)) :=
  Real.continuousOn_log.comp_continuous (continuous_const.max continuous_norm)
    fun w ↦ ne_of_gt (zero_lt_one.trans_le (le_max_left 1 ‖w‖))

/-- Every escape-rate approximant `Polynomial.greenApprox` is continuous on $\mathbb{C}$. -/
theorem continuous_greenApprox (P : ℂ[X]) (n : ℕ) : Continuous (P.greenApprox n) :=
  continuous_const.mul (continuous_log_max_one_norm.comp (P.continuous.iterate n))

/-- Dynamical Green's function $G_P(z) := \lim_{n \to \infty} g_{P,n}(z)$ on $\mathbb{C}$. -/
noncomputable def dynamicalGreen (P : ℂ[X]) (z : ℂ) : ℝ :=
  limUnder atTop (fun n : ℕ ↦ P.greenApprox n z)

/-- Definitional unfolding of `Polynomial.dynamicalGreen`. -/
theorem dynamicalGreen_def (P : ℂ[X]) (z : ℂ) :
    P.dynamicalGreen z = limUnder atTop (fun n : ℕ ↦ P.greenApprox n z) := rfl

/-- Pointwise convergence evaluation rule for `Polynomial.dynamicalGreen`. -/
theorem dynamicalGreen_eq_of_tendsto {P : ℂ[X]} {z : ℂ} {l : ℝ}
    (h : Tendsto (fun n : ℕ ↦ P.greenApprox n z) atTop (𝓝 l)) :
    P.dynamicalGreen z = l := h.limUnder_eq

private noncomputable def greenStep (P : ℂ[X]) (w : ℂ) : ℝ :=
  (P.natDegree : ℝ)⁻¹ * Real.log (max 1 ‖P.eval w‖) - Real.log (max 1 ‖w‖)

private lemma greenApprox_eq_add_sum (P : ℂ[X]) (n : ℕ) (z : ℂ) :
    P.greenApprox n z = Real.log (max 1 ‖z‖) +
      ∑ k ∈ Finset.range n, ((P.natDegree : ℝ)⁻¹) ^ k * greenStep P (P.eval^[k] z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : P.greenApprox (n + 1) z - P.greenApprox n z =
        ((P.natDegree : ℝ)⁻¹) ^ n * greenStep P (P.eval^[n] z) := by
      simp only [greenApprox_def, greenStep, pow_succ, Function.iterate_succ_apply']; ring
    rw [Finset.sum_range_succ]; linarith

private lemma abs_log_le_two_mul_of_le_half {x δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hlo : 1 - δ ≤ x) (hhi : x ≤ 1 + δ) : |Real.log x| ≤ 2 * δ := by
  have hx_pos : 0 < x := by linarith
  have hinv_le : x⁻¹ ≤ 1 + 2 * δ := (inv_le_iff_one_le_mul₀' hx_pos).mpr (by nlinarith)
  have hlog_inv := (Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)).trans
    (sub_le_sub_right hinv_le 1)
  rw [Real.log_inv] at hlog_inv
  exact abs_le.mpr ⟨by linarith, (Real.log_le_sub_one_of_pos hx_pos).trans (by linarith)⟩

private lemma norm_greenStep_sub_inv_mul_log_leadingCoeff_le {P : ℂ[X]} (hd : 2 ≤ P.natDegree) :
    ∃ R ≥ P.escapeRadius, ∃ C ≥ 0, ∀ w : ℂ, R ≤ ‖w‖ →
      ‖greenStep P w - (P.natDegree : ℝ)⁻¹ * Real.log ‖P.leadingCoeff‖‖ ≤ C / ‖w‖ := by
  have ha : 0 < ‖P.leadingCoeff‖ := leadingCoeff_norm_pos_of_one_le_natDegree (by omega)
  have hd_pos : (0 : ℝ) < P.natDegree := by exact_mod_cast (by omega : 0 < P.natDegree)
  let C₀ : ℝ := (∑ k ∈ Finset.range P.natDegree, ‖P.coeff k‖) / ‖P.leadingCoeff‖
  have hC₀_nonneg : 0 ≤ C₀ := div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) ha.le
  refine ⟨max P.escapeRadius (2 * C₀ + 1), le_max_left _ _, 2 * C₀ / P.natDegree, by positivity,
    fun w hw ↦ ?_⟩
  have hwR : P.escapeRadius ≤ ‖w‖ := (le_max_left _ _).trans hw
  have hwC : 2 * C₀ + 1 ≤ ‖w‖ := (le_max_right _ _).trans hw
  have hw1 : 1 ≤ ‖w‖ := P.one_lt_escapeRadius.le.trans hwR
  have hw_pos : 0 < ‖w‖ := zero_lt_one.trans_le hw1
  have hPw1 : 1 ≤ ‖P.eval w‖ := by linarith [two_mul_norm_le_norm_eval hd hwR]
  let q : ℂ := P.eval w / (P.leadingCoeff * w ^ P.natDegree)
  have hdenom_ne : P.leadingCoeff * w ^ P.natDegree ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.mp ha.ne') (pow_ne_zero _ (norm_ne_zero_iff.mp hw_pos.ne'))
  let δ : ℝ := C₀ / ‖w‖
  have hq_sub : ‖q - 1‖ ≤ δ := by
    rw [div_sub_one hdenom_ne, norm_div, norm_mul, norm_pow]
    calc ‖P.eval w - P.leadingCoeff * w ^ P.natDegree‖ / (‖P.leadingCoeff‖ * ‖w‖ ^ P.natDegree)
        ≤ ((∑ k ∈ Finset.range P.natDegree, ‖P.coeff k‖) * ‖w‖ ^ (P.natDegree - 1)) /
            (‖P.leadingCoeff‖ * ‖w‖ ^ P.natDegree) := by
          gcongr; exact norm_eval_sub_leadingCoeff_mul_pow_le (by omega) hw1
      _ = C₀ * ‖w‖ ^ (P.natDegree - 1) / (‖w‖ * ‖w‖ ^ (P.natDegree - 1)) := by
          dsimp [C₀]; conv_rhs => rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          ring
      _ = δ := mul_div_mul_right C₀ ‖w‖ (pow_ne_zero _ hw_pos.ne')
  have hδ_half : δ ≤ 1 / 2 := by dsimp [δ]; rw [div_le_iff₀ hw_pos]; linarith
  have hq_lo : 1 - δ ≤ ‖q‖ := by
    have h := norm_add_le q (1 - q); rw [add_sub_cancel, norm_one, norm_sub_rev] at h; linarith
  have hq_hi : ‖q‖ ≤ 1 + δ := by
    have h := norm_add_le (1 : ℂ) (q - 1); rw [add_sub_cancel, norm_one] at h; linarith
  have hq_pos : 0 < ‖q‖ := by linarith
  have hdiff_eq : greenStep P w - (P.natDegree : ℝ)⁻¹ * Real.log ‖P.leadingCoeff‖ =
      (P.natDegree : ℝ)⁻¹ * Real.log ‖q‖ := by
    simp only [greenStep, max_eq_right hw1, max_eq_right hPw1]
    have hnorm_P : ‖P.eval w‖ = ‖P.leadingCoeff‖ * ‖w‖ ^ P.natDegree * ‖q‖ := by
      rw [← mul_div_cancel₀ (P.eval w) hdenom_ne, norm_mul, norm_mul, norm_pow]
    rw [hnorm_P, Real.log_mul (by positivity) hq_pos.ne', Real.log_mul ha.ne' (by positivity),
      Real.log_pow]
    calc (P.natDegree : ℝ)⁻¹ *
          (Real.log ‖P.leadingCoeff‖ + P.natDegree * Real.log ‖w‖ + Real.log ‖q‖) -
          Real.log ‖w‖ - (P.natDegree : ℝ)⁻¹ * Real.log ‖P.leadingCoeff‖
        = ((P.natDegree : ℝ)⁻¹ * P.natDegree - 1) * Real.log ‖w‖ +
            (P.natDegree : ℝ)⁻¹ * Real.log ‖q‖ := by ring
      _ = (P.natDegree : ℝ)⁻¹ * Real.log ‖q‖ := by
          rw [inv_mul_cancel₀ hd_pos.ne', sub_self, zero_mul, zero_add]
  rw [hdiff_eq, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hd_pos)]
  calc (P.natDegree : ℝ)⁻¹ * |Real.log ‖q‖| ≤ (P.natDegree : ℝ)⁻¹ * (2 * δ) :=
        mul_le_mul_of_nonneg_left
          (abs_log_le_two_mul_of_le_half (div_nonneg hC₀_nonneg hw_pos.le) hδ_half hq_lo hq_hi)
          (by positivity)
    _ = (2 * C₀ / P.natDegree) / ‖w‖ := by dsimp [δ]; ring

private lemma exists_norm_greenStep_le {P : ℂ[X]} (hd : 2 ≤ P.natDegree) :
    ∃ M ≥ 0, ∀ w : ℂ, ‖greenStep P w‖ ≤ M := by
  obtain ⟨R, hR, C, hC0, hfar⟩ := norm_greenStep_sub_inv_mul_log_leadingCoeff_le hd
  have hcont : Continuous (greenStep P) :=
    (continuous_const.mul (continuous_log_max_one_norm.comp P.continuous)).sub
      continuous_log_max_one_norm
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    hcont.continuousOn
  let M₂ : ℝ := C + ‖(P.natDegree : ℝ)⁻¹ * Real.log ‖P.leadingCoeff‖‖
  refine ⟨max 0 (max M₁ M₂), le_max_left _ _, fun w ↦ ?_⟩
  by_cases hw : ‖w‖ ≤ R
  · exact (hM₁ w (by simpa [mem_closedBall, dist_zero_right] using hw)).trans
      ((le_max_left M₁ M₂).trans (le_max_right 0 _))
  · push Not at hw
    have hdiv : C / ‖w‖ ≤ C := div_le_self hC0 (P.one_lt_escapeRadius.le.trans (hR.trans hw.le))
    have htri := norm_add_le (greenStep P w - (P.natDegree : ℝ)⁻¹ * Real.log ‖P.leadingCoeff‖)
      ((P.natDegree : ℝ)⁻¹ * Real.log ‖P.leadingCoeff‖)
    rw [sub_add_cancel] at htri
    have hM₂ : ‖greenStep P w‖ ≤ M₂ :=
      htri.trans (by dsimp [M₂]; gcongr; exact (hfar w hw.le).trans hdiv)
    exact hM₂.trans ((le_max_right M₁ M₂).trans (le_max_right 0 _))

private lemma inv_natDegree_lt_one {P : ℂ[X]} (hd : 2 ≤ P.natDegree) :
    (P.natDegree : ℝ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < P.natDegree))

private lemma summable_greenStep_series {P : ℂ[X]} (hd : 2 ≤ P.natDegree) (z : ℂ) :
    Summable (fun k : ℕ ↦ ((P.natDegree : ℝ)⁻¹) ^ k * greenStep P (P.eval^[k] z)) := by
  obtain ⟨M, _, hM⟩ := exists_norm_greenStep_le hd
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by positivity) (inv_natDegree_lt_one hd)).mul_left M) fun k ↦ ?_
  rw [norm_mul, norm_pow, Real.norm_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right (hM _) (by positivity)

private lemma dynamicalGreen_eq_log_add_tsum {P : ℂ[X]} (hd : 2 ≤ P.natDegree) (z : ℂ) :
    P.dynamicalGreen z = Real.log (max 1 ‖z‖) +
      ∑' k : ℕ, ((P.natDegree : ℝ)⁻¹) ^ k * greenStep P (P.eval^[k] z) := by
  refine dynamicalGreen_eq_of_tendsto ?_
  rw [_root_.funext fun n ↦ greenApprox_eq_add_sum P n z]
  exact tendsto_const_nhds.add (summable_greenStep_series hd z).hasSum.tendsto_sum_nat

/-- Uniform convergence $g_{P,n} \to G_P$ on $\mathbb{C}$ for $\mathrm{natDegree}(P) \ge 2$. -/
theorem tendstoUniformly_greenApprox {P : ℂ[X]} (hd : 2 ≤ P.natDegree) :
    TendstoUniformly (fun n z ↦ P.greenApprox n z) P.dynamicalGreen atTop := by
  obtain ⟨M, _, hM⟩ := exists_norm_greenStep_le hd
  have htsum := tendstoUniformly_tsum_nat
    ((summable_geometric_of_lt_one (by positivity) (inv_natDegree_lt_one hd)).mul_left M)
    (f := fun k z ↦ ((P.natDegree : ℝ)⁻¹) ^ k * greenStep P (P.eval^[k] z)) fun k z ↦ by
      rw [norm_mul, norm_pow, Real.norm_of_nonneg (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (hM _) (by positivity)
  rw [Metric.tendstoUniformly_iff] at htsum ⊢
  intro ε hε; filter_upwards [htsum ε hε] with n hn z
  simpa only [dynamicalGreen_eq_log_add_tsum hd z, greenApprox_eq_add_sum P n z, dist_add_left]
    using hn z

/-- Pointwise convergence $g_{P,n}(z) \to G_P(z)$ for $\mathrm{natDegree}(P) \ge 2$. -/
theorem tendsto_greenApprox {P : ℂ[X]} (hd : 2 ≤ P.natDegree) (z : ℂ) :
    Tendsto (fun n : ℕ ↦ P.greenApprox n z) atTop (𝓝 (P.dynamicalGreen z)) :=
  (tendstoUniformly_greenApprox hd).tendsto_at z

/-- For $\mathrm{natDegree}(P) \ge 2$, `Polynomial.dynamicalGreen` is continuous on $\mathbb{C}$. -/
theorem continuous_dynamicalGreen {P : ℂ[X]} (hd : 2 ≤ P.natDegree) :
    Continuous P.dynamicalGreen :=
  (tendstoUniformly_greenApprox hd).continuous
    (Eventually.of_forall P.continuous_greenApprox).frequently

/-- For $\mathrm{natDegree}(P) \ge 2$, $G_P(z) \ge 0$ for all $z \in \mathbb{C}$. -/
theorem dynamicalGreen_nonneg {P : ℂ[X]} (hd : 2 ≤ P.natDegree) (z : ℂ) :
    0 ≤ P.dynamicalGreen z :=
  ge_of_tendsto (tendsto_greenApprox hd z) (Eventually.of_forall fun n ↦ P.greenApprox_nonneg n z)

/-- Functional equation $G_P(P(z)) = d \cdot G_P(z)$ for $\mathrm{natDegree}(P) \ge 2$. -/
theorem dynamicalGreen_eval {P : ℂ[X]} (hd : 2 ≤ P.natDegree) (z : ℂ) :
    P.dynamicalGreen (P.eval z) = (P.natDegree : ℝ) * P.dynamicalGreen z := by
  have hd_ne : (P.natDegree : ℝ) ≠ 0 := by exact_mod_cast (by omega : P.natDegree ≠ 0)
  have hshift (n : ℕ) : P.greenApprox n (P.eval z) =
      (P.natDegree : ℝ) * P.greenApprox (n + 1) z := by
    simp only [greenApprox_def, pow_succ', Function.iterate_succ_apply]
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul]
  refine dynamicalGreen_eq_of_tendsto ?_; simp only [hshift]
  exact ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_greenApprox hd z)).const_mul _

/-- Iterated functional equation $G_P(P^{[k]}(z)) = d^k G_P(z)$ ($\mathrm{natDegree}(P) \ge 2$). -/
theorem dynamicalGreen_iterate_eval {P : ℂ[X]} (hd : 2 ≤ P.natDegree) (k : ℕ) (z : ℂ) :
    P.dynamicalGreen (P.eval^[k] z) = (P.natDegree : ℝ) ^ k * P.dynamicalGreen z := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', dynamicalGreen_eval hd, ih, pow_succ', mul_assoc]

/-- Composition-iterate invariance $G_{P^{[m]}}(z) = G_P(z)$ for degree $d \ge 2$ and $m \ge 1$. -/
theorem dynamicalGreen_polyIterate {P : ℂ[X]} (hd : 2 ≤ P.natDegree) {m : ℕ} (hm : 1 ≤ m)
    (z : ℂ) : (P.polyIterate m).dynamicalGreen z = P.dynamicalGreen z := by
  have heval : (P.polyIterate m).eval = P.eval^[m] := _root_.funext (fun x ↦ P.eval_polyIterate m x)
  have happrox (q : ℕ) : (P.polyIterate m).greenApprox q z = P.greenApprox (m * q) z := by
    simp only [greenApprox_def, natDegree_polyIterate, heval, ← Function.iterate_mul,
      Nat.cast_pow, inv_pow, ← pow_mul]
  refine dynamicalGreen_eq_of_tendsto ?_; simp only [happrox]
  exact (tendsto_greenApprox hd z).comp
    (StrictMono.tendsto_atTop fun _ _ hab ↦ Nat.mul_lt_mul_of_pos_left hab (by omega))

private lemma dynamicalGreen_le_of_isLinearConjugacy {P Q : ℂ[X]} {a b : ℂ}
    (hlin : P.IsLinearConjugacy Q a b) (hd : 2 ≤ P.natDegree) (z : ℂ) :
    Q.dynamicalGreen (a * z + b) ≤ P.dynamicalGreen z := by
  let K : ℝ := ‖a‖ + ‖b‖ + 1
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hlog_bound (w : ℂ) :
      Real.log (max 1 ‖a * w + b‖) ≤ Real.log K + Real.log (max 1 ‖w‖) := by
    have hmax_le : max 1 ‖a * w + b‖ ≤ K * max 1 ‖w‖ := by
      refine max_le (by dsimp [K]; nlinarith [le_max_left 1 ‖w‖, norm_nonneg a, norm_nonneg b]) ?_
      have htri : ‖a * w + b‖ ≤ ‖a‖ * ‖w‖ + ‖b‖ := (norm_add_le _ _).trans (by rw [norm_mul])
      dsimp [K]; nlinarith [le_max_left 1 ‖w‖, le_max_right 1 ‖w‖, norm_nonneg a, norm_nonneg b]
    rw [← Real.log_mul hK_pos.ne' (by positivity)]
    exact Real.log_le_log (zero_lt_one.trans_le (le_max_left 1 _)) hmax_le
  have hstep (n : ℕ) : Q.greenApprox n (a * z + b) ≤
      ((P.natDegree : ℝ)⁻¹) ^ n * Real.log K + P.greenApprox n z := by
    rw [greenApprox_def, greenApprox_def, ← hlin.natDegree_eq, ← hlin.iterate_eval_eq n z,
      ← mul_add]
    exact mul_le_mul_of_nonneg_left (hlog_bound _) (by positivity)
  have hrhs : Tendsto (fun n : ℕ ↦ ((P.natDegree : ℝ)⁻¹) ^ n * Real.log K + P.greenApprox n z)
      atTop (𝓝 (P.dynamicalGreen z)) := by
    simpa only [zero_mul, zero_add] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_natDegree_lt_one hd)).mul_const (Real.log K)).add (tendsto_greenApprox hd z)
  exact le_of_tendsto_of_tendsto (tendsto_greenApprox (hlin.natDegree_eq ▸ hd) (a * z + b)) hrhs
    (Eventually.of_forall hstep)

/-- Affine-conjugacy invariance $G_Q(a z + b) = G_P(z)$ for $\mathrm{natDegree}(P) \ge 2$. -/
theorem IsLinearConjugacy.dynamicalGreen_eq {P Q : ℂ[X]} {a b : ℂ}
    (hlin : P.IsLinearConjugacy Q a b) (hd : 2 ≤ P.natDegree) (z : ℂ) :
    Q.dynamicalGreen (a * z + b) = P.dynamicalGreen z := by
  refine le_antisymm (dynamicalGreen_le_of_isLinearConjugacy hlin hd z) ?_
  have hrev := dynamicalGreen_le_of_isLinearConjugacy hlin.symm (hlin.natDegree_eq ▸ hd) (a * z + b)
  rwa [ringInverse_linear_cancel hlin.1.ne_zero b z] at hrev

private lemma dynamicalGreen_pos_of_mem_escapingSet {P : ℂ[X]} (hd : 2 ≤ P.natDegree) {z : ℂ}
    (hz : z ∈ P.escapingSet) : 0 < P.dynamicalGreen z := by
  obtain ⟨M, _, hM⟩ := exists_norm_greenStep_le hd
  have hgeom := (summable_geometric_of_lt_one (by positivity) (inv_natDegree_lt_one hd)).mul_left M
  let B : ℝ := ∑' k : ℕ, M * ((P.natDegree : ℝ)⁻¹) ^ k
  obtain ⟨N, hN⟩ := ((Filter.tendsto_atTop.mp ((mem_escapingSet_iff_tendsto_norm_atTop hd).mp hz))
    (max 1 (Real.exp (B + 1)))).exists
  let w : ℂ := P.eval^[N] z
  have hdiff : |P.dynamicalGreen w - Real.log (max 1 ‖w‖)| ≤ B := by
    rw [← Real.norm_eq_abs, dynamicalGreen_eq_log_add_tsum hd w, add_sub_cancel_left]
    refine (norm_tsum_le_tsum_norm (summable_greenStep_series hd w).norm).trans
      (Summable.tsum_le_tsum (fun k ↦ ?_) (summable_greenStep_series hd w).norm hgeom)
    rw [norm_mul, norm_pow, Real.norm_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _) (by positivity)
  have hlog : B + 1 ≤ Real.log (max 1 ‖w‖) :=
    (Real.log_exp (B + 1)).symm.le.trans <|
      (Real.log_le_log (Real.exp_pos _) ((le_max_right 1 _).trans hN)).trans
        (Real.log_le_log (zero_lt_one.trans_le ((le_max_left 1 _).trans hN)) (le_max_right 1 _))
  have hposN : 1 ≤ P.dynamicalGreen w :=
    by linarith [neg_abs_le (P.dynamicalGreen w - Real.log (max 1 ‖w‖))]
  dsimp only [w] at hposN; rw [dynamicalGreen_iterate_eval hd N z] at hposN
  have hd_pow : (0 : ℝ) < (P.natDegree : ℝ) ^ N :=
    pow_pos (by exact_mod_cast (by omega : 0 < P.natDegree)) N
  by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonneg_of_nonpos hd_pow.le hle]

/-- Zero-locus characterization $G_P(z) = 0 \iff z \in K(P)$ for $\mathrm{natDegree}(P) \ge 2$. -/
theorem dynamicalGreen_eq_zero_iff {P : ℂ[X]} (hd : 2 ≤ P.natDegree) {z : ℂ} :
    P.dynamicalGreen z = 0 ↔ z ∈ P.filledJuliaSet := by
  refine ⟨fun h0 ↦ by_contra fun hz ↦ (dynamicalGreen_pos_of_mem_escapingSet hd hz).ne' h0,
    fun hz ↦ dynamicalGreen_eq_of_tendsto
      (squeeze_zero (g := fun n ↦ ((P.natDegree : ℝ)⁻¹) ^ n * Real.log P.escapeRadius)
        (fun n ↦ P.greenApprox_nonneg n z) (fun n ↦ ?_) ?_)⟩
  · rw [greenApprox_def]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans_le (le_max_left 1 _))
      (max_le P.one_lt_escapeRadius.le
        ((mem_filledJuliaSet_iff_forall_norm_iterate_le hd).mp hz n))) (by positivity)
  · simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_natDegree_lt_one hd)).mul_const (Real.log P.escapeRadius)

/-- Positivity characterization $0 < G_P(z) \iff z \in I(P)$ for $\mathrm{natDegree}(P) \ge 2$. -/
theorem dynamicalGreen_pos_iff {P : ℂ[X]} (hd : 2 ≤ P.natDegree) {z : ℂ} :
    0 < P.dynamicalGreen z ↔ z ∈ P.escapingSet := by
  rw [mem_escapingSet_iff, ← dynamicalGreen_eq_zero_iff hd]
  exact ⟨fun h ↦ h.ne', fun hne ↦ lt_of_le_of_ne (dynamicalGreen_nonneg hd z) (Ne.symm hne)⟩

/-- Pole asymptotic $G_P(z) - \log \lVert z \rVert - \frac{\log \lVert a_d \rVert}{d - 1} \to 0$. -/
theorem tendsto_dynamicalGreen_sub_log_norm {P : ℂ[X]} (hd : 2 ≤ P.natDegree) :
    Tendsto (fun z : ℂ ↦ P.dynamicalGreen z - Real.log ‖z‖ -
        Real.log ‖P.leadingCoeff‖ / ((P.natDegree : ℝ) - 1))
      (Bornology.cobounded ℂ) (𝓝 0) := by
  obtain ⟨R, hR_esc, C, hC0, hstep_bound⟩ := norm_greenStep_sub_inv_mul_log_leadingCoeff_le hd
  have hd2 : (2 : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hd
  set d : ℝ := (P.natDegree : ℝ)
  have hlt1 : d⁻¹ < 1 := inv_natDegree_lt_one hd
  have hgeom : Summable (fun k : ℕ ↦ (d⁻¹) ^ k) :=
    summable_geometric_of_lt_one (by positivity) hlt1
  have hconst_sum : ∑' k : ℕ, (d⁻¹) ^ k * (d⁻¹ * Real.log ‖P.leadingCoeff‖) =
      Real.log ‖P.leadingCoeff‖ / (d - 1) := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity) hlt1]
    have hd_ne : d ≠ 0 := by linarith
    have hd1_ne : d - 1 ≠ 0 := by linarith
    field_simp
  refine squeeze_zero_norm' ?_
    (tendsto_const_nhds.div_atTop tendsto_norm_cobounded_atTop :
      Tendsto (fun z : ℂ ↦ ((∑' k : ℕ, (d⁻¹) ^ k) * C) / ‖z‖) (Bornology.cobounded ℂ) (𝓝 0))
  refine (hasBasis_cobounded_compl_ball (0 : ℂ)).eventually_iff.mpr ⟨R, trivial, fun z hz ↦ ?_⟩
  have hzR : R ≤ ‖z‖ := by simpa [mem_ball, dist_zero_right, not_lt] using hz
  have hz_esc : P.escapeRadius ≤ ‖z‖ := hR_esc.trans hzR
  have hz1 : 1 ≤ ‖z‖ := P.one_lt_escapeRadius.le.trans hz_esc
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz1
  have hdiff_tsum : P.dynamicalGreen z - Real.log ‖z‖ - Real.log ‖P.leadingCoeff‖ / (d - 1) =
      ∑' k : ℕ, (d⁻¹) ^ k * (greenStep P (P.eval^[k] z) - d⁻¹ * Real.log ‖P.leadingCoeff‖) := by
    rw [dynamicalGreen_eq_log_add_tsum hd z, max_eq_right hz1, add_sub_cancel_left, ← hconst_sum,
      ← Summable.tsum_sub (summable_greenStep_series hd z) (hgeom.mul_right _)]
    congr 1; ext k; ring
  rw [hdiff_tsum]
  have hterm_le (k : ℕ) :
      ‖(d⁻¹) ^ k * (greenStep P (P.eval^[k] z) - d⁻¹ * Real.log ‖P.leadingCoeff‖)‖ ≤
        (d⁻¹) ^ k * (C / ‖z‖) := by
    have hk_ge_z : ‖z‖ ≤ ‖P.eval^[k] z‖ :=
      (one_mul ‖z‖).symm.le.trans <|
        (mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) hz_pos.le).trans
          (two_pow_mul_norm_le_norm_iterate_eval hd hz_esc k)
    rw [norm_mul, norm_pow, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((hstep_bound _ (hzR.trans hk_ge_z)).trans
      (div_le_div_of_nonneg_left hC0 hz_pos hk_ge_z)) (by positivity)
  have hsum_diff :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (hgeom.mul_right _)
  calc ‖∑' k : ℕ, (d⁻¹) ^ k * (greenStep P (P.eval^[k] z) - d⁻¹ * Real.log ‖P.leadingCoeff‖)‖
      ≤ ∑' k : ℕ, ‖(d⁻¹) ^ k * (greenStep P (P.eval^[k] z) - d⁻¹ * Real.log ‖P.leadingCoeff‖)‖ :=
        norm_tsum_le_tsum_norm hsum_diff
    _ ≤ ∑' k : ℕ, (d⁻¹) ^ k * (C / ‖z‖) :=
        Summable.tsum_le_tsum hterm_le hsum_diff (hgeom.mul_right _)
    _ = ((∑' k : ℕ, (d⁻¹) ^ k) * C) / ‖z‖ := by rw [tsum_mul_right, mul_div_assoc]

/-- Monic pole asymptotic $G_P(z) - \log \lVert z \rVert \to 0$ as $\lVert z \rVert \to \infty$. -/
theorem tendsto_dynamicalGreen_sub_log_norm_of_monic {P : ℂ[X]} (hd : 2 ≤ P.natDegree)
    (hmon : P.Monic) :
    Tendsto (fun z : ℂ ↦ P.dynamicalGreen z - Real.log ‖z‖) (Bornology.cobounded ℂ) (𝓝 0) := by
  have h := tendsto_dynamicalGreen_sub_log_norm hd
  rw [hmon.leadingCoeff, norm_one, Real.log_one, zero_div] at h
  simpa only [sub_zero] using h

private lemma iterate_eval_X_pow (d n : ℕ) (z : ℂ) :
    ((X ^ d : ℂ[X]).eval)^[n] z = z ^ (d ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, eval_pow, eval_X, ← pow_mul, ← pow_succ]

/-- For every integer $d \ge 2$, $K(X^d) = \overline{B}(0, 1)$. -/
theorem filledJuliaSet_X_pow {d : ℕ} (hd : 2 ≤ d) :
    (X ^ d : ℂ[X]).filledJuliaSet = closedBall 0 1 := by
  ext z; rw [mem_filledJuliaSet_iff, mem_closedBall, dist_zero_right]
  refine ⟨fun hbdd ↦ ?_, fun hz ↦ (isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset ?_⟩
  · by_contra hlt; push Not at hlt
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
    have hpow_top : Tendsto (fun n : ℕ ↦ ‖z‖ ^ (d ^ n)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hlt).comp
        (Filter.tendsto_atTop.mpr fun N ↦ eventually_atTop.mpr
          ⟨N, fun k hk ↦ hk.trans (Nat.lt_pow_self (by omega : 1 < d)).le⟩)
    obtain ⟨n, hn⟩ := ((Filter.tendsto_atTop.mp hpow_top) (C + 1)).exists
    have hleC : ‖((X ^ d : ℂ[X]).eval)^[n] z‖ ≤ C := hC _ ⟨n, rfl⟩
    rw [iterate_eval_X_pow, norm_pow] at hleC; linarith
  · rintro _ ⟨n, rfl⟩; dsimp only
    rw [iterate_eval_X_pow, mem_closedBall, dist_zero_right, norm_pow]
    exact pow_le_one₀ (norm_nonneg z) hz

/-- For every integer $d \ge 2$, $I(X^d) = \{z \in \mathbb{C} \mid 1 < \lVert z \rVert\}$. -/
theorem escapingSet_X_pow {d : ℕ} (hd : 2 ≤ d) :
    (X ^ d : ℂ[X]).escapingSet = {z : ℂ | 1 < ‖z‖} := by
  ext z; simp [mem_escapingSet_iff, filledJuliaSet_X_pow hd, mem_closedBall, dist_zero_right]

/-- For every integer $d \ge 2$, $G_{X^d}(z) = \log \max(1, \lVert z \rVert)$ on $\mathbb{C}$. -/
theorem dynamicalGreen_X_pow {d : ℕ} (hd : 2 ≤ d) (z : ℂ) :
    (X ^ d : ℂ[X]).dynamicalGreen z = Real.log (max 1 ‖z‖) := by
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have happrox (n : ℕ) : (X ^ d : ℂ[X]).greenApprox n z = Real.log (max 1 ‖z‖) := by
    rw [greenApprox_def, natDegree_X_pow, iterate_eval_X_pow, norm_pow]
    have hmax_pow : max 1 (‖z‖ ^ (d ^ n)) = (max 1 ‖z‖) ^ (d ^ n) := by
      rcases le_total 1 ‖z‖ with h1 | h1
      · rw [max_eq_right h1, max_eq_right (one_le_pow₀ h1)]
      · rw [max_eq_left h1, max_eq_left (pow_le_one₀ (norm_nonneg z) h1), one_pow]
    rw [hmax_pow, Real.log_pow, Nat.cast_pow, ← mul_assoc, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero n hd_ne), one_mul]
  refine dynamicalGreen_eq_of_tendsto ?_; simp only [happrox]; exact tendsto_const_nhds

/-- Witness on $X^2$: $0 \in K(X^2)$, $G_{X^2}(0) = 0$, $2 \in I(X^2)$, $G_{X^2}(2) = \log 2$. -/
theorem filledJuliaSet_and_dynamicalGreen_X_sq :
    (0 : ℂ) ∈ (X ^ 2 : ℂ[X]).filledJuliaSet ∧
      (2 : ℂ) ∈ (X ^ 2 : ℂ[X]).escapingSet ∧
      (X ^ 2 : ℂ[X]).dynamicalGreen 0 = 0 ∧
      (X ^ 2 : ℂ[X]).dynamicalGreen 2 = Real.log 2 ∧
      0 < (X ^ 2 : ℂ[X]).dynamicalGreen 2 :=
  ⟨by rw [filledJuliaSet_X_pow le_rfl]; simp,
   by rw [escapingSet_X_pow le_rfl]; norm_num,
   by rw [dynamicalGreen_X_pow le_rfl]; simp,
   by rw [dynamicalGreen_X_pow le_rfl]; norm_num,
   by rw [dynamicalGreen_X_pow le_rfl]; norm_num; exact Real.log_pos (by norm_num)⟩

end DynamicalGreen

end Polynomial
