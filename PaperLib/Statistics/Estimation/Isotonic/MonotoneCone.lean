module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Order.Interval.Finset.Fin

/-!
# Monotone Cones, Isotonic Euclidean Projection, and Max--Min Representations

Finite-dimensional monotone cones $\mathcal{C}_n = \{x : x_0 \le \dots \le x_{n-1}\}$ and
lower-bounded monotone cones $\mathcal{C}_{n, c} = \{x \in \mathcal{C}_n : \forall i, c \le x_i\}$
on `Fin n → ℝ`, bridged to the Hilbert space `EuclideanSpace ℝ (Fin n)` via `WithLp.toLp 2` and
`WithLp.ofLp`. This module constructs `isotonicProj` and `lowerBoundedIsotonicProj` (with
`nonnegIsotonicProj := lowerBoundedIsotonicProj 0`), proving KKT variational characterizations,
1-Lipschitz continuity, Borel measurability, PAVA block orthogonality, Németh--Németh clipping,
max--min and min--max formulas, monotonicity, and deterministic Zhang pointwise error bounds.

## Main declarations

- `PaperLib.ProbabilityTheory.monotoneCone`,
  `PaperLib.ProbabilityTheory.lowerBoundedMonotoneCone`,
  `PaperLib.ProbabilityTheory.nonnegMonotoneCone`: monotone, lower-bounded monotone, and nonnegative
  monotone cones on `Fin n → ℝ` with convexity, closedness, nonemptiness, nonnegative scaling,
  and constant-shift invariance.
- `PaperLib.ProbabilityTheory.isotonicProj`,
  `PaperLib.ProbabilityTheory.lowerBoundedIsotonicProj`,
  `PaperLib.ProbabilityTheory.nonnegIsotonicProj`: unique Euclidean metric projections onto the
  monotone and lower-bounded monotone cones, together with infimum-distance characterizations,
  optimality, uniqueness, KKT inner-product characterizations, 1-Lipschitz stability, continuity,
  and measurability.
- `PaperLib.ProbabilityTheory.sum_fun_isotonicProj_mul_sub_eq_zero`,
  `PaperLib.ProbabilityTheory.sum_isotonicProj_eq_sum`,
  `PaperLib.ProbabilityTheory.sum_isotonicProj_mul_eq_sum_sq`,
  `PaperLib.ProbabilityTheory.sum_max_isotonicProj_mul_eq`,
  `PaperLib.ProbabilityTheory.sum_nonnegIsotonicProj_mul_eq_sum_sq`: PAVA block-invariance
  orthogonality identities and Bellec's nonnegative-cone identity.
- `PaperLib.ProbabilityTheory.nonnegIsotonicProj_eq_max_zero`,
  `PaperLib.ProbabilityTheory.lowerBoundedIsotonicProj_eq_max`: Németh--Németh clipping theorems
  reducing lower-bounded isotonic projection to coordinatewise $\max(\hat{y}_i, c)$.
- `PaperLib.ProbabilityTheory.blockAvg`,
  `PaperLib.ProbabilityTheory.isotonicProj_eq_max_min`,
  `PaperLib.ProbabilityTheory.isotonicProj_eq_min_max`,
  `PaperLib.ProbabilityTheory.isotonicProj_mono`,
  `PaperLib.ProbabilityTheory.isotonicProj_add_sub_le`,
  `PaperLib.ProbabilityTheory.sub_isotonicProj_add_le`:
  interval block averages, max--min and min--max representations, monotonicity, and deterministic
  Zhang pointwise error bounds.

## References

* M. Ayer, H. D. Brunk, G. M. Ewing, W. T. Reid, and E. Silverman,
  *An empirical distribution function for sampling with incomplete information*,
  Ann. Math. Statist. **26** (1955), 641–647, doi:10.1214/aoms/1177728423.
* R. E. Barlow, D. J. Bartholomew, J. M. Bremner, and H. D. Brunk,
  *Statistical Inference under Order Restrictions*, Wiley, London, 1972, ISBN 978-0-471-04970-8.
* P. C. Bellec, *Sharp oracle inequalities for least squares estimators in shape restricted
  regression*, Ann. Statist. **46** (2018), no. 2, 745–776, doi:10.1214/17-aos1566.
* A. B. Németh and S. Z. Németh, *How to project onto the monotone nonnegative cone using Pool
  Adjacent Violators type algorithms*, 2012.
* T. Robertson, F. T. Wright, and R. L. Dykstra, *Order Restricted Statistical Inference*,
  Wiley, Chichester, 1988, ISBN 978-0-471-91787-8.
* C.-H. Zhang, *Risk bounds in isotonic regression*, Ann. Statist. **30** (2002), no. 2,
  528–555, doi:10.1214/aos/1021379864.
* Shamindra Shrotriya, Matey Neykov, *Adversarial Sign-Corrupted Isotonic Regression*,
  arXiv:2207.07075 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### Monotone and Lower-Bounded Monotone Cones -/

section MonotoneCones

/-- The monotone cone
$\mathcal{C}_n = \{x : \mathrm{Fin}\, n \to \mathbb{R} \mid \mathrm{Monotone}\, x\}$. -/
@[expose] def monotoneCone (n : ℕ) : Set (Fin n → ℝ) := {x | Monotone x}

/-- Unfolding lemma for `monotoneCone`. -/
lemma monotoneCone_def (n : ℕ) : monotoneCone n = {x : Fin n → ℝ | Monotone x} := rfl

/-- Membership characterization for `monotoneCone`. -/
@[simp, grind =] lemma mem_monotoneCone_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ monotoneCone n ↔ Monotone x := Iff.rfl

/-- The monotone cone is convex. -/
theorem convex_monotoneCone (n : ℕ) : Convex ℝ (monotoneCone n) := by
  intro x hx y hy a b ha hb _ i j hij
  exact add_le_add (mul_le_mul_of_nonneg_left (hx hij) ha) (mul_le_mul_of_nonneg_left (hy hij) hb)

/-- The monotone cone is closed in the product topology on `Fin n → ℝ`. -/
theorem isClosed_monotoneCone (n : ℕ) : IsClosed (monotoneCone n) := by
  have heq : monotoneCone n =
      ⋂ (p : {p : Fin n × Fin n // p.1 ≤ p.2}), {x : Fin n → ℝ | x p.val.1 ≤ x p.val.2} := by
    ext x
    simp only [mem_monotoneCone_iff, Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall, Prod.forall]
    exact Iff.rfl
  rw [heq]
  exact isClosed_iInter fun p ↦ isClosed_le (continuous_apply p.val.1) (continuous_apply p.val.2)

/-- The monotone cone is nonempty (it contains `0`). -/
theorem nonempty_monotoneCone (n : ℕ) : (monotoneCone n).Nonempty := ⟨0, fun _ _ _ ↦ le_rfl⟩

/-- Nonnegative scalar multiples preserve membership in `monotoneCone`. -/
theorem smul_mem_monotoneCone {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ monotoneCone n)
    {a : ℝ} (ha : 0 ≤ a) : a • x ∈ monotoneCone n :=
  fun _ _ hij ↦ mul_le_mul_of_nonneg_left (hx hij) ha

/-- Adding a constant vector preserves membership in `monotoneCone`. -/
theorem add_const_mem_monotoneCone {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ monotoneCone n) (c : ℝ) :
    (fun i ↦ x i + c) ∈ monotoneCone n :=
  fun _ _ hij ↦ add_le_add_left (hx hij) c

/-- The lower-bounded monotone cone
$\mathcal{C}_{n, c} = \{x : \mathrm{Fin}\, n \to \mathbb{R} \mid
\mathrm{Monotone}\, x \land \forall i,\, c \le x_i\}$. -/
@[expose] def lowerBoundedMonotoneCone (n : ℕ) (c : ℝ) : Set (Fin n → ℝ) :=
  {x | Monotone x ∧ ∀ i, c ≤ x i}

/-- Unfolding lemma for `lowerBoundedMonotoneCone`. -/
lemma lowerBoundedMonotoneCone_def (n : ℕ) (c : ℝ) :
    lowerBoundedMonotoneCone n c = {x : Fin n → ℝ | Monotone x ∧ ∀ i, c ≤ x i} := rfl

/-- Membership characterization for `lowerBoundedMonotoneCone`. -/
lemma mem_lowerBoundedMonotoneCone_iff {n : ℕ} {c : ℝ} {x : Fin n → ℝ} :
    x ∈ lowerBoundedMonotoneCone n c ↔ Monotone x ∧ ∀ i, c ≤ x i := Iff.rfl

/-- The nonnegative monotone cone $\mathcal{C}_{n, 0} = \{x \in \mathcal{C}_n : x \ge 0\}$. -/
@[expose] def nonnegMonotoneCone (n : ℕ) : Set (Fin n → ℝ) := lowerBoundedMonotoneCone n 0

/-- Unfolding lemma for `nonnegMonotoneCone`. -/
lemma nonnegMonotoneCone_def (n : ℕ) :
    nonnegMonotoneCone n = lowerBoundedMonotoneCone n 0 := rfl

/-- Membership characterization for `nonnegMonotoneCone`. -/
lemma mem_nonnegMonotoneCone_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ nonnegMonotoneCone n ↔ Monotone x ∧ ∀ i, 0 ≤ x i := Iff.rfl

/-- Every element of `lowerBoundedMonotoneCone n c` belongs to `monotoneCone n`. -/
lemma lowerBoundedMonotoneCone_subset_monotoneCone (n : ℕ) (c : ℝ) :
    lowerBoundedMonotoneCone n c ⊆ monotoneCone n := fun _ hx ↦ hx.1

/-- The lower-bounded monotone cone is convex. -/
theorem convex_lowerBoundedMonotoneCone (n : ℕ) (c : ℝ) :
    Convex ℝ (lowerBoundedMonotoneCone n c) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_monotoneCone n hx.1 hy.1 ha hb hab, fun i ↦ ?_⟩
  change c ≤ a * x i + b * y i
  calc
    c = (a + b) * c := by rw [hab, one_mul]
    _ = a * c + b * c := add_mul a b c
    _ ≤ a * x i + b * y i :=
      add_le_add (mul_le_mul_of_nonneg_left (hx.2 i) ha) (mul_le_mul_of_nonneg_left (hy.2 i) hb)

/-- The lower-bounded monotone cone is closed in `Fin n → ℝ`. -/
theorem isClosed_lowerBoundedMonotoneCone (n : ℕ) (c : ℝ) :
    IsClosed (lowerBoundedMonotoneCone n c) := by
  have heq : lowerBoundedMonotoneCone n c =
      monotoneCone n ∩ ⋂ i : Fin n, {x : Fin n → ℝ | c ≤ x i} := by
    ext x
    simp only [mem_lowerBoundedMonotoneCone_iff, Set.mem_inter_iff, mem_monotoneCone_iff,
      Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  exact (isClosed_monotoneCone n).inter
    (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i))

/-- The lower-bounded monotone cone is nonempty (it contains the constant vector `fun _ ↦ c`). -/
theorem nonempty_lowerBoundedMonotoneCone (n : ℕ) (c : ℝ) :
    (lowerBoundedMonotoneCone n c).Nonempty :=
  ⟨fun _ ↦ c, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩

/-- Nonnegative scalar multiples preserve membership in `nonnegMonotoneCone`. -/
theorem smul_mem_nonnegMonotoneCone {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ nonnegMonotoneCone n)
    {a : ℝ} (ha : 0 ≤ a) : a • x ∈ nonnegMonotoneCone n :=
  ⟨smul_mem_monotoneCone hx.1 ha, fun i ↦ mul_nonneg ha (hx.2 i)⟩

end MonotoneCones

/-! ### Private Hilbert-Space Projection Engine on `EuclideanSpace ℝ (Fin n)` -/

section HilbertProjectionEngine

private lemma lpImage_isClosed {n : ℕ} {S : Set (Fin n → ℝ)} (hcl : IsClosed S) :
    IsClosed (WithLp.toLp 2 '' S) := by
  have heq : WithLp.toLp 2 '' S = (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹' S := by
    ext x; exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨WithLp.ofLp x, hx, rfl⟩⟩
  exact heq ▸ hcl.preimage (PiLp.continuous_ofLp 2 fun _ : Fin n ↦ ℝ)

private lemma lpImage_convex {n : ℕ} {S : Set (Fin n → ℝ)} (hconv : Convex ℝ S) :
    Convex ℝ (WithLp.toLp 2 '' S) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  exact ⟨a • x + b • y, hconv hx hy ha hb hab, rfl⟩

private lemma lp_norm_sq_sub {n : ℕ} (y x : Fin n → ℝ) :
    ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ ^ 2 = ∑ i : Fin n, (y i - x i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; rfl

private lemma lp_inner_sub {n : ℕ} (y v w : Fin n → ℝ) :
    ⟪WithLp.toLp 2 y - WithLp.toLp 2 v, WithLp.toLp 2 w - WithLp.toLp 2 v⟫_ℝ =
      ∑ i : Fin n, (y i - v i) * (w i - v i) := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (w i - v i) (y i - v i)

private noncomputable def closedConvexProjLp {n : ℕ} {S : Set (Fin n → ℝ)}
    (hne : S.Nonempty) (hcl : IsClosed S) (hconv : Convex ℝ S) (y : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  Classical.choose <| exists_norm_eq_iInf_of_complete_convex (hne.image _)
    (lpImage_isClosed hcl).isComplete (lpImage_convex hconv) (WithLp.toLp 2 y)

private noncomputable def closedConvexProj {n : ℕ} {S : Set (Fin n → ℝ)}
    (hne : S.Nonempty) (hcl : IsClosed S) (hconv : Convex ℝ S) (y : Fin n → ℝ) : Fin n → ℝ :=
  WithLp.ofLp (closedConvexProjLp hne hcl hconv y)

private lemma closedConvexProj_mem {n : ℕ} {S : Set (Fin n → ℝ)}
    (hne : S.Nonempty) (hcl : IsClosed S) (hconv : Convex ℝ S) (y : Fin n → ℝ) :
    closedConvexProj hne hcl hconv y ∈ S := by
  have hmem : closedConvexProjLp hne hcl hconv y ∈ WithLp.toLp 2 '' S :=
    (Classical.choose_spec <| exists_norm_eq_iInf_of_complete_convex (hne.image _)
      (lpImage_isClosed hcl).isComplete (lpImage_convex hconv) (WithLp.toLp 2 y)).1
  rcases hmem with ⟨x, hx, hxeq⟩
  have hof : closedConvexProj hne hcl hconv y = x := congrArg WithLp.ofLp hxeq.symm
  exact hof ▸ hx

private lemma closedConvexProj_norm_eq_iInf {n : ℕ} {S : Set (Fin n → ℝ)}
    (hne : S.Nonempty) (hcl : IsClosed S) (hconv : Convex ℝ S) (y : Fin n → ℝ) :
    ‖WithLp.toLp 2 y - WithLp.toLp 2 (closedConvexProj hne hcl hconv y)‖ =
      ⨅ w : (WithLp.toLp 2 '' S), ‖WithLp.toLp 2 y - w‖ :=
  (Classical.choose_spec <| exists_norm_eq_iInf_of_complete_convex (hne.image _)
    (lpImage_isClosed hcl).isComplete (lpImage_convex hconv) (WithLp.toLp 2 y)).2

private lemma closedConvexProj_inner_le_zero {n : ℕ} {S : Set (Fin n → ℝ)}
    (hne : S.Nonempty) (hcl : IsClosed S) (hconv : Convex ℝ S) (y : Fin n → ℝ)
    {w : Fin n → ℝ} (hw : w ∈ S) :
    ∑ i : Fin n, (y i - closedConvexProj hne hcl hconv y i) *
      (w i - closedConvexProj hne hcl hconv y i) ≤ 0 := by
  rw [← lp_inner_sub]
  exact (norm_eq_iInf_iff_real_inner_le_zero (lpImage_convex hconv)
    ⟨_, closedConvexProj_mem hne hcl hconv y, rfl⟩).mp
      (closedConvexProj_norm_eq_iInf hne hcl hconv y) (WithLp.toLp 2 w) ⟨w, hw, rfl⟩

private lemma closedConvexProj_min_sq {n : ℕ} {S : Set (Fin n → ℝ)}
    (hne : S.Nonempty) (hcl : IsClosed S) (hconv : Convex ℝ S) (y : Fin n → ℝ)
    {x : Fin n → ℝ} (hx : x ∈ S) :
    ∑ i : Fin n, (y i - closedConvexProj hne hcl hconv y i) ^ 2 ≤
      ∑ i : Fin n, (y i - x i) ^ 2 := by
  let p := closedConvexProj hne hcl hconv y
  have hkk := closedConvexProj_inner_le_zero hne hcl hconv y hx
  have hident : ∑ i : Fin n, (y i - x i) ^ 2 =
      (∑ i : Fin n, (y i - p i) ^ 2) - 2 * (∑ i : Fin n, (y i - p i) * (x i - p i)) +
        ∑ i : Fin n, (x i - p i) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (x i - p i)]

private lemma eq_of_sum_sub_sq_nonpos {n : ℕ} {v p : Fin n → ℝ}
    (hsq : ∑ i : Fin n, (v i - p i) ^ 2 ≤ 0) : v = p := by
  have hzero := le_antisymm hsq (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hpt := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (v i - p i))).mp hzero
  ext i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hpt i (Finset.mem_univ i)))

private lemma closedConvexProj_iff_inner_le_zero {n : ℕ} {S : Set (Fin n → ℝ)}
    (hne : S.Nonempty) (hcl : IsClosed S) (hconv : Convex ℝ S) (y v : Fin n → ℝ) :
    v = closedConvexProj hne hcl hconv y ↔
      v ∈ S ∧ ∀ w ∈ S, ∑ i : Fin n, (y i - v i) * (w i - v i) ≤ 0 := by
  constructor
  · rintro rfl
    exact ⟨closedConvexProj_mem hne hcl hconv y,
      fun w hw ↦ closedConvexProj_inner_le_zero hne hcl hconv y hw⟩
  · rintro ⟨hv, hkk⟩
    let p := closedConvexProj hne hcl hconv y
    have h1 := closedConvexProj_inner_le_zero hne hcl hconv y hv
    have h2 := hkk p (closedConvexProj_mem hne hcl hconv y)
    refine eq_of_sum_sub_sq_nonpos ?_
    have hid : ∑ i : Fin n, (v i - p i) ^ 2 =
        (∑ i : Fin n, (y i - p i) * (v i - p i)) +
          (∑ i : Fin n, (y i - v i) * (p i - v i)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith

private lemma closedConvexProj_unique {n : ℕ} {S : Set (Fin n → ℝ)}
    (hne : S.Nonempty) (hcl : IsClosed S) (hconv : Convex ℝ S) {y v : Fin n → ℝ}
    (hv : v ∈ S) (hmin : ∀ x ∈ S, ∑ i : Fin n, (y i - v i) ^ 2 ≤ ∑ i : Fin n, (y i - x i) ^ 2) :
    v = closedConvexProj hne hcl hconv y := by
  let p := closedConvexProj hne hcl hconv y
  have h1 := closedConvexProj_inner_le_zero hne hcl hconv y hv
  have hle := hmin p (closedConvexProj_mem hne hcl hconv y)
  have hident : ∑ i : Fin n, (y i - v i) ^ 2 =
      (∑ i : Fin n, (y i - p i) ^ 2) - 2 * (∑ i : Fin n, (y i - p i) * (v i - p i)) +
        ∑ i : Fin n, (v i - p i) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  exact eq_of_sum_sub_sq_nonpos (by linarith)

private lemma closedConvexProj_eq_self_of_mem {n : ℕ} {S : Set (Fin n → ℝ)}
    (hne : S.Nonempty) (hcl : IsClosed S) (hconv : Convex ℝ S) {y : Fin n → ℝ} (hy : y ∈ S) :
    closedConvexProj hne hcl hconv y = y :=
  ((closedConvexProj_iff_inner_le_zero hne hcl hconv y y).mpr ⟨hy, fun _ _ ↦ by simp⟩).symm

private lemma sum_sq_closedConvexProj_sub_le {n : ℕ} {S : Set (Fin n → ℝ)}
    (hne : S.Nonempty) (hcl : IsClosed S) (hconv : Convex ℝ S) (y z : Fin n → ℝ) :
    ∑ i : Fin n, (closedConvexProj hne hcl hconv y i - closedConvexProj hne hcl hconv z i) ^ 2 ≤
      ∑ i : Fin n, (y i - z i) ^ 2 := by
  let py := closedConvexProj hne hcl hconv y
  let pz := closedConvexProj hne hcl hconv z
  have h1 := closedConvexProj_inner_le_zero hne hcl hconv y (closedConvexProj_mem hne hcl hconv z)
  have h2 := closedConvexProj_inner_le_zero hne hcl hconv z (closedConvexProj_mem hne hcl hconv y)
  have hid : ∑ i : Fin n, (py i - pz i) ^ 2 - ∑ i : Fin n, (y i - z i) * (py i - pz i) =
      (∑ i : Fin n, (y i - py i) * (pz i - py i)) +
        (∑ i : Fin n, (z i - pz i) * (py i - pz i)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hexp : ∑ i : Fin n, ((y i - z i) - (py i - pz i)) ^ 2 =
      (∑ i : Fin n, (y i - z i) ^ 2) - 2 * (∑ i : Fin n, (y i - z i) * (py i - pz i)) +
        ∑ i : Fin n, (py i - pz i) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ((y i - z i) - (py i - pz i))]

private lemma continuous_closedConvexProj {n : ℕ} {S : Set (Fin n → ℝ)}
    (hne : S.Nonempty) (hcl : IsClosed S) (hconv : Convex ℝ S) :
    Continuous (closedConvexProj hne hcl hconv) := by
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun u ↦ WithLp.toLp 2 (closedConvexProj hne hcl hconv (WithLp.ofLp u))
  have hlip : LipschitzWith 1 F := LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hsq : ‖F u - F v‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
      rw [lp_norm_sq_sub, EuclideanSpace.real_norm_sq_eq]
      exact sum_sq_closedConvexProj_sub_le hne hcl hconv (WithLp.ofLp u) (WithLp.ofLp v)
    nlinarith [norm_nonneg (F u - F v), norm_nonneg (u - v)]
  exact (PiLp.continuous_ofLp 2 fun _ : Fin n ↦ ℝ).comp
    (hlip.continuous.comp (PiLp.continuous_toLp 2 fun _ : Fin n ↦ ℝ))

end HilbertProjectionEngine

/-! ### Euclidean Projections onto Monotone and Lower-Bounded Monotone Cones -/

section IsotonicProjections

/-- The Euclidean metric projection of `y : Fin n → ℝ` onto `monotoneCone n` (isotonic
regression). -/
noncomputable def isotonicProj {n : ℕ} (y : Fin n → ℝ) : Fin n → ℝ :=
  closedConvexProj (nonempty_monotoneCone n) (isClosed_monotoneCone n) (convex_monotoneCone n) y

/-- Hilbert-space infimum-distance characterization of `isotonicProj`. -/
lemma isotonicProj_def {n : ℕ} (y : Fin n → ℝ) :
    isotonicProj y ∈ monotoneCone n ∧
      ‖WithLp.toLp 2 y - WithLp.toLp 2 (isotonicProj y)‖ =
        ⨅ w : (WithLp.toLp 2 '' monotoneCone n), ‖WithLp.toLp 2 y - w‖ :=
  ⟨closedConvexProj_mem _ _ _ y, closedConvexProj_norm_eq_iInf _ _ _ y⟩

/-- The isotonic projection belongs to `monotoneCone n`. -/
theorem isotonicProj_mem {n : ℕ} (y : Fin n → ℝ) : isotonicProj y ∈ monotoneCone n :=
  closedConvexProj_mem _ _ _ y

/-- The isotonic projection is monotone. -/
theorem monotone_isotonicProj {n : ℕ} (y : Fin n → ℝ) : Monotone (isotonicProj y) :=
  isotonicProj_mem y

/-- `isotonicProj y` minimizes squared Euclidean distance over `monotoneCone n`. -/
theorem isotonicProj_min_sq {n : ℕ} (y : Fin n → ℝ) {x : Fin n → ℝ} (hx : x ∈ monotoneCone n) :
    ∑ i : Fin n, (y i - isotonicProj y i) ^ 2 ≤ ∑ i : Fin n, (y i - x i) ^ 2 :=
  closedConvexProj_min_sq _ _ _ y hx

/-- Uniqueness of the squared-Euclidean-distance minimizer in `monotoneCone n`. -/
theorem isotonicProj_unique {n : ℕ} {y v : Fin n → ℝ} (hv : v ∈ monotoneCone n)
    (hmin : ∀ x ∈ monotoneCone n,
      ∑ i : Fin n, (y i - v i) ^ 2 ≤ ∑ i : Fin n, (y i - x i) ^ 2) :
    v = isotonicProj y :=
  closedConvexProj_unique _ _ _ hv hmin

/-- KKT variational inequality characterization of `isotonicProj y`. -/
theorem isotonicProj_iff_inner_le_zero {n : ℕ} (y v : Fin n → ℝ) :
    v = isotonicProj y ↔
      v ∈ monotoneCone n ∧ ∀ w ∈ monotoneCone n, ∑ i : Fin n, (y i - v i) * (w i - v i) ≤ 0 :=
  closedConvexProj_iff_inner_le_zero _ _ _ y v

/-- If `y` is already monotone, `isotonicProj y = y`. -/
@[simp, grind =] theorem isotonicProj_eq_self_of_monotone {n : ℕ} {y : Fin n → ℝ}
    (hy : Monotone y) : isotonicProj y = y :=
  closedConvexProj_eq_self_of_mem _ _ _ hy

/-- `isotonicProj` is idempotent. -/
@[simp, grind =] theorem isotonicProj_isotonicProj {n : ℕ} (y : Fin n → ℝ) :
    isotonicProj (isotonicProj y) = isotonicProj y :=
  isotonicProj_eq_self_of_monotone (monotone_isotonicProj y)

/-- Non-expansiveness (1-Lipschitz Euclidean stability) of `isotonicProj`. -/
theorem sum_sq_isotonicProj_sub_le {n : ℕ} (y z : Fin n → ℝ) :
    ∑ i : Fin n, (isotonicProj y i - isotonicProj z i) ^ 2 ≤ ∑ i : Fin n, (y i - z i) ^ 2 :=
  sum_sq_closedConvexProj_sub_le _ _ _ y z

/-- Continuity of `isotonicProj` on `Fin n → ℝ`. -/
theorem continuous_isotonicProj (n : ℕ) : Continuous (isotonicProj (n := n)) :=
  continuous_closedConvexProj _ _ _

/-- Borel measurability of `isotonicProj` on `Fin n → ℝ`. -/
theorem measurable_isotonicProj (n : ℕ) : Measurable (isotonicProj (n := n)) :=
  (continuous_isotonicProj n).measurable

/-- Borel measurability of each coordinate `y ↦ isotonicProj y i`. -/
theorem measurable_isotonicProj_eval {n : ℕ} (i : Fin n) :
    Measurable (fun y : Fin n → ℝ ↦ isotonicProj y i) :=
  (measurable_pi_apply i).comp (measurable_isotonicProj n)

/-- The Euclidean metric projection of `y : Fin n → ℝ` onto `lowerBoundedMonotoneCone n c`. -/
noncomputable def lowerBoundedIsotonicProj {n : ℕ} (c : ℝ) (y : Fin n → ℝ) : Fin n → ℝ :=
  closedConvexProj (nonempty_lowerBoundedMonotoneCone n c)
    (isClosed_lowerBoundedMonotoneCone n c) (convex_lowerBoundedMonotoneCone n c) y

/-- Hilbert-space infimum-distance characterization of `lowerBoundedIsotonicProj`. -/
lemma lowerBoundedIsotonicProj_def {n : ℕ} (c : ℝ) (y : Fin n → ℝ) :
    lowerBoundedIsotonicProj c y ∈ lowerBoundedMonotoneCone n c ∧
      ‖WithLp.toLp 2 y - WithLp.toLp 2 (lowerBoundedIsotonicProj c y)‖ =
        ⨅ w : (WithLp.toLp 2 '' lowerBoundedMonotoneCone n c), ‖WithLp.toLp 2 y - w‖ :=
  ⟨closedConvexProj_mem _ _ _ y, closedConvexProj_norm_eq_iInf _ _ _ y⟩

/-- The Euclidean metric projection of `y : Fin n → ℝ` onto `nonnegMonotoneCone n`. -/
@[expose] noncomputable def nonnegIsotonicProj {n : ℕ} (y : Fin n → ℝ) : Fin n → ℝ :=
  lowerBoundedIsotonicProj 0 y

/-- Unfolding lemma for `nonnegIsotonicProj`. -/
lemma nonnegIsotonicProj_def {n : ℕ} (y : Fin n → ℝ) :
    nonnegIsotonicProj y = lowerBoundedIsotonicProj 0 y := rfl

/-- `lowerBoundedIsotonicProj c y` belongs to `lowerBoundedMonotoneCone n c`. -/
theorem lowerBoundedIsotonicProj_mem {n : ℕ} (c : ℝ) (y : Fin n → ℝ) :
    lowerBoundedIsotonicProj c y ∈ lowerBoundedMonotoneCone n c :=
  closedConvexProj_mem _ _ _ y

/-- `nonnegIsotonicProj y` belongs to `nonnegMonotoneCone n`. -/
theorem nonnegIsotonicProj_mem {n : ℕ} (y : Fin n → ℝ) :
    nonnegIsotonicProj y ∈ nonnegMonotoneCone n :=
  lowerBoundedIsotonicProj_mem 0 y

/-- `lowerBoundedIsotonicProj c y` minimizes squared Euclidean distance over
`lowerBoundedMonotoneCone n c`. -/
theorem lowerBoundedIsotonicProj_min_sq {n : ℕ} (c : ℝ) (y : Fin n → ℝ) {x : Fin n → ℝ}
    (hx : x ∈ lowerBoundedMonotoneCone n c) :
    ∑ i : Fin n, (y i - lowerBoundedIsotonicProj c y i) ^ 2 ≤ ∑ i : Fin n, (y i - x i) ^ 2 :=
  closedConvexProj_min_sq _ _ _ y hx

/-- Uniqueness of the squared-Euclidean-distance minimizer in `lowerBoundedMonotoneCone n c`. -/
theorem lowerBoundedIsotonicProj_unique {n : ℕ} {c : ℝ} {y v : Fin n → ℝ}
    (hv : v ∈ lowerBoundedMonotoneCone n c)
    (hmin : ∀ x ∈ lowerBoundedMonotoneCone n c,
      ∑ i : Fin n, (y i - v i) ^ 2 ≤ ∑ i : Fin n, (y i - x i) ^ 2) :
    v = lowerBoundedIsotonicProj c y :=
  closedConvexProj_unique _ _ _ hv hmin

/-- KKT variational inequality characterization of `lowerBoundedIsotonicProj c y`. -/
theorem lowerBoundedIsotonicProj_iff_inner_le_zero {n : ℕ} (c : ℝ) (y v : Fin n → ℝ) :
    v = lowerBoundedIsotonicProj c y ↔
      v ∈ lowerBoundedMonotoneCone n c ∧
        ∀ w ∈ lowerBoundedMonotoneCone n c, ∑ i : Fin n, (y i - v i) * (w i - v i) ≤ 0 :=
  closedConvexProj_iff_inner_le_zero _ _ _ y v

/-- KKT variational inequality characterization of `nonnegIsotonicProj y`. -/
theorem nonnegIsotonicProj_iff_inner_le_zero {n : ℕ} (y v : Fin n → ℝ) :
    v = nonnegIsotonicProj y ↔
      v ∈ nonnegMonotoneCone n ∧
        ∀ w ∈ nonnegMonotoneCone n, ∑ i : Fin n, (y i - v i) * (w i - v i) ≤ 0 :=
  lowerBoundedIsotonicProj_iff_inner_le_zero 0 y v

/-- If `y ∈ lowerBoundedMonotoneCone n c`, then `lowerBoundedIsotonicProj c y = y`. -/
@[simp, grind =] theorem lowerBoundedIsotonicProj_eq_self_of_mem {n : ℕ} {c : ℝ} {y : Fin n → ℝ}
    (hy : y ∈ lowerBoundedMonotoneCone n c) : lowerBoundedIsotonicProj c y = y :=
  closedConvexProj_eq_self_of_mem _ _ _ hy

/-- If `y ∈ nonnegMonotoneCone n`, then `nonnegIsotonicProj y = y`. -/
@[simp, grind =] theorem nonnegIsotonicProj_eq_self_of_mem {n : ℕ} {y : Fin n → ℝ}
    (hy : y ∈ nonnegMonotoneCone n) : nonnegIsotonicProj y = y :=
  lowerBoundedIsotonicProj_eq_self_of_mem hy

/-- Non-expansiveness (1-Lipschitz Euclidean stability) of `lowerBoundedIsotonicProj c`. -/
theorem sum_sq_lowerBoundedIsotonicProj_sub_le {n : ℕ} (c : ℝ) (y z : Fin n → ℝ) :
    ∑ i : Fin n, (lowerBoundedIsotonicProj c y i - lowerBoundedIsotonicProj c z i) ^ 2 ≤
      ∑ i : Fin n, (y i - z i) ^ 2 :=
  sum_sq_closedConvexProj_sub_le _ _ _ y z

/-- Continuity of `lowerBoundedIsotonicProj c` on `Fin n → ℝ`. -/
theorem continuous_lowerBoundedIsotonicProj (n : ℕ) (c : ℝ) :
    Continuous (lowerBoundedIsotonicProj (n := n) c) :=
  continuous_closedConvexProj _ _ _

/-- Borel measurability of `lowerBoundedIsotonicProj c` on `Fin n → ℝ`. -/
theorem measurable_lowerBoundedIsotonicProj (n : ℕ) (c : ℝ) :
    Measurable (lowerBoundedIsotonicProj (n := n) c) :=
  (continuous_lowerBoundedIsotonicProj n c).measurable

/-- Borel measurability of each coordinate `y ↦ lowerBoundedIsotonicProj c y i`. -/
theorem measurable_lowerBoundedIsotonicProj_eval {n : ℕ} (c : ℝ) (i : Fin n) :
    Measurable (fun y : Fin n → ℝ ↦ lowerBoundedIsotonicProj c y i) :=
  (measurable_pi_apply i).comp (measurable_lowerBoundedIsotonicProj n c)

/-- Continuity of `nonnegIsotonicProj` on `Fin n → ℝ`. -/
theorem continuous_nonnegIsotonicProj (n : ℕ) : Continuous (nonnegIsotonicProj (n := n)) :=
  continuous_lowerBoundedIsotonicProj n 0

/-- Borel measurability of `nonnegIsotonicProj` on `Fin n → ℝ`. -/
theorem measurable_nonnegIsotonicProj (n : ℕ) : Measurable (nonnegIsotonicProj (n := n)) :=
  measurable_lowerBoundedIsotonicProj n 0

end IsotonicProjections

/-! ### PAVA Block-Invariance Orthogonality, Shift Equivariance, and Németh--Németh Clipping -/

section BlockOrthogonalityAndNemeth

private lemma exists_pos_perturb_monotone_one {n : ℕ} {v : Fin n → ℝ} (hv : Monotone v)
    (g : ℝ → ℝ) : ∃ ε > 0, Monotone (fun i ↦ v i + ε * g (v i)) := by
  classical
  let M : ℝ := 1 + ∑ i : Fin n, |g (v i)|
  have hM_pos : 0 < M := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (g (v i))]
  have hg_le : ∀ i : Fin n, |g (v i)| ≤ M := fun i ↦ by
    linarith [Finset.single_le_sum (fun j _ ↦ abs_nonneg (g (v j))) (Finset.mem_univ i)]
  let P : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ v p.1 < v p.2
  by_cases hP : P.Nonempty
  · let δ : ℝ := P.inf' hP fun p ↦ v p.2 - v p.1
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun p hp ↦
      sub_pos.mpr (Finset.mem_filter.mp hp).2
    refine ⟨δ / (2 * M), by positivity, fun i j hij ↦ ?_⟩
    dsimp only
    rcases eq_or_lt_of_le (hv hij) with heq | hlt
    · rw [heq]
    · have hδ_le : δ ≤ v j - v i := Finset.inf'_le (f := fun p : Fin n × Fin n ↦ v p.2 - v p.1)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hlt⟩)
      have hdiff : |g (v i) - g (v j)| ≤ 2 * M :=
        (abs_sub (g (v i)) (g (v j))).trans (by linarith [hg_le i, hg_le j])
      have hmul : δ / (2 * M) * (g (v i) - g (v j)) ≤ δ := calc
        δ / (2 * M) * (g (v i) - g (v j)) ≤ δ / (2 * M) * |g (v i) - g (v j)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        _ ≤ δ / (2 * M) * (2 * M) := mul_le_mul_of_nonneg_left hdiff (by positivity)
        _ = δ := div_mul_cancel₀ δ (by positivity)
      linarith
  · refine ⟨1, zero_lt_one, fun i j hij ↦ ?_⟩
    dsimp only
    have hnot : ¬ v i < v j := fun hlt ↦ hP ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
    rw [le_antisymm (hv hij) (not_lt.mp hnot)]

/-- **PAVA block-invariance orthogonality**: for every function $g : \mathbb{R} \to \mathbb{R}$ and
every $y : \mathrm{Fin}\, n \to \mathbb{R}$, the isotonic residual $y - \hat{y}$ is orthogonal to
$g \circ \hat{y}$, i.e. $\sum_i g(\hat{y}_i) (y_i - \hat{y}_i) = 0$. -/
theorem sum_fun_isotonicProj_mul_sub_eq_zero {n : ℕ} (y : Fin n → ℝ) (g : ℝ → ℝ) :
    ∑ i : Fin n, g (isotonicProj y i) * (y i - isotonicProj y i) = 0 := by
  let v := isotonicProj y
  have hkk := ((isotonicProj_iff_inner_le_zero y v).mp rfl).2
  have hle_gen : ∀ h : ℝ → ℝ, ∑ i : Fin n, h (v i) * (y i - v i) ≤ 0 := fun h ↦ by
    obtain ⟨ε, hε, hmono⟩ := exists_pos_perturb_monotone_one (monotone_isotonicProj y) h
    have h1 : ε * ∑ i : Fin n, h (v i) * (y i - v i) ≤ 0 := by
      rw [Finset.mul_sum]
      exact (Finset.sum_congr rfl fun i _ ↦ by ring).trans_le
        (hkk (fun i ↦ v i + ε * h (v i)) hmono)
    exact nonpos_of_mul_nonpos_right h1 hε
  have hneg : ∑ i : Fin n, (-g (v i)) * (y i - v i) ≤ 0 := hle_gen fun t ↦ -g t
  have hneg_eq : ∑ i : Fin n, (-g (v i)) * (y i - v i) =
      -(∑ i : Fin n, g (v i) * (y i - v i)) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith [hle_gen g]

/-- Equivalent form of PAVA block-invariance orthogonality:
$\sum_i g(\hat{y}_i) y_i = \sum_i g(\hat{y}_i) \hat{y}_i$. -/
theorem sum_fun_isotonicProj_mul_eq {n : ℕ} (y : Fin n → ℝ) (g : ℝ → ℝ) :
    ∑ i : Fin n, g (isotonicProj y i) * y i =
      ∑ i : Fin n, g (isotonicProj y i) * isotonicProj y i := by
  refine sub_eq_zero.mp ?_
  rw [← Finset.sum_sub_distrib]
  exact (Finset.sum_congr rfl fun i _ ↦ by ring).trans (sum_fun_isotonicProj_mul_sub_eq_zero y g)

/-- Total-sum preservation of isotonic projection: $\sum_i \hat{y}_i = \sum_i y_i$. -/
theorem sum_isotonicProj_eq_sum {n : ℕ} (y : Fin n → ℝ) :
    ∑ i : Fin n, isotonicProj y i = ∑ i : Fin n, y i := by
  simpa using (sum_fun_isotonicProj_mul_eq y (fun _ ↦ 1)).symm

/-- Cone projection orthogonality identity $\sum_i \hat{y}_i y_i = \sum_i \hat{y}_i^2$. -/
theorem sum_isotonicProj_mul_eq_sum_sq {n : ℕ} (y : Fin n → ℝ) :
    ∑ i : Fin n, isotonicProj y i * y i = ∑ i : Fin n, (isotonicProj y i) ^ 2 := by
  simpa [sq] using sum_fun_isotonicProj_mul_eq y id

/-- Clipped-projection orthogonality identity
$\sum_i \max(\hat{y}_i, c) y_i = \sum_i \max(\hat{y}_i, c) \hat{y}_i$. -/
theorem sum_max_isotonicProj_mul_eq {n : ℕ} (y : Fin n → ℝ) (c : ℝ) :
    ∑ i : Fin n, max (isotonicProj y i) c * y i =
      ∑ i : Fin n, max (isotonicProj y i) c * isotonicProj y i :=
  sum_fun_isotonicProj_mul_eq y (fun t ↦ max t c)

/-- **Bellec's cone identity** for `nonnegIsotonicProj`:
$\sum_i \hat{y}^+_i y_i = \sum_i (\hat{y}^+_i)^2$. -/
theorem sum_nonnegIsotonicProj_mul_eq_sum_sq {n : ℕ} (y : Fin n → ℝ) :
    ∑ i : Fin n, nonnegIsotonicProj y i * y i = ∑ i : Fin n, (nonnegIsotonicProj y i) ^ 2 := by
  let v := nonnegIsotonicProj y
  have hkk := ((nonnegIsotonicProj_iff_inner_le_zero y v).mp rfl).2
  have hle0 := hkk 0 ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  have h2mem := smul_mem_nonnegMonotoneCone (nonnegIsotonicProj_mem y) zero_le_two
  have hle2 := hkk ((2 : ℝ) • v) h2mem
  have eq0 : ∑ i : Fin n, (y i - v i) * ((0 : Fin n → ℝ) i - v i) =
      -(∑ i : Fin n, (y i - v i) * v i) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp; ring
  have eq2 : ∑ i : Fin n, (y i - v i) * (((2 : ℝ) • v) i - v i) =
      ∑ i : Fin n, (y i - v i) * v i :=
    Finset.sum_congr rfl fun i _ ↦ by dsimp; ring
  have hzero : ∑ i : Fin n, (y i - v i) * v i = 0 := by linarith
  refine sub_eq_zero.mp ?_
  rw [← Finset.sum_sub_distrib]
  exact (Finset.sum_congr rfl fun i _ ↦ by ring).trans hzero

/-- Constant-shift equivariance of `isotonicProj`. -/
theorem isotonicProj_add_const {n : ℕ} (y : Fin n → ℝ) (c : ℝ) :
    isotonicProj (fun i ↦ y i + c) = fun i ↦ isotonicProj y i + c := by
  symm; rw [isotonicProj_iff_inner_le_zero]
  refine ⟨add_const_mem_monotoneCone (isotonicProj_mem y) c, fun w hw ↦ ?_⟩
  have hkk := ((isotonicProj_iff_inner_le_zero y (isotonicProj y)).mp rfl).2
    (fun i ↦ w i + (-c)) (add_const_mem_monotoneCone hw (-c))
  exact (Finset.sum_congr rfl fun i _ ↦ by ring).trans_le hkk

/-- Shifting a lower-bounded monotone projection reduces to `nonnegIsotonicProj`. -/
theorem lowerBoundedIsotonicProj_eq_add_nonnegIsotonicProj {n : ℕ} (c : ℝ) (y : Fin n → ℝ) :
    lowerBoundedIsotonicProj c y = fun i ↦ nonnegIsotonicProj (fun j ↦ y j - c) i + c := by
  symm; rw [lowerBoundedIsotonicProj_iff_inner_le_zero]
  have hmem := nonnegIsotonicProj_mem (fun j ↦ y j - c)
  refine ⟨⟨add_const_mem_monotoneCone hmem.1 c, fun i ↦ by linarith [hmem.2 i]⟩, fun w hw ↦ ?_⟩
  have hw' : (fun i ↦ w i - c) ∈ nonnegMonotoneCone n :=
    ⟨fun i j hij ↦ sub_le_sub_right (hw.1 hij) c, fun i ↦ sub_nonneg.mpr (hw.2 i)⟩
  have hkk := ((nonnegIsotonicProj_iff_inner_le_zero (fun j ↦ y j - c)
    (nonnegIsotonicProj (fun j ↦ y j - c))).mp rfl).2 (fun i ↦ w i - c) hw'
  exact (Finset.sum_congr rfl fun i _ ↦ by ring).trans_le hkk

/-- **Németh--Németh (2012) clipping theorem**: the Euclidean projection onto the nonnegative
monotone cone equals the coordinatewise positive part of the unconstrained isotonic projection,
$\hat{y}^+_i = \max(\hat{y}_i, 0)$. -/
theorem nonnegIsotonicProj_eq_max_zero {n : ℕ} (y : Fin n → ℝ) :
    nonnegIsotonicProj y = fun i ↦ max (isotonicProj y i) 0 := by
  symm; rw [nonnegIsotonicProj_iff_inner_le_zero]
  let v := isotonicProj y
  let u : Fin n → ℝ := fun i ↦ max (v i) 0
  refine ⟨⟨fun i j hij ↦ max_le_max_right 0 (monotone_isotonicProj y hij),
      fun i ↦ le_max_right _ _⟩, fun w hw ↦ ?_⟩
  have h1 := ((isotonicProj_iff_inner_le_zero y v).mp rfl).2 w hw.1
  have h2 : ∑ i : Fin n, (y i - v i) * (v i - u i) = 0 :=
    (Finset.sum_congr rfl fun i _ ↦ by dsimp only [v, u]; ring).trans
      (sum_fun_isotonicProj_mul_sub_eq_zero y (fun t ↦ t - max t 0))
  have h3 : ∑ i : Fin n, (v i - u i) * (w i - u i) ≤ 0 := Finset.sum_nonpos fun i _ ↦ by
    by_cases hvi : 0 ≤ v i
    · rw [show u i = v i from max_eq_left hvi, sub_self, zero_mul]
    · have hlt : v i < 0 := not_le.mp hvi
      rw [show u i = 0 from max_eq_right hlt.le, sub_zero, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hlt.le (hw.2 i)
  have hsplit : ∑ i : Fin n, (y i - u i) * (w i - u i) =
      (∑ i : Fin n, (y i - v i) * (w i - v i)) + (∑ i : Fin n, (y i - v i) * (v i - u i)) +
        (∑ i : Fin n, (v i - u i) * (w i - u i)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- **Shifted Németh--Németh theorem**: the Euclidean projection onto `lowerBoundedMonotoneCone n c`
equals `fun i ↦ max (isotonicProj y i) c`. -/
theorem lowerBoundedIsotonicProj_eq_max {n : ℕ} (c : ℝ) (y : Fin n → ℝ) :
    lowerBoundedIsotonicProj c y = fun i ↦ max (isotonicProj y i) c := by
  rw [lowerBoundedIsotonicProj_eq_add_nonnegIsotonicProj, nonnegIsotonicProj_eq_max_zero]
  have hshift : isotonicProj (fun j ↦ y j - c) = fun j ↦ isotonicProj y j - c := by
    simpa [sub_eq_add_neg] using isotonicProj_add_const y (-c)
  ext i; rw [hshift]; simpa using (max_add_add_right (isotonicProj y i - c) 0 c).symm

end BlockOrthogonalityAndNemeth

/-! ### Block Averages, Max--Min and Min--Max Formulas, and Zhang Error Bounds -/

section MaxMinAndZhang

/-- Interval block average
$\bar{y}_{u, v} = \frac{1}{v - u + 1} \sum_{j = u}^{v} y_j$ for $u, v \in \mathrm{Fin}\, n$. -/
@[expose] noncomputable def blockAvg {n : ℕ} (y : Fin n → ℝ) (u v : Fin n) : ℝ :=
  (∑ j ∈ Finset.Icc u v, y j) / (((v : ℕ) - (u : ℕ) + 1 : ℕ) : ℝ)

/-- Unfolding lemma for `blockAvg`. -/
lemma blockAvg_def {n : ℕ} (y : Fin n → ℝ) (u v : Fin n) :
    blockAvg y u v = (∑ j ∈ Finset.Icc u v, y j) / (((v : ℕ) - (u : ℕ) + 1 : ℕ) : ℝ) := rfl

/-- Pointwise evaluation of `blockAvg`. -/
@[grind =] lemma blockAvg_apply {n : ℕ} (y : Fin n → ℝ) (u v : Fin n) :
    blockAvg y u v = (∑ j ∈ Finset.Icc u v, y j) / (((v : ℕ) - (u : ℕ) + 1 : ℕ) : ℝ) := rfl

private lemma card_Icc_fin_eq {n : ℕ} {u v : Fin n} (huv : u ≤ v) :
    ((Finset.Icc u v).card : ℝ) = (((v : ℕ) - (u : ℕ) + 1 : ℕ) : ℝ) := by
  have hcard : (Finset.Icc u v).card = (v : ℕ) + 1 - (u : ℕ) := Fin.card_Icc u v
  have _hle : (u : ℕ) ≤ (v : ℕ) := huv
  exact_mod_cast (by omega : (Finset.Icc u v).card = (v : ℕ) - (u : ℕ) + 1)

/-- `blockAvg` is additive in the data vector `y`. -/
lemma blockAvg_add {n : ℕ} (y z : Fin n → ℝ) (u v : Fin n) :
    blockAvg (fun i ↦ y i + z i) u v = blockAvg y u v + blockAvg z u v := by
  simp only [blockAvg_apply, Finset.sum_add_distrib, add_div]

/-- `blockAvg` negates when the data vector is negated. -/
lemma blockAvg_neg {n : ℕ} (y : Fin n → ℝ) (u v : Fin n) :
    blockAvg (fun i ↦ -y i) u v = -blockAvg y u v := by
  simp only [blockAvg_apply, Finset.sum_neg_distrib, neg_div]

/-- `blockAvg` is monotone in the data vector `y`. -/
lemma blockAvg_mono {n : ℕ} {y z : Fin n → ℝ} (hyz : ∀ i, y i ≤ z i) (u v : Fin n) :
    blockAvg y u v ≤ blockAvg z u v :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ hyz j) (by positivity)

/-- For $u \le v$, if $y_j \le b$ for all $j \in [u, v]$, then `blockAvg y u v ≤ b`. -/
lemma blockAvg_le_of_forall_le {n : ℕ} {y : Fin n → ℝ} {u v : Fin n} (huv : u ≤ v) {b : ℝ}
    (hb : ∀ j ∈ Finset.Icc u v, y j ≤ b) : blockAvg y u v ≤ b := by
  rw [blockAvg_apply, ← card_Icc_fin_eq huv]
  have hpos : (0 : ℝ) < ((Finset.Icc u v).card : ℝ) := by rw [card_Icc_fin_eq huv]; positivity
  rw [div_le_iff₀ hpos]
  exact (Finset.sum_le_sum hb).trans_eq (by simp [mul_comm])

/-- For $u \le v$, if $a \le y_j$ for all $j \in [u, v]$, then `a ≤ blockAvg y u v`. -/
lemma le_blockAvg_of_forall_le {n : ℕ} {y : Fin n → ℝ} {u v : Fin n} (huv : u ≤ v) {a : ℝ}
    (ha : ∀ j ∈ Finset.Icc u v, a ≤ y j) : a ≤ blockAvg y u v := by
  rw [blockAvg_apply, ← card_Icc_fin_eq huv]
  have hpos : (0 : ℝ) < ((Finset.Icc u v).card : ℝ) := by rw [card_Icc_fin_eq huv]; positivity
  rw [le_div_iff₀ hpos]
  exact (by simp [mul_comm] : a * ((Finset.Icc u v).card : ℝ) = ∑ _j ∈ Finset.Icc u v, a).trans_le
    (Finset.sum_le_sum ha)

private lemma sum_Ici_sub_isotonicProj_le_zero {n : ℕ} (y : Fin n → ℝ) (u : Fin n) :
    ∑ j ∈ Finset.Ici u, (y j - isotonicProj y j) ≤ 0 := by
  let v := isotonicProj y
  let w : Fin n → ℝ := fun j ↦ v j + if u ≤ j then 1 else 0
  have hw : w ∈ monotoneCone n := fun i j hij ↦ add_le_add (monotone_isotonicProj y hij)
    (by split_ifs with hi hj; exacts [le_rfl, absurd (hi.trans hij) hj, zero_le_one, le_rfl])
  have hkk := ((isotonicProj_iff_inner_le_zero y v).mp rfl).2 w hw
  have heq : ∑ j : Fin n, (y j - v j) * (w j - v j) = ∑ j ∈ Finset.Ici u, (y j - v j) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.Ici u))]
    · exact Finset.sum_congr rfl fun j hj ↦ by simp [w, Finset.mem_Ici.mp hj]
    · intro j _ hj; simp [w, show ¬ u ≤ j by simpa using hj]
  linarith

private lemma sum_Iic_sub_isotonicProj_nonneg {n : ℕ} (y : Fin n → ℝ) (v₀ : Fin n) :
    0 ≤ ∑ j ∈ Finset.Iic v₀, (y j - isotonicProj y j) := by
  let v := isotonicProj y
  let w : Fin n → ℝ := fun j ↦ v j - if j ≤ v₀ then 1 else 0
  have hw : w ∈ monotoneCone n := fun i j hij ↦ sub_le_sub (monotone_isotonicProj y hij)
    (by split_ifs with hj hi; exacts [le_rfl, absurd (hij.trans hj) hi, zero_le_one, le_rfl])
  have hkk := ((isotonicProj_iff_inner_le_zero y v).mp rfl).2 w hw
  have heq : ∑ j : Fin n, (y j - v j) * (w j - v j) = -(∑ j ∈ Finset.Iic v₀, (y j - v j)) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_subset (Finset.subset_univ (Finset.Iic v₀))]
    · exact Finset.sum_congr rfl fun j hj ↦ by simp [w, Finset.mem_Iic.mp hj]
    · intro j _ hj; simp [w, show ¬ j ≤ v₀ by simpa using hj]
  linarith

private lemma sum_Ici_eq_zero_of_lt_left {n : ℕ} (y : Fin n → ℝ) (u : Fin n)
    (hu : ∀ j < u, isotonicProj y j < isotonicProj y u) :
    ∑ j ∈ Finset.Ici u, (y j - isotonicProj y j) = 0 := by
  classical
  let v := isotonicProj y
  let g : ℝ → ℝ := fun t ↦ if v u ≤ t then 1 else 0
  have hset : ∀ j : Fin n, (v u ≤ v j) ↔ u ≤ j := fun j ↦
    ⟨fun hle ↦ not_lt.mp fun hlt ↦ (not_le_of_gt (hu j hlt)) hle, fun h ↦ monotone_isotonicProj y h⟩
  have heq : ∑ j : Fin n, g (v j) * (y j - v j) = ∑ j ∈ Finset.Ici u, (y j - v j) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.Ici u))]
    · exact Finset.sum_congr rfl fun j hj ↦ by simp [g, (hset j).mpr (Finset.mem_Ici.mp hj)]
    · intro j _ hj
      have huj : ¬ v u ≤ v j := fun h ↦ hj (Finset.mem_Ici.mpr ((hset j).mp h))
      simp [g, huj]
  linarith [sum_fun_isotonicProj_mul_sub_eq_zero y g]

private lemma sum_Iic_eq_zero_of_lt_right {n : ℕ} (y : Fin n → ℝ) (v₀ : Fin n)
    (hv₀ : ∀ j, v₀ < j → isotonicProj y v₀ < isotonicProj y j) :
    ∑ j ∈ Finset.Iic v₀, (y j - isotonicProj y j) = 0 := by
  classical
  let v := isotonicProj y
  let g : ℝ → ℝ := fun t ↦ if t ≤ v v₀ then 1 else 0
  have hset : ∀ j : Fin n, (v j ≤ v v₀) ↔ j ≤ v₀ := fun j ↦
    ⟨fun hle ↦ not_lt.mp fun hlt ↦ (not_le_of_gt (hv₀ j hlt)) hle,
      fun h ↦ monotone_isotonicProj y h⟩
  have heq : ∑ j : Fin n, g (v j) * (y j - v j) = ∑ j ∈ Finset.Iic v₀, (y j - v j) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.Iic v₀))]
    · exact Finset.sum_congr rfl fun j hj ↦ by simp [g, (hset j).mpr (Finset.mem_Iic.mp hj)]
    · intro j _ hj
      have hjv : ¬ v j ≤ v v₀ := fun h ↦ hj (Finset.mem_Iic.mpr ((hset j).mp h))
      simp [g, hjv]
  linarith [sum_fun_isotonicProj_mul_sub_eq_zero y g]

private lemma sum_Icc_eq_Ici_sub_Ici {n : ℕ} (f : Fin n → ℝ) {u v : Fin n} (huv : u ≤ v) :
    ∑ j ∈ Finset.Icc u v, f j =
      (∑ j ∈ Finset.Ici u, f j) + (∑ j ∈ Finset.Iic v, f j) - ∑ j : Fin n, f j := by
  have hunion : Finset.Ici u ∪ Finset.Iic v = Finset.univ := by
    ext j; simp only [Finset.mem_union, Finset.mem_Ici, Finset.mem_Iic, Finset.mem_univ, iff_true]
    exact (le_total u j).imp_right fun h ↦ h.trans huv
  have hinter : Finset.Ici u ∩ Finset.Iic v = Finset.Icc u v := by ext j; simp [Finset.mem_Icc]
  have h := Finset.sum_union_inter (s₁ := Finset.Ici u) (s₂ := Finset.Iic v) (f := f)
  rw [hunion, hinter] at h; linarith

private lemma exists_left_block_endpoint {n : ℕ} (y : Fin n → ℝ) (k : Fin n) :
    ∃ u ≤ k, isotonicProj y u = isotonicProj y k ∧
      ∀ j < u, isotonicProj y j < isotonicProj y u := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ isotonicProj y j = isotonicProj y k
  have hSne : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩⟩
  let u := S.min' hSne
  have hu_eq : isotonicProj y u = isotonicProj y k :=
    (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  refine ⟨u, Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩), hu_eq,
    fun j hj ↦ lt_of_le_of_ne (monotone_isotonicProj y hj.le) fun heq ↦
      (not_le_of_gt hj) (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        heq.trans hu_eq⟩))⟩

private lemma exists_right_block_endpoint {n : ℕ} (y : Fin n → ℝ) (k : Fin n) :
    ∃ v, k ≤ v ∧ isotonicProj y v = isotonicProj y k ∧
      ∀ j, v < j → isotonicProj y v < isotonicProj y j := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ isotonicProj y j = isotonicProj y k
  have hSne : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩⟩
  let v := S.max' hSne
  have hv_eq : isotonicProj y v = isotonicProj y k :=
    (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  refine ⟨v, Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩), hv_eq,
    fun j hj ↦ lt_of_le_of_ne (monotone_isotonicProj y hj.le) fun heq ↦
      (not_le_of_gt hj) (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        heq.symm.trans hv_eq⟩))⟩

private lemma isotonicProj_le_blockAvg_of_left_endpoint {n : ℕ} (y : Fin n → ℝ) {u v k : Fin n}
    (huk : u ≤ k) (hkv : k ≤ v) (hu_eq : isotonicProj y u = isotonicProj y k)
    (hu_min : ∀ j < u, isotonicProj y j < isotonicProj y u) :
    isotonicProj y k ≤ blockAvg y u v := by
  have huv : u ≤ v := huk.trans hkv
  have hsum_zero : ∑ j : Fin n, (y j - isotonicProj y j) = 0 := by
    rw [Finset.sum_sub_distrib, sum_isotonicProj_eq_sum, sub_self]
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.Icc u v, (y j - isotonicProj y j) := by
    rw [sum_Icc_eq_Ici_sub_Ici _ huv, sum_Ici_eq_zero_of_lt_left y u hu_min, hsum_zero]
    linarith [sum_Iic_sub_isotonicProj_nonneg y v]
  refine (le_blockAvg_of_forall_le huv fun j hj ↦
    hu_eq ▸ monotone_isotonicProj y (Finset.mem_Icc.mp hj).1).trans ?_
  rw [Finset.sum_sub_distrib] at hsum_nonneg
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma blockAvg_le_isotonicProj_of_right_endpoint {n : ℕ} (y : Fin n → ℝ) {u v k : Fin n}
    (huk : u ≤ k) (hkv : k ≤ v) (hv_eq : isotonicProj y v = isotonicProj y k)
    (hv_max : ∀ j, v < j → isotonicProj y v < isotonicProj y j) :
    blockAvg y u v ≤ isotonicProj y k := by
  have huv : u ≤ v := huk.trans hkv
  have hsum_zero : ∑ j : Fin n, (y j - isotonicProj y j) = 0 := by
    rw [Finset.sum_sub_distrib, sum_isotonicProj_eq_sum, sub_self]
  have hsum_nonpos : ∑ j ∈ Finset.Icc u v, (y j - isotonicProj y j) ≤ 0 := by
    rw [sum_Icc_eq_Ici_sub_Ici _ huv, sum_Iic_eq_zero_of_lt_right y v hv_max, hsum_zero]
    linarith [sum_Ici_sub_isotonicProj_le_zero y u]
  rw [Finset.sum_sub_distrib] at hsum_nonpos
  refine (div_le_div_of_nonneg_right (by linarith) (by positivity) :
    blockAvg y u v ≤ blockAvg (isotonicProj y) u v).trans ?_
  exact blockAvg_le_of_forall_le huv fun j hj ↦
    hv_eq ▸ monotone_isotonicProj y (Finset.mem_Icc.mp hj).2

/-- **Max--min representation of isotonic regression** (Barlow--Bartholomew--Bremner--Brunk):
$\hat{y}_k = \max_{u \le k} \min_{v \ge k} \bar{y}_{u, v}$. -/
theorem isotonicProj_eq_max_min {n : ℕ} (y : Fin n → ℝ) (k : Fin n) :
    isotonicProj y k =
      (Finset.Iic k).sup' ⟨k, Finset.mem_Iic.mpr le_rfl⟩ fun u ↦
        (Finset.Ici k).inf' ⟨k, Finset.mem_Ici.mpr le_rfl⟩ fun v ↦ blockAvg y u v := by
  obtain ⟨u₀, hu₀_le, hu₀_eq, hu₀_min⟩ := exists_left_block_endpoint y k
  obtain ⟨v₀, hv₀_ge, hv₀_eq, hv₀_max⟩ := exists_right_block_endpoint y k
  apply le_antisymm
  · refine le_trans ?_ (Finset.le_sup' (f := fun u ↦
        (Finset.Ici k).inf' ⟨k, Finset.mem_Ici.mpr le_rfl⟩ fun v ↦ blockAvg y u v)
      (Finset.mem_Iic.mpr hu₀_le))
    exact Finset.le_inf' _ _ fun v hv ↦
      isotonicProj_le_blockAvg_of_left_endpoint y hu₀_le (Finset.mem_Ici.mp hv) hu₀_eq hu₀_min
  · refine Finset.sup'_le _ _ fun u hu ↦
      (Finset.inf'_le (f := fun v ↦ blockAvg y u v) (Finset.mem_Ici.mpr hv₀_ge)).trans
        (blockAvg_le_isotonicProj_of_right_endpoint y (Finset.mem_Iic.mp hu) hv₀_ge hv₀_eq hv₀_max)

/-- **Min--max representation of isotonic regression**:
$\hat{y}_k = \min_{v \ge k} \max_{u \le k} \bar{y}_{u, v}$. -/
theorem isotonicProj_eq_min_max {n : ℕ} (y : Fin n → ℝ) (k : Fin n) :
    isotonicProj y k =
      (Finset.Ici k).inf' ⟨k, Finset.mem_Ici.mpr le_rfl⟩ fun v ↦
        (Finset.Iic k).sup' ⟨k, Finset.mem_Iic.mpr le_rfl⟩ fun u ↦ blockAvg y u v := by
  obtain ⟨u₀, hu₀_le, hu₀_eq, hu₀_min⟩ := exists_left_block_endpoint y k
  obtain ⟨v₀, hv₀_ge, hv₀_eq, hv₀_max⟩ := exists_right_block_endpoint y k
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun v hv ↦
      (isotonicProj_le_blockAvg_of_left_endpoint y hu₀_le (Finset.mem_Ici.mp hv) hu₀_eq
        hu₀_min).trans (Finset.le_sup' (f := fun u ↦ blockAvg y u v) (Finset.mem_Iic.mpr hu₀_le))
  · refine (Finset.inf'_le (f := fun v ↦
        (Finset.Iic k).sup' ⟨k, Finset.mem_Iic.mpr le_rfl⟩ fun u ↦ blockAvg y u v)
      (Finset.mem_Ici.mpr hv₀_ge)).trans (Finset.sup'_le _ _ fun u hu ↦
        blockAvg_le_isotonicProj_of_right_endpoint y (Finset.mem_Iic.mp hu) hv₀_ge hv₀_eq hv₀_max)

/-- Coordinatewise monotonicity of `isotonicProj`: if $y_i \le z_i$ for all $i$, then
$\hat{y}_i \le \hat{z}_i$ for all $i$. -/
theorem isotonicProj_mono {n : ℕ} {y z : Fin n → ℝ} (hyz : ∀ i, y i ≤ z i) (k : Fin n) :
    isotonicProj y k ≤ isotonicProj z k := by
  rw [isotonicProj_eq_max_min y k, isotonicProj_eq_max_min z k]
  refine Finset.sup'_le _ _ fun u hu ↦ le_trans ?_ (Finset.le_sup' (f := fun u ↦
    (Finset.Ici k).inf' ⟨k, Finset.mem_Ici.mpr le_rfl⟩ fun v ↦ blockAvg z u v) hu)
  exact Finset.le_inf' _ _ fun v hv ↦
    (Finset.inf'_le (f := fun v ↦ blockAvg y u v) hv).trans (blockAvg_mono hyz u v)

/-- **Deterministic Zhang (2002) upper pointwise error bound**: for monotone $\mu$ and any
$v \ge k$,
$\widehat{\mu + \delta}_k - \mu_k \le (\mu_v - \mu_k) + \max_{u \le k} \bar{\delta}_{u, v}$. -/
theorem isotonicProj_add_sub_le {n : ℕ} {μ : Fin n → ℝ} (hμ : Monotone μ) (δ : Fin n → ℝ)
    {k v : Fin n} (hkv : k ≤ v) :
    isotonicProj (fun i ↦ μ i + δ i) k - μ k ≤
      (μ v - μ k) +
        (Finset.Iic k).sup' ⟨k, Finset.mem_Iic.mpr le_rfl⟩ (fun u ↦ blockAvg δ u v) := by
  have h1 : isotonicProj (fun i ↦ μ i + δ i) k ≤
      (Finset.Iic k).sup' ⟨k, Finset.mem_Iic.mpr le_rfl⟩
        (fun u ↦ blockAvg (fun i ↦ μ i + δ i) u v) := by
    rw [isotonicProj_eq_min_max]
    exact Finset.inf'_le (f := fun v' ↦
      (Finset.Iic k).sup' ⟨k, Finset.mem_Iic.mpr le_rfl⟩ fun u ↦ blockAvg (fun i ↦ μ i + δ i) u v')
      (Finset.mem_Ici.mpr hkv)
  have h2 : (Finset.Iic k).sup' ⟨k, Finset.mem_Iic.mpr le_rfl⟩
        (fun u ↦ blockAvg (fun i ↦ μ i + δ i) u v) ≤
      μ v + (Finset.Iic k).sup' ⟨k, Finset.mem_Iic.mpr le_rfl⟩ (fun u ↦ blockAvg δ u v) := by
    refine Finset.sup'_le _ _ fun u hu ↦ ?_
    rw [blockAvg_add]
    have hμ_le := blockAvg_le_of_forall_le ((Finset.mem_Iic.mp hu).trans hkv)
      fun j hj ↦ hμ (Finset.mem_Icc.mp hj).2
    linarith [Finset.le_sup' (f := fun u ↦ blockAvg δ u v) hu]
  linarith

/-- **Deterministic Zhang (2002) lower pointwise error bound**: for monotone $\mu$ and any
$u \le k$,
$\mu_k - \widehat{\mu + \delta}_k \le (\mu_k - \mu_u) + \max_{v \ge k}
\overline{(-\delta)}_{u, v}$. -/
theorem sub_isotonicProj_add_le {n : ℕ} {μ : Fin n → ℝ} (hμ : Monotone μ) (δ : Fin n → ℝ)
    {u k : Fin n} (huk : u ≤ k) :
    μ k - isotonicProj (fun i ↦ μ i + δ i) k ≤
      (μ k - μ u) +
        (Finset.Ici k).sup' ⟨k, Finset.mem_Ici.mpr le_rfl⟩
          (fun v ↦ blockAvg (fun i ↦ -δ i) u v) := by
  have h1 : (Finset.Ici k).inf' ⟨k, Finset.mem_Ici.mpr le_rfl⟩
        (fun v ↦ blockAvg (fun i ↦ μ i + δ i) u v) ≤
      isotonicProj (fun i ↦ μ i + δ i) k := by
    rw [isotonicProj_eq_max_min]
    exact Finset.le_sup' (f := fun u' ↦
      (Finset.Ici k).inf' ⟨k, Finset.mem_Ici.mpr le_rfl⟩ fun v ↦ blockAvg (fun i ↦ μ i + δ i) u' v)
      (Finset.mem_Iic.mpr huk)
  have h2 : μ u - (Finset.Ici k).sup' ⟨k, Finset.mem_Ici.mpr le_rfl⟩
        (fun v ↦ blockAvg (fun i ↦ -δ i) u v) ≤
      (Finset.Ici k).inf' ⟨k, Finset.mem_Ici.mpr le_rfl⟩
        (fun v ↦ blockAvg (fun i ↦ μ i + δ i) u v) := by
    refine Finset.le_inf' _ _ fun v hv ↦ ?_
    rw [blockAvg_add]
    have hμ_ge := le_blockAvg_of_forall_le (huk.trans (Finset.mem_Ici.mp hv))
      fun j hj ↦ hμ (Finset.mem_Icc.mp hj).1
    have hδ_le : -blockAvg δ u v ≤ (Finset.Ici k).sup' ⟨k, Finset.mem_Ici.mpr le_rfl⟩
        (fun v ↦ blockAvg (fun i ↦ -δ i) u v) := by
      rw [← blockAvg_neg]; exact Finset.le_sup' (f := fun v ↦ blockAvg (fun i ↦ -δ i) u v) hv
    linarith
  linarith

end MaxMinAndZhang

/-! ### Concrete Examples on `Fin 3 → ℝ` -/

section ConcreteExamples

/-- Concrete example on `Fin 3 → ℝ`: pooling the last two coordinates of `![-2, 1, -1]` yields
`![-2, 0, 0]`. -/
theorem isotonicProj_fin3_pool_tail :
    isotonicProj (![-2, 1, -1] : Fin 3 → ℝ) = ![-2, 0, 0] := by
  symm; rw [isotonicProj_iff_inner_le_zero]
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, fun w hw ↦ ?_⟩
  have h12 : w 1 ≤ w 2 := hw (by decide : (1 : Fin 3) ≤ 2)
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linarith

/-- Concrete example of the Németh--Németh clipping identity on `Fin 3 → ℝ`:
`nonnegIsotonicProj ![-2, 1, -1] = ![0, 0, 0]`. -/
theorem nonnegIsotonicProj_fin3_pool_tail :
    nonnegIsotonicProj (![-2, 1, -1] : Fin 3 → ℝ) = ![0, 0, 0] := by
  rw [nonnegIsotonicProj_eq_max_zero, isotonicProj_fin3_pool_tail]
  ext i; fin_cases i <;> norm_num

/-- Concrete example on `Fin 3 → ℝ`: pooling the first two coordinates of `![2, 0, 4]` yields
`![1, 1, 4]`. -/
theorem isotonicProj_fin3_pool_head :
    isotonicProj (![2, 0, 4] : Fin 3 → ℝ) = ![1, 1, 4] := by
  symm; rw [isotonicProj_iff_inner_le_zero]
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, fun w hw ↦ ?_⟩
  have h01 : w 0 ≤ w 1 := hw (by decide : (0 : Fin 3) ≤ 1)
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linarith

/-- Concrete example on `Fin 3 → ℝ`: pooling all three coordinates of `![3, 1, 2]` yields
`![2, 2, 2]`. -/
theorem isotonicProj_fin3_pool_all :
    isotonicProj (![3, 1, 2] : Fin 3 → ℝ) = ![2, 2, 2] := by
  symm; rw [isotonicProj_iff_inner_le_zero]
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, fun w hw ↦ ?_⟩
  have h01 : w 0 ≤ w 1 := hw (by decide : (0 : Fin 3) ≤ 1)
  have _h12 : w 1 ≤ w 2 := hw (by decide : (1 : Fin 3) ≤ 2)
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linarith

/-- Concrete example on `Fin 3 → ℝ`: clipping a monotone vector with a single negative entry gives
`nonnegIsotonicProj ![-2, 1, 3] = ![0, 1, 3]`. -/
theorem nonnegIsotonicProj_fin3_clip_first :
    nonnegIsotonicProj (![-2, 1, 3] : Fin 3 → ℝ) = ![0, 1, 3] := by
  have hmono : Monotone (![-2, 1, 3] : Fin 3 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
  rw [nonnegIsotonicProj_eq_max_zero, isotonicProj_eq_self_of_monotone hmono]
  ext i; fin_cases i <;> norm_num

end ConcreteExamples

end PaperLib.ProbabilityTheory
