module

public import PaperLib.Analysis.SequenceSpace.MaddoxSequence.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Multiplier Duals of Maddox Spaces, Finite-Cube Convexity, and Matrix-Domain Reductions

This module characterizes the $\alpha$-, $\beta$-, and $\gamma$-duals of Maddox's
variable-exponent sequence spaces $\ell_\infty(p)$, $c_0(p)$, and $c(p)$ over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, proves the finite-cube convexity bound for matrix
sums with exponents $1 \le q_n \le Q < \infty$, and establishes the triangular matrix-domain dual
reductions via the lower-triangular matrices $U^{(a)}$ and $V^{(a)}$ associated with Wilansky's
triangular inverse $T^{-1}$.

## Main definitions

* `PaperLib.SequenceSpace.maddoxDualInfty`: the multiplier dual space $M_\infty(p)$.
* `PaperLib.SequenceSpace.maddoxDualZero`: the multiplier dual space $M_0(p)$.
* `PaperLib.SequenceSpace.domainAlphaMatrix`: the lower-triangular matrix $U^{(a)}$ reducing
  $\alpha$-duals of triangular matrix domains.
* `PaperLib.SequenceSpace.domainBetaMatrix`: the lower-triangular matrix $V^{(a)}$ reducing
  $\beta$- and $\gamma$-duals of triangular matrix domains.

## Main results

* **Maddox dual spaces**: integer/real characterizations (`mem_maddoxDualInfty_iff_real`,
  `mem_maddoxDualZero_iff_real`) and classical specializations at $p \equiv 1$
  (`maddoxDualInfty_one`, `maddoxDualZero_one`).
* **$\alpha$-, $\beta$-, and $\gamma$-duals of Maddox spaces**:
  `alphaDual_maddoxLInfty`, `betaDual_maddoxLInfty`, `gammaDual_maddoxLInfty`,
  `alphaDual_maddoxC0`, `betaDual_maddoxC0`, `gammaDual_maddoxC0`, `alphaDual_maddoxC`,
  `betaDual_maddoxC`, `gammaDual_maddoxC`, and their membership `*_iff` lemmas.
* **Finite-cube convexity bound**: `PaperLib.SequenceSpace.sum_rpow_sum_mul_le_cube_finset`,
  `PaperLib.SequenceSpace.tsum_rpow_sum_mul_le_cube`.
* **Triangular matrix-domain dual reductions**: `isLowerTriangularMatrix_domainAlphaMatrix`,
  `isLowerTriangularMatrix_domainBetaMatrix`, `mem_alphaDual_matrixDomain_iff`,
  `mem_betaDual_matrixDomain_iff`, `mem_gammaDual_matrixDomain_iff`.

## References

* I. J. Maddox, *Continuous and Köthe-Toeplitz duals of certain sequence spaces*,
  Math. Proc. Cambridge Philos. Soc. (1969), doi:10.1017/s030500410004439x.
* C. G. Lascarides and I. J. Maddox, *Matrix transformations between some classes of sequences*,
  Math. Proc. Cambridge Philos. Soc. (1970), doi:10.1017/s0305004100001109.
* K.-G. Grosse-Erdmann, *Matrix transformations between the sequence spaces of Maddox*,
  J. Math. Anal. Appl. (1993), doi:10.1006/jmaa.1993.1398.
* A. Wilansky, *Summability through Functional Analysis*, North-Holland (1984),
  doi:10.1016/s0304-0208(08)x7133-6.
* J. Boos and P. Cass, *Classical and Modern Methods in Summability*,
  Oxford University Press (2000), doi:10.1093/oso/9780198501657.001.0001.
* D. Jena, S. Dutta, *Fractional ordered Euler Riesz sequence space*, arXiv:2301.05828 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped BigOperators ComplexConjugate

namespace PaperLib.SequenceSpace

open _root_.SequenceSpace

/-! ### Section 1: Maddox multiplier dual spaces `M_∞(p)` and `M_0(p)` -/

section MaddoxDualSpaces

variable {𝕜 : Type*}

/-- The multiplier dual space
`M_∞(p) = ⋂_{N ≥ 2} {a | Summable (fun k ↦ ‖a k‖ * N ^ (1 / p k))}`. -/
def maddoxDualInfty [Norm 𝕜] (p : ℕ → ℝ) : Set (ℕ → 𝕜) :=
  {a | ∀ N : ℕ, 2 ≤ N → Summable fun k ↦ ‖a k‖ * (N : ℝ) ^ (1 / p k)}

theorem maddoxDualInfty_def [Norm 𝕜] (p : ℕ → ℝ) :
    maddoxDualInfty p =
      ({a : ℕ → 𝕜 | ∀ N : ℕ, 2 ≤ N → Summable fun k ↦ ‖a k‖ * (N : ℝ) ^ (1 / p k)}) :=
  (rfl)

theorem mem_maddoxDualInfty_iff [Norm 𝕜] {p : ℕ → ℝ} {a : ℕ → 𝕜} :
    a ∈ maddoxDualInfty p ↔ ∀ N : ℕ, 2 ≤ N → Summable fun k ↦ ‖a k‖ * (N : ℝ) ^ (1 / p k) :=
  Iff.rfl

/-- The multiplier dual space
`M_0(p) = ⋃_{N ≥ 2} {a | Summable (fun k ↦ ‖a k‖ * N ^ (-1 / p k))}`. -/
def maddoxDualZero [Norm 𝕜] (p : ℕ → ℝ) : Set (ℕ → 𝕜) :=
  {a | ∃ N : ℕ, 2 ≤ N ∧ Summable fun k ↦ ‖a k‖ * (N : ℝ) ^ (-(1 / p k))}

theorem maddoxDualZero_def [Norm 𝕜] (p : ℕ → ℝ) :
    maddoxDualZero p =
      ({a : ℕ → 𝕜 | ∃ N : ℕ, 2 ≤ N ∧ Summable fun k ↦ ‖a k‖ * (N : ℝ) ^ (-(1 / p k))}) :=
  (rfl)

theorem mem_maddoxDualZero_iff [Norm 𝕜] {p : ℕ → ℝ} {a : ℕ → 𝕜} :
    a ∈ maddoxDualZero p ↔ ∃ N : ℕ, 2 ≤ N ∧ Summable fun k ↦ ‖a k‖ * (N : ℝ) ^ (-(1 / p k)) :=
  Iff.rfl

/-- Real-parameter characterization of `M_∞(p)`: `a ∈ M_∞(p)` iff
`Summable (fun k ↦ ‖a k‖ * B ^ (1 / p k))` for every real `B > 1`. -/
theorem mem_maddoxDualInfty_iff_real [SeminormedAddCommGroup 𝕜] {p : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    {a : ℕ → 𝕜} :
    a ∈ maddoxDualInfty p ↔ ∀ B : ℝ, 1 < B → Summable fun k ↦ ‖a k‖ * B ^ (1 / p k) := by
  rw [mem_maddoxDualInfty_iff]
  constructor
  · intro h B hB
    obtain ⟨N, hBN_gt⟩ := exists_nat_gt (max 2 B)
    have hN2 : 2 ≤ N := by exact_mod_cast ((le_max_left 2 B).trans_lt hBN_gt).le
    have hBN : B ≤ (N : ℝ) := (le_max_right 2 B).trans hBN_gt.le
    refine (h N hN2).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith) hBN (one_div_pos.2 (hp k)).le) (norm_nonneg _)
  · intro h N hN
    exact h (N : ℝ) (by exact_mod_cast (by omega : 1 < N))

/-- Real-parameter characterization of `M_0(p)`: `a ∈ M_0(p)` iff there exists a real `B > 1`
such that `Summable (fun k ↦ ‖a k‖ * B ^ (-1 / p k))`. -/
theorem mem_maddoxDualZero_iff_real [SeminormedAddCommGroup 𝕜] {p : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    {a : ℕ → 𝕜} :
    a ∈ maddoxDualZero p ↔ ∃ B : ℝ, 1 < B ∧ Summable fun k ↦ ‖a k‖ * B ^ (-(1 / p k)) := by
  rw [mem_maddoxDualZero_iff]
  constructor
  · rintro ⟨N, hN, hsum⟩
    exact ⟨(N : ℝ), by exact_mod_cast (by omega : 1 < N), hsum⟩
  · rintro ⟨B, hB, hsum⟩
    rcases le_or_gt 2 B with h2B | hB2
    · obtain ⟨N, hBN⟩ := exists_nat_ge B
      have hN2 : 2 ≤ N := by exact_mod_cast h2B.trans hBN
      refine ⟨N, hN2, hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_⟩
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by linarith)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
        (Real.rpow_le_rpow (by linarith) hBN (one_div_pos.2 (hp k)).le)
    · refine ⟨2, le_rfl, hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_⟩
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by linarith)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
        (Real.rpow_le_rpow (by linarith) (by exact_mod_cast hB2.le) (one_div_pos.2 (hp k)).le)

/-- At `p ≡ 1`, `M_∞(1) = ℓ_1`. -/
theorem maddoxDualInfty_one [SeminormedAddCommGroup 𝕜] :
    (maddoxDualInfty (fun _ ↦ (1 : ℝ)) : Set (ℕ → 𝕜)) = {x | MemL1Seq x} := by
  ext a
  rw [mem_maddoxDualInfty_iff, Set.mem_ofPred_eq, memL1Seq_def]
  simp_rw [div_one, Real.rpow_one]
  refine ⟨fun h ↦ ?_, fun ha N _ ↦ ha.mul_right (N : ℝ)⟩
  have h2 := h 2 le_rfl
  simpa using (h2.mul_right (2 : ℝ)⁻¹).congr fun k ↦ by ring

/-- At `p ≡ 1`, `M_0(1) = ℓ_1`. -/
theorem maddoxDualZero_one [SeminormedAddCommGroup 𝕜] :
    (maddoxDualZero (fun _ ↦ (1 : ℝ)) : Set (ℕ → 𝕜)) = {x | MemL1Seq x} := by
  ext a
  rw [mem_maddoxDualZero_iff, Set.mem_ofPred_eq, memL1Seq_def]
  simp_rw [div_one, Real.rpow_neg_one]
  refine ⟨fun ⟨N, hN, hsum⟩ ↦ ?_, fun ha ↦ ⟨2, le_rfl, ha.mul_right _⟩⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  simpa using (hsum.mul_right (N : ℝ)).congr fun k ↦ by
    rw [mul_assoc, inv_mul_cancel₀ hNpos.ne', mul_one]

/-- Every `ℓ_1` sequence belongs to `M_0(p)` whenever `p k > 0`. -/
theorem mem_maddoxDualZero_of_memL1Seq [SeminormedAddCommGroup 𝕜] {p : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    {a : ℕ → 𝕜} (ha : MemL1Seq a) : a ∈ maddoxDualZero p := by
  rw [mem_maddoxDualZero_iff]
  refine ⟨2, le_rfl, (memL1Seq_def a |>.1 ha).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_⟩
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [Real.rpow_neg (by norm_num)]
  exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (one_div_pos.2 (hp k)).le)

end MaddoxDualSpaces

/-! ### Section 2: Multiplier duals of `ℓ_∞(p)`, `c_0(p)`, and `c(p)` -/

section MaddoxMultiplierDuals

private lemma norm_phase_le_one {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) : ‖conj z / (‖z‖ : 𝕜)‖ ≤ 1 := by
  simpa using div_self_le_one ‖z‖

private lemma mul_phase_eq_norm {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    z * (conj z / (‖z‖ : 𝕜)) = (‖z‖ : 𝕜) := by
  rw [mul_div_assoc', mul_comm z (conj z), RCLike.conj_mul]
  rcases eq_or_ne (‖z‖ : 𝕜) 0 with hz | hz
  · simp [hz]
  · field_simp

private lemma memMaddoxLInfty_iff_exists_nat_le {𝕜 : Type*} [SeminormedAddCommGroup 𝕜]
    {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) (x : ℕ → 𝕜) :
    MemMaddoxLInfty p x ↔ ∃ N : ℕ, 2 ≤ N ∧ ∀ k, ‖x k‖ ≤ (N : ℝ) ^ (1 / p k) := by
  rw [memMaddoxLInfty_def]
  constructor
  · rintro ⟨B, hB⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (max 2 B)
    refine ⟨N, by exact_mod_cast ((le_max_left 2 B).trans_lt hN).le, fun k ↦ ?_⟩
    have hpow : ‖x k‖ ^ p k ≤ (N : ℝ) :=
      (hB ⟨k, rfl⟩).trans ((le_max_right 2 B).trans hN.le)
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hpow (one_div_pos.2 (hp k)).le
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (hp k).ne', Real.rpow_one] at hr
  · rintro ⟨N, _, hN⟩
    refine ⟨(N : ℝ), Set.forall_mem_range.2 fun k ↦ ?_⟩
    have hr := Real.rpow_le_rpow (norm_nonneg _) (hN k) (hp k).le
    rwa [← Real.rpow_mul (Nat.cast_nonneg N), one_div_mul_cancel (hp k).ne', Real.rpow_one] at hr

private lemma memMaddoxC0_le_rpow_eventually {𝕜 : Type*} [SeminormedAddCommGroup 𝕜]
    {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) {x : ℕ → 𝕜} (hx : MemMaddoxC0 p x) {N : ℕ} (hN : 2 ≤ N) :
    ∀ᶠ k in atTop, ‖x k‖ ≤ (N : ℝ) ^ (-(1 / p k)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [memMaddoxC0_def] at hx
  refine (hx.eventually (Iic_mem_nhds (inv_pos.2 hNpos))).mono fun k hk ↦ ?_
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hk (one_div_pos.2 (hp k)).le
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (hp k).ne', Real.rpow_one,
    ← Real.rpow_neg_one, ← Real.rpow_mul hNpos.le, neg_one_mul] at hr
  exact hr

/-- Any `x ∈ c(p)` is bounded whenever `p k > 0` for all `k` (even without assuming `p` bounded
above). -/
theorem MemMaddoxC.memLInftySeq {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] {p : ℕ → ℝ}
    (hp : ∀ k, 0 < p k) {x : ℕ → 𝕜} (hx : MemMaddoxC p x) : MemLInftySeq x := by
  obtain ⟨l, hl⟩ := (memMaddoxC_def p x).1 hx
  obtain ⟨K, hK⟩ := (hl.eventually (Iio_mem_nhds zero_lt_one)).exists_forall_of_atTop
  have htail (k : ℕ) (hk : K ≤ k) : ‖x k‖ ≤ ‖l‖ + 1 := by
    have hlt : ‖x k - l‖ < 1 := by
      by_contra! hge
      have := Real.one_le_rpow hge (hp k).le
      linarith [hK k hk]
    linarith [norm_sub_norm_le (x k) l]
  let B : ℝ := max (‖l‖ + 1) ((Finset.range (K + 1)).sup' (by simp) fun k ↦ ‖x k‖)
  refine (memLInftySeq_def x).2 ⟨B, Set.forall_mem_range.2 fun k ↦ ?_⟩
  by_cases hk : K ≤ k
  · exact (htail k hk).trans (le_max_left _ _)
  · exact (Finset.le_sup' (fun j ↦ ‖x j‖) (Finset.mem_range.2 (by omega : k < K + 1))).trans
      (le_max_right _ _)

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma mem_alphaDual_maddoxLInfty_of_mem {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) {a : ℕ → 𝕜}
    (ha : a ∈ maddoxDualInfty p) : a ∈ alphaDual {x | MemMaddoxLInfty p x} := by
  rw [mem_alphaDual_iff]
  intro x hx
  rw [Set.mem_ofPred_eq, memMaddoxLInfty_iff_exists_nat_le hp] at hx
  obtain ⟨N, hN, hxN⟩ := hx
  rw [memL1Seq_def]
  exact ((mem_maddoxDualInfty_iff.1 ha) N hN).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hxN k) (norm_nonneg _)

private lemma mem_maddoxDualInfty_of_gammaDual {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) {a : ℕ → 𝕜}
    (ha : a ∈ gammaDual {x | MemMaddoxLInfty p x}) : a ∈ maddoxDualInfty p := by
  rw [mem_maddoxDualInfty_iff]
  intro N hN
  let x : ℕ → 𝕜 := fun k ↦ (conj (a k) / (‖a k‖ : 𝕜)) * (((N : ℝ) ^ (1 / p k) : ℝ) : 𝕜)
  have hx_mem : x ∈ {y : ℕ → 𝕜 | MemMaddoxLInfty p y} := by
    rw [Set.mem_ofPred_eq, memMaddoxLInfty_iff_exists_nat_le hp]
    refine ⟨N, hN, fun k ↦ ?_⟩
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg N) _) (norm_phase_le_one _)
  obtain ⟨M, hM⟩ := (memBSSeq_def _).1 (mem_gammaDual_iff.1 ha x hx_mem)
  refine summable_of_sum_le (c := M) (fun _ ↦ by positivity) fun s ↦ ?_
  let m : ℕ := s.sup id
  have hsub : s ⊆ Finset.range (m + 1) := fun k hk ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  calc ∑ k ∈ s, ‖a k‖ * (N : ℝ) ^ (1 / p k)
      ≤ ∑ k ∈ Finset.range (m + 1), ‖a k‖ * (N : ℝ) ^ (1 / p k) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = ‖∑ k ∈ Finset.range (m + 1), a k * x k‖ := by
        have heq : ∑ k ∈ Finset.range (m + 1), a k * x k =
            ((∑ k ∈ Finset.range (m + 1), ‖a k‖ * (N : ℝ) ^ (1 / p k) : ℝ) : 𝕜) := by
          push_cast
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [x]
          rw [← mul_assoc, mul_phase_eq_norm]
        rw [heq, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    _ ≤ M := hM ⟨m, rfl⟩

/-- The `α`-dual of `ℓ_∞(p)` is `M_∞(p)`. -/
theorem alphaDual_maddoxLInfty {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) :
    (alphaDual {x : ℕ → 𝕜 | MemMaddoxLInfty p x} : Set (ℕ → 𝕜)) = maddoxDualInfty p :=
  Set.Subset.antisymm
    (fun _ ha ↦ mem_maddoxDualInfty_of_gammaDual hp
      (betaDual_subset_gammaDual _ (alphaDual_subset_betaDual _ ha)))
    (fun _ ha ↦ mem_alphaDual_maddoxLInfty_of_mem hp ha)

/-- The `β`-dual of `ℓ_∞(p)` is `M_∞(p)`. -/
theorem betaDual_maddoxLInfty {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) :
    (betaDual {x : ℕ → 𝕜 | MemMaddoxLInfty p x} : Set (ℕ → 𝕜)) = maddoxDualInfty p :=
  Set.Subset.antisymm
    (fun _ ha ↦ mem_maddoxDualInfty_of_gammaDual hp (betaDual_subset_gammaDual _ ha))
    (fun _ ha ↦ alphaDual_subset_betaDual _ (mem_alphaDual_maddoxLInfty_of_mem hp ha))

/-- The `γ`-dual of `ℓ_∞(p)` is `M_∞(p)`. -/
theorem gammaDual_maddoxLInfty {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) :
    (gammaDual {x : ℕ → 𝕜 | MemMaddoxLInfty p x} : Set (ℕ → 𝕜)) = maddoxDualInfty p :=
  Set.Subset.antisymm
    (fun _ ha ↦ mem_maddoxDualInfty_of_gammaDual hp ha)
    (fun _ ha ↦ betaDual_subset_gammaDual _
      (alphaDual_subset_betaDual _ (mem_alphaDual_maddoxLInfty_of_mem hp ha)))

private lemma mem_alphaDual_maddoxC0_of_mem {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) {a : ℕ → 𝕜}
    (ha : a ∈ maddoxDualZero p) : a ∈ alphaDual {x | MemMaddoxC0 p x} := by
  obtain ⟨N, hN, hsum⟩ := (mem_maddoxDualZero_iff.1 ha)
  refine mem_alphaDual_iff.2 fun x hx ↦ (memL1Seq_def _).2 ?_
  obtain ⟨K, hK⟩ := (memMaddoxC0_le_rpow_eventually hp hx hN).exists_forall_of_atTop
  refine (summable_nat_add_iff K).1 ?_
  refine (hsum.comp_injective (add_left_injective K)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun k ↦ ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hK (k + K) (Nat.le_add_left K k)) (norm_nonneg _)

private lemma mem_maddoxDualZero_of_gammaDual {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) {a : ℕ → 𝕜}
    (ha : a ∈ gammaDual {x | MemMaddoxC0 p x}) : a ∈ maddoxDualZero p := by
  by_contra hnot
  rw [mem_maddoxDualZero_iff] at hnot
  push Not at hnot
  have hstep (r k₀ : ℕ) : ∃ k₁ : ℕ, k₀ < k₁ ∧
      1 < ∑ k ∈ Finset.Ico k₀ k₁, ‖a k‖ * ((r + 2 : ℕ) : ℝ) ^ (-(1 / p k)) := by
    have hdiv : ¬ Summable fun k ↦ ‖a k‖ * ((r + 2 : ℕ) : ℝ) ^ (-(1 / p k)) :=
      hnot (r + 2) (by omega)
    have hnsum : ¬ Summable fun k ↦ ‖a (k + k₀)‖ * ((r + 2 : ℕ) : ℝ) ^ (-(1 / p (k + k₀))) := by
      rwa [summable_nat_add_iff k₀ (f := fun k ↦ ‖a k‖ * ((r + 2 : ℕ) : ℝ) ^ (-(1 / p k)))]
    let s : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.range m,
      ‖a (k + k₀)‖ * ((r + 2 : ℕ) : ℝ) ^ (-(1 / p (k + k₀)))
    have hs_mono : Monotone s := fun _ _ h ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono h) fun _ _ _ ↦ by positivity
    have hnot_bdd : ¬ BddAbove (Set.range s) := fun ⟨B, hB⟩ ↦
      hnsum (summable_of_sum_range_le (fun _ ↦ by positivity) fun m ↦ hB ⟨m, rfl⟩)
    have hex : ∃ m : ℕ, 1 < s m := by
      by_contra! hle
      exact hnot_bdd ⟨1, Set.forall_mem_range.2 hle⟩
    obtain ⟨m, hm⟩ := hex
    refine ⟨k₀ + (m + 1), by omega, ?_⟩
    have hsum_eq :
        ∑ k ∈ Finset.Ico k₀ (k₀ + (m + 1)), ‖a k‖ * ((r + 2 : ℕ) : ℝ) ^ (-(1 / p k)) =
          s (m + 1) := by
      simp only [s, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm k₀ k]
    have hm_le : s m ≤ s (m + 1) := hs_mono (Nat.le_succ m)
    linarith
  let K : ℕ → ℕ := Nat.rec 0 fun r cur ↦ (hstep r cur).choose
  have hK_lt (r : ℕ) : K r < K (r + 1) := (hstep r (K r)).choose_spec.1
  have hK_sum (r : ℕ) :
      1 < ∑ k ∈ Finset.Ico (K r) (K (r + 1)), ‖a k‖ * ((r + 2 : ℕ) : ℝ) ^ (-(1 / p k)) :=
    (hstep r (K r)).choose_spec.2
  have hK_strict : StrictMono K := strictMono_nat_of_lt_succ hK_lt
  have hK0 : K 0 = 0 := rfl
  let block : ℕ → ℕ := fun k ↦ Nat.find (show ∃ r : ℕ, k < K (r + 1) from
    ⟨k, lt_of_le_of_lt (hK_strict.id_le k) (hK_lt k)⟩)
  have hblock_mem (k : ℕ) : k ∈ Finset.Ico (K (block k)) (K (block k + 1)) := by
    refine Finset.mem_Ico.2 ⟨?_, Nat.find_spec (⟨k, lt_of_le_of_lt (hK_strict.id_le k) (hK_lt k)⟩ :
      ∃ r : ℕ, k < K (r + 1))⟩
    cases hb : block k with
    | zero => rw [hK0]; exact Nat.zero_le k
    | succ r =>
      by_contra! hlt
      have : block k ≤ r := Nat.find_min' _ hlt
      omega
  have hblock_eq {r k : ℕ} (hk : k ∈ Finset.Ico (K r) (K (r + 1))) : block k = r := by
    rw [Finset.mem_Ico] at hk
    refine (Nat.find_eq_iff _).2 ⟨hk.2, fun j hj hjk ↦ ?_⟩
    exact absurd hjk (not_lt.2 (le_trans (hK_strict.monotone (Nat.succ_le_of_lt hj)) hk.1))
  let x : ℕ → 𝕜 := fun k ↦
    (conj (a k) / (‖a k‖ : 𝕜)) * ((((block k + 2 : ℕ) : ℝ) ^ (-(1 / p k)) : ℝ) : 𝕜)
  have hx_mem : x ∈ {y : ℕ → 𝕜 | MemMaddoxC0 p y} := by
    rw [Set.mem_ofPred_eq, memMaddoxC0_def, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R, hR⟩ := exists_nat_one_div_lt hε
    refine ⟨K R, fun k hk ↦ ?_⟩
    have hRb : R ≤ block k := by
      by_contra! hlt
      have hk_lt : k < K (block k + 1) := (Finset.mem_Ico.1 (hblock_mem k)).2
      have hlt' := hk_lt.trans_le (hK_strict.monotone hlt)
      omega
    have hnorm_le : ‖x k‖ ≤ ((block k + 2 : ℕ) : ℝ) ^ (-(1 / p k)) := by
      rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (norm_phase_le_one _)
    have hrpow : ‖x k‖ ^ p k ≤ ((block k + 2 : ℕ) : ℝ)⁻¹ := by
      have h1 := Real.rpow_le_rpow (norm_nonneg _) hnorm_le (hp k).le
      rwa [← Real.rpow_mul (Nat.cast_nonneg _), neg_mul, one_div_mul_cancel (hp k).ne',
        Real.rpow_neg_one] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have hleR : ((block k + 2 : ℕ) : ℝ)⁻¹ ≤ ((R + 1 : ℕ) : ℝ)⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      exact_mod_cast (by omega : R + 1 ≤ block k + 2)
    exact hrpow.trans_lt (hleR.trans_lt (by simpa [one_div] using hR))
  obtain ⟨M, hM⟩ := (memBSSeq_def _).1 (mem_gammaDual_iff.1 ha x hx_mem)
  obtain ⟨R, hR⟩ := exists_nat_gt M
  have hKR_pos : 0 < K (R + 1) := lt_of_le_of_lt (Nat.zero_le (K R)) (hK_lt R)
  have hsum_big :
      ((R + 1 : ℕ) : ℝ) < ∑ k ∈ Finset.range (K (R + 1)), ‖a k‖ *
        ((block k + 2 : ℕ) : ℝ) ^ (-(1 / p k)) := by
    have hpart (m : ℕ) :
        (m : ℝ) ≤ ∑ k ∈ Finset.range (K m), ‖a k‖ * ((block k + 2 : ℕ) : ℝ) ^ (-(1 / p k)) := by
      induction m with
      | zero => simp [hK0]
      | succ m ih =>
        have hsplit :
            Finset.range (K (m + 1)) = Finset.range (K m) ∪ Finset.Ico (K m) (K (m + 1)) := by
          ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
          constructor
          · intro hk; exact lt_or_ge k (K m) |>.imp id fun h ↦ ⟨h, hk⟩
          · rintro (hk | ⟨_, hk⟩)
            · exact hk.trans (hK_lt m)
            · exact hk
        have hdisj : Disjoint (Finset.range (K m)) (Finset.Ico (K m) (K (m + 1))) :=
          Finset.disjoint_left.2 fun k hk1 hk2 ↦ by
            rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
        rw [hsplit, Finset.sum_union hdisj]
        have hblk : ∑ k ∈ Finset.Ico (K m) (K (m + 1)),
            ‖a k‖ * ((block k + 2 : ℕ) : ℝ) ^ (-(1 / p k)) =
            ∑ k ∈ Finset.Ico (K m) (K (m + 1)),
              ‖a k‖ * ((m + 2 : ℕ) : ℝ) ^ (-(1 / p k)) :=
          Finset.sum_congr rfl fun k hk ↦ by rw [hblock_eq hk]
        rw [hblk, Nat.cast_add, Nat.cast_one]
        linarith [hK_sum m]
    have hm_lt : ((R + 1 : ℕ) : ℝ) < ∑ k ∈ Finset.range (K (R + 1)),
        ‖a k‖ * ((block k + 2 : ℕ) : ℝ) ^ (-(1 / p k)) := by
      have hR_le : (R : ℝ) ≤ ∑ k ∈ Finset.range (K R),
          ‖a k‖ * ((block k + 2 : ℕ) : ℝ) ^ (-(1 / p k)) := hpart R
      have hsplitR :
          Finset.range (K (R + 1)) = Finset.range (K R) ∪ Finset.Ico (K R) (K (R + 1)) := by
        ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        constructor
        · intro hk; exact lt_or_ge k (K R) |>.imp id fun h ↦ ⟨h, hk⟩
        · rintro (hk | ⟨_, hk⟩)
          · exact hk.trans (hK_lt R)
          · exact hk
      have hdisjR : Disjoint (Finset.range (K R)) (Finset.Ico (K R) (K (R + 1))) :=
        Finset.disjoint_left.2 fun k hk1 hk2 ↦ by
          rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
      rw [hsplitR, Finset.sum_union hdisjR]
      have hblkR : ∑ k ∈ Finset.Ico (K R) (K (R + 1)),
          ‖a k‖ * ((block k + 2 : ℕ) : ℝ) ^ (-(1 / p k)) =
          ∑ k ∈ Finset.Ico (K R) (K (R + 1)),
            ‖a k‖ * ((R + 2 : ℕ) : ℝ) ^ (-(1 / p k)) :=
        Finset.sum_congr rfl fun k hk ↦ by rw [hblock_eq hk]
      rw [hblkR, Nat.cast_add, Nat.cast_one]
      linarith [hK_sum R]
    exact hm_lt
  have hnorm_eq :
      ‖∑ k ∈ Finset.range (K (R + 1)), a k * x k‖ =
        ∑ k ∈ Finset.range (K (R + 1)), ‖a k‖ * ((block k + 2 : ℕ) : ℝ) ^ (-(1 / p k)) := by
    have heq : ∑ k ∈ Finset.range (K (R + 1)), a k * x k =
        ((∑ k ∈ Finset.range (K (R + 1)),
          ‖a k‖ * ((block k + 2 : ℕ) : ℝ) ^ (-(1 / p k)) : ℝ) : 𝕜) := by
      push_cast
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [x]
      rw [← mul_assoc, mul_phase_eq_norm]
      norm_cast
    rw [heq, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  have hleM : ‖∑ k ∈ Finset.range (K (R + 1)), a k * x k‖ ≤ M := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hKR_pos.ne'
    rw [hn]
    exact hM ⟨n, rfl⟩
  have hcastR : (R : ℝ) + 1 = ((R + 1 : ℕ) : ℝ) := by push_cast; ring
  linarith

/-- The `α`-dual of `c₀(p)` is `M_0(p)`. -/
theorem alphaDual_maddoxC0 {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) :
    (alphaDual {x : ℕ → 𝕜 | MemMaddoxC0 p x} : Set (ℕ → 𝕜)) = maddoxDualZero p :=
  Set.Subset.antisymm
    (fun _ ha ↦ mem_maddoxDualZero_of_gammaDual hp
      (betaDual_subset_gammaDual _ (alphaDual_subset_betaDual _ ha)))
    (fun _ ha ↦ mem_alphaDual_maddoxC0_of_mem hp ha)

/-- The `β`-dual of `c₀(p)` is `M_0(p)`. -/
theorem betaDual_maddoxC0 {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) :
    (betaDual {x : ℕ → 𝕜 | MemMaddoxC0 p x} : Set (ℕ → 𝕜)) = maddoxDualZero p :=
  Set.Subset.antisymm
    (fun _ ha ↦ mem_maddoxDualZero_of_gammaDual hp (betaDual_subset_gammaDual _ ha))
    (fun _ ha ↦ alphaDual_subset_betaDual _ (mem_alphaDual_maddoxC0_of_mem hp ha))

/-- The `γ`-dual of `c₀(p)` is `M_0(p)`. -/
theorem gammaDual_maddoxC0 {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) :
    (gammaDual {x : ℕ → 𝕜 | MemMaddoxC0 p x} : Set (ℕ → 𝕜)) = maddoxDualZero p :=
  Set.Subset.antisymm
    (fun _ ha ↦ mem_maddoxDualZero_of_gammaDual hp ha)
    (fun _ ha ↦ betaDual_subset_gammaDual _
      (alphaDual_subset_betaDual _ (mem_alphaDual_maddoxC0_of_mem hp ha)))

private lemma memMaddoxC_constOne {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) :
    MemMaddoxC p (constOneSeq : ℕ → 𝕜) :=
  (memMaddoxC_def p (constOneSeq : ℕ → 𝕜)).2
    ⟨1, tendsto_const_nhds.congr fun k ↦ by
      simp [constOneSeq_apply, Real.zero_rpow (hp k).ne']⟩

private lemma maddoxC0_subset_maddoxC (p : ℕ → ℝ) :
    ({x : ℕ → 𝕜 | MemMaddoxC0 p x}) ⊆ {x | MemMaddoxC p x} :=
  fun _ hx ↦ MemMaddoxC0.memMaddoxC hx

/-- The `α`-dual of `c(p)` is `ℓ_1`. -/
theorem alphaDual_maddoxC {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) :
    (alphaDual {x : ℕ → 𝕜 | MemMaddoxC p x} : Set (ℕ → 𝕜)) = {a | MemL1Seq a} := by
  ext a
  rw [mem_alphaDual_iff, Set.mem_ofPred_eq, memL1Seq_def]
  refine ⟨fun ha ↦ ?_, fun ha x hx ↦ ?_⟩
  · simpa only [constOneSeq_apply, mul_one] using
      (memL1Seq_def _).1 (ha constOneSeq (memMaddoxC_constOne hp))
  · obtain ⟨B, hB⟩ := (memLInftySeq_def x).1 (MemMaddoxC.memLInftySeq hp hx)
    rw [memL1Seq_def]
    exact (ha.mul_right B).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB ⟨k, rfl⟩) (norm_nonneg _)

/-- The `β`-dual of `c(p)` is `M_0(p) ∩ cs`. -/
theorem betaDual_maddoxC {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) :
    (betaDual {x : ℕ → 𝕜 | MemMaddoxC p x} : Set (ℕ → 𝕜)) =
      maddoxDualZero p ∩ {a | MemCSSeq a} := by
  ext a
  refine ⟨fun ha ↦ ⟨?_, ?_⟩, fun ⟨ha0, hacs⟩ ↦ mem_betaDual_iff.2 fun x hx ↦ ?_⟩
  · rw [← betaDual_maddoxC0 hp (𝕜 := 𝕜)]
    exact betaDual_antitone (maddoxC0_subset_maddoxC p) ha
  · rw [Set.mem_ofPred_eq]
    simpa only [constOneSeq_apply, mul_one] using
      mem_betaDual_iff.1 ha constOneSeq (memMaddoxC_constOne hp)
  · obtain ⟨l, hl⟩ := (memMaddoxC_def p x).1 hx
    have hy : (fun k ↦ a k * (x k - l)) ∈ {z | MemCSSeq z} :=
      ((mem_alphaDual_iff.1 (alphaDual_maddoxC0 hp (𝕜 := 𝕜) ▸ ha0)) _
        ((memMaddoxC0_def p _).2 hl)).memCSSeq
    have hmul : (fun k ↦ a k * x k) = (fun k ↦ a k * (x k - l)) + l • a := by
      ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hmul]
    exact hy.add (hacs.smul l)

/-- The `γ`-dual of `c(p)` is `M_0(p) ∩ bs`. -/
theorem gammaDual_maddoxC {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) :
    (gammaDual {x : ℕ → 𝕜 | MemMaddoxC p x} : Set (ℕ → 𝕜)) =
      maddoxDualZero p ∩ {a | MemBSSeq a} := by
  ext a
  refine ⟨fun ha ↦ ⟨?_, ?_⟩, fun ⟨ha0, habs⟩ ↦ mem_gammaDual_iff.2 fun x hx ↦ ?_⟩
  · rw [← gammaDual_maddoxC0 hp (𝕜 := 𝕜)]
    exact gammaDual_antitone (maddoxC0_subset_maddoxC p) ha
  · rw [Set.mem_ofPred_eq]
    simpa only [constOneSeq_apply, mul_one] using
      mem_gammaDual_iff.1 ha constOneSeq (memMaddoxC_constOne hp)
  · obtain ⟨l, hl⟩ := (memMaddoxC_def p x).1 hx
    have hy : MemBSSeq (fun k ↦ a k * (x k - l)) :=
      MemCSSeq.memBSSeq (((mem_alphaDual_iff.1 (alphaDual_maddoxC0 hp (𝕜 := 𝕜) ▸ ha0)) _
        ((memMaddoxC0_def p _).2 hl)).memCSSeq)
    obtain ⟨M₁, hM₁⟩ := (memBSSeq_def _).1 hy
    obtain ⟨M₂, hM₂⟩ := (memBSSeq_def _).1 habs
    refine (memBSSeq_def _).2 ⟨M₁ + ‖l‖ * M₂, Set.forall_mem_range.2 fun n ↦ ?_⟩
    have hsum : ∑ k ∈ Finset.range (n + 1), a k * x k =
        (∑ k ∈ Finset.range (n + 1), a k * (x k - l)) +
          l * ∑ k ∈ Finset.range (n + 1), a k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum]
    refine (norm_add_le _ _).trans (add_le_add (hM₁ ⟨n, rfl⟩) ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM₂ ⟨n, rfl⟩) (norm_nonneg l)

theorem mem_alphaDual_maddoxLInfty_iff {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) {a : ℕ → 𝕜} :
    a ∈ alphaDual {x : ℕ → 𝕜 | MemMaddoxLInfty p x} ↔ a ∈ maddoxDualInfty p := by
  rw [alphaDual_maddoxLInfty hp]

theorem mem_betaDual_maddoxLInfty_iff {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) {a : ℕ → 𝕜} :
    a ∈ betaDual {x : ℕ → 𝕜 | MemMaddoxLInfty p x} ↔ a ∈ maddoxDualInfty p := by
  rw [betaDual_maddoxLInfty hp]

theorem mem_gammaDual_maddoxLInfty_iff {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) {a : ℕ → 𝕜} :
    a ∈ gammaDual {x : ℕ → 𝕜 | MemMaddoxLInfty p x} ↔ a ∈ maddoxDualInfty p := by
  rw [gammaDual_maddoxLInfty hp]

theorem mem_alphaDual_maddoxC0_iff {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) {a : ℕ → 𝕜} :
    a ∈ alphaDual {x : ℕ → 𝕜 | MemMaddoxC0 p x} ↔ a ∈ maddoxDualZero p := by
  rw [alphaDual_maddoxC0 hp]

theorem mem_betaDual_maddoxC0_iff {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) {a : ℕ → 𝕜} :
    a ∈ betaDual {x : ℕ → 𝕜 | MemMaddoxC0 p x} ↔ a ∈ maddoxDualZero p := by
  rw [betaDual_maddoxC0 hp]

theorem mem_gammaDual_maddoxC0_iff {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) {a : ℕ → 𝕜} :
    a ∈ gammaDual {x : ℕ → 𝕜 | MemMaddoxC0 p x} ↔ a ∈ maddoxDualZero p := by
  rw [gammaDual_maddoxC0 hp]

theorem mem_alphaDual_maddoxC_iff {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) {a : ℕ → 𝕜} :
    a ∈ alphaDual {x : ℕ → 𝕜 | MemMaddoxC p x} ↔ MemL1Seq a := by
  rw [alphaDual_maddoxC hp, Set.mem_ofPred_eq]

theorem mem_betaDual_maddoxC_iff {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) {a : ℕ → 𝕜} :
    a ∈ betaDual {x : ℕ → 𝕜 | MemMaddoxC p x} ↔ a ∈ maddoxDualZero p ∧ MemCSSeq a := by
  rw [betaDual_maddoxC hp, Set.mem_inter_iff]; rfl

theorem mem_gammaDual_maddoxC_iff {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) {a : ℕ → 𝕜} :
    a ∈ gammaDual {x : ℕ → 𝕜 | MemMaddoxC p x} ↔ a ∈ maddoxDualZero p ∧ MemBSSeq a := by
  rw [gammaDual_maddoxC hp, Set.mem_inter_iff]; rfl

end MaddoxMultiplierDuals

/-! ### Section 3: Finite-cube convexity bound for matrix sums -/

section CubeConvexity

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma sum_rpow_cube_real {q : ℕ → ℝ} (hq1 : ∀ n, 1 ≤ q n) {Q : ℝ} (hqQ : ∀ n, q n ≤ Q)
    {b : ℕ → ℕ → 𝕜} {C : ℝ} (hC : ∀ N K : Finset ℕ, ∑ n ∈ N, ‖∑ k ∈ K, b n k‖ ^ q n ≤ C)
    (N K : Finset ℕ) (u : ℕ → ℝ) (hu : ∀ k ∈ K, |u k| ≤ 1) :
    ∑ n ∈ N, ‖∑ k ∈ K, b n k * (u k : 𝕜)‖ ^ q n ≤ 2 ^ Q * C := by
  have hvertex :
      ∀ S : Finset ℕ, ∀ u : ℕ → ℝ,
        (∀ k ∈ K \ S, u k = 1 ∨ u k = -1) →
        (∀ k ∈ S, |u k| ≤ 1) →
        ∃ ε : ℕ → ℝ, (∀ k ∈ K, ε k = 1 ∨ ε k = -1) ∧
          ∑ n ∈ N, ‖∑ k ∈ K, b n k * (u k : 𝕜)‖ ^ q n ≤
            ∑ n ∈ N, ‖∑ k ∈ K, b n k * (ε k : 𝕜)‖ ^ q n := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro u hu_diff _
      refine ⟨u, fun k hk ↦ hu_diff k (by simpa using hk), le_rfl⟩
    | insert a S ha ih =>
      intro u hu_diff hu_S
      set t : ℝ := u a
      have ht_le : |t| ≤ 1 := hu_S a (Finset.mem_insert_self a S)
      have ht_bounds : -1 ≤ t ∧ t ≤ 1 := abs_le.1 ht_le
      let w₁ : ℝ := (1 + t) / 2
      let w₂ : ℝ := (1 - t) / 2
      have hw₁ : 0 ≤ w₁ := by dsimp only [w₁]; linarith
      have hw₂ : 0 ≤ w₂ := by dsimp only [w₂]; linarith
      have hw_sum : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; ring
      let u₁ : ℕ → ℝ := Function.update u a 1
      let u₂ : ℕ → ℝ := Function.update u a (-1)
      have hu₁_diff : ∀ k ∈ K \ S, u₁ k = 1 ∨ u₁ k = -1 := fun k hk ↦ by
        rw [Finset.mem_sdiff] at hk
        by_cases hka : k = a
        · left; simp [u₁, hka]
        · have hk' : k ∈ K \ insert a S := Finset.mem_sdiff.2
            ⟨hk.1, fun h ↦ hk.2 ((Finset.mem_insert.1 h).resolve_left hka)⟩
          simpa [u₁, hka] using hu_diff k hk'
      have hu₂_diff : ∀ k ∈ K \ S, u₂ k = 1 ∨ u₂ k = -1 := fun k hk ↦ by
        rw [Finset.mem_sdiff] at hk
        by_cases hka : k = a
        · right; simp [u₂, hka]
        · have hk' : k ∈ K \ insert a S := Finset.mem_sdiff.2
            ⟨hk.1, fun h ↦ hk.2 ((Finset.mem_insert.1 h).resolve_left hka)⟩
          simpa [u₂, hka] using hu_diff k hk'
      have hu₁_S : ∀ k ∈ S, |u₁ k| ≤ 1 := fun k hk ↦ by
        have hka : k ≠ a := fun h ↦ ha (h ▸ hk)
        simpa [u₁, hka] using hu_S k (Finset.mem_insert_of_mem hk)
      have hu₂_S : ∀ k ∈ S, |u₂ k| ≤ 1 := fun k hk ↦ by
        have hka : k ≠ a := fun h ↦ ha (h ▸ hk)
        simpa [u₂, hka] using hu_S k (Finset.mem_insert_of_mem hk)
      obtain ⟨ε₁, hε₁_pm, hε₁_le⟩ := ih u₁ hu₁_diff hu₁_S
      obtain ⟨ε₂, hε₂_pm, hε₂_le⟩ := ih u₂ hu₂_diff hu₂_S
      have hconv :
          ∑ n ∈ N, ‖∑ k ∈ K, b n k * (u k : 𝕜)‖ ^ q n ≤
            w₁ * ∑ n ∈ N, ‖∑ k ∈ K, b n k * (u₁ k : 𝕜)‖ ^ q n +
            w₂ * ∑ n ∈ N, ‖∑ k ∈ K, b n k * (u₂ k : 𝕜)‖ ^ q n := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun n _ ↦ ?_
        have hcomb : ∑ k ∈ K, b n k * (u k : 𝕜) =
            (w₁ : 𝕜) * (∑ k ∈ K, b n k * (u₁ k : 𝕜)) +
            (w₂ : 𝕜) * (∑ k ∈ K, b n k * (u₂ k : 𝕜)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hka : k = a
          · subst hka
            simp only [u₁, u₂, Function.update_self, RCLike.ofReal_one, RCLike.ofReal_neg,
              w₁, w₂, t]
            have hreal : (u k : 𝕜) = (((1 + u k) / 2 : ℝ) : 𝕜) * 1 +
                (((1 - u k) / 2 : ℝ) : 𝕜) * (-1 : 𝕜) := by
              have hr : u k = (1 + u k) / 2 * 1 + (1 - u k) / 2 * (-1) := by ring
              calc (u k : 𝕜) = (((1 + u k) / 2 * 1 + (1 - u k) / 2 * (-1) : ℝ) : 𝕜) := by rw [← hr]
                _ = _ := by push_cast; ring
            conv_lhs => rw [hreal]
            ring
          · simp only [u₁, u₂, Function.update_of_ne hka]
            calc b n k * (u k : 𝕜)
                = ((w₁ + w₂ : ℝ) : 𝕜) * (b n k * (u k : 𝕜)) := by
                    rw [hw_sum, RCLike.ofReal_one, one_mul]
              _ = (w₁ : 𝕜) * (b n k * (u k : 𝕜)) + (w₂ : 𝕜) * (b n k * (u k : 𝕜)) := by
                    rw [RCLike.ofReal_add]; ring
        have hnorm : ‖∑ k ∈ K, b n k * (u k : 𝕜)‖ ≤
            w₁ * ‖∑ k ∈ K, b n k * (u₁ k : 𝕜)‖ + w₂ * ‖∑ k ∈ K, b n k * (u₂ k : 𝕜)‖ := by
          rw [hcomb]
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg hw₁,
            abs_of_nonneg hw₂]
        have hmono := Real.rpow_le_rpow (norm_nonneg _) hnorm (zero_le_one.trans (hq1 n))
        have hjensen := (convexOn_rpow (hq1 n)).2
          (Set.mem_Ici.2 (norm_nonneg (∑ k ∈ K, b n k * (u₁ k : 𝕜))))
          (Set.mem_Ici.2 (norm_nonneg (∑ k ∈ K, b n k * (u₂ k : 𝕜)))) hw₁ hw₂ hw_sum
        exact hmono.trans (by simpa [smul_eq_mul] using hjensen)
      have hmax_step :
          w₁ * ∑ n ∈ N, ‖∑ k ∈ K, b n k * (u₁ k : 𝕜)‖ ^ q n +
          w₂ * ∑ n ∈ N, ‖∑ k ∈ K, b n k * (u₂ k : 𝕜)‖ ^ q n ≤
            max (∑ n ∈ N, ‖∑ k ∈ K, b n k * (ε₁ k : 𝕜)‖ ^ q n)
                (∑ n ∈ N, ‖∑ k ∈ K, b n k * (ε₂ k : 𝕜)‖ ^ q n) := by
        calc w₁ * ∑ n ∈ N, ‖∑ k ∈ K, b n k * (u₁ k : 𝕜)‖ ^ q n +
            w₂ * ∑ n ∈ N, ‖∑ k ∈ K, b n k * (u₂ k : 𝕜)‖ ^ q n
            ≤ w₁ * ∑ n ∈ N, ‖∑ k ∈ K, b n k * (ε₁ k : 𝕜)‖ ^ q n +
              w₂ * ∑ n ∈ N, ‖∑ k ∈ K, b n k * (ε₂ k : 𝕜)‖ ^ q n :=
              add_le_add (mul_le_mul_of_nonneg_left hε₁_le hw₁)
                (mul_le_mul_of_nonneg_left hε₂_le hw₂)
          _ ≤ w₁ * max (∑ n ∈ N, ‖∑ k ∈ K, b n k * (ε₁ k : 𝕜)‖ ^ q n)
                    (∑ n ∈ N, ‖∑ k ∈ K, b n k * (ε₂ k : 𝕜)‖ ^ q n) +
              w₂ * max (∑ n ∈ N, ‖∑ k ∈ K, b n k * (ε₁ k : 𝕜)‖ ^ q n)
                    (∑ n ∈ N, ‖∑ k ∈ K, b n k * (ε₂ k : 𝕜)‖ ^ q n) :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hw₁)
                (mul_le_mul_of_nonneg_left (le_max_right _ _) hw₂)
          _ = max (∑ n ∈ N, ‖∑ k ∈ K, b n k * (ε₁ k : 𝕜)‖ ^ q n)
                  (∑ n ∈ N, ‖∑ k ∈ K, b n k * (ε₂ k : 𝕜)‖ ^ q n) := by
              rw [← add_mul, hw_sum, one_mul]
      rcases le_total (∑ n ∈ N, ‖∑ k ∈ K, b n k * (ε₁ k : 𝕜)‖ ^ q n)
          (∑ n ∈ N, ‖∑ k ∈ K, b n k * (ε₂ k : 𝕜)‖ ^ q n) with h12 | h21
      · exact ⟨ε₂, hε₂_pm, hconv.trans (hmax_step.trans_eq (max_eq_right h12))⟩
      · exact ⟨ε₁, hε₁_pm, hconv.trans (hmax_step.trans_eq (max_eq_left h21))⟩
  obtain ⟨ε, hε_pm, hε_le⟩ := hvertex K u (fun k hk ↦ by simp at hk) hu
  let Kpos : Finset ℕ := K.filter fun k ↦ ε k = 1
  let Kneg : Finset ℕ := K.filter fun k ↦ ε k = -1
  have hε_split (n : ℕ) :
      ∑ k ∈ K, b n k * (ε k : 𝕜) = (∑ k ∈ Kpos, b n k) - ∑ k ∈ Kneg, b n k := by
    rw [← Finset.sum_filter_add_sum_filter_not K (fun k ↦ ε k = 1)]
    have hpos : ∑ k ∈ K.filter (fun k ↦ ε k = 1), b n k * (ε k : 𝕜) = ∑ k ∈ Kpos, b n k :=
      Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.1 hk).2]; simp
    have hneg_set : K.filter (fun k ↦ ¬ ε k = 1) = Kneg := by
      ext k; simp only [Finset.mem_filter, Kneg]
      exact and_congr_right fun hk ↦ ⟨fun hne ↦ (hε_pm k hk).resolve_left hne,
        fun hneg ↦ by linarith⟩
    have hneg : ∑ k ∈ K.filter (fun k ↦ ¬ ε k = 1), b n k * (ε k : 𝕜) =
        -∑ k ∈ Kneg, b n k := by
      rw [hneg_set, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.1 hk).2]; simp
    rw [hpos, hneg, sub_eq_add_neg]
  have hpm_bound : ∑ n ∈ N, ‖∑ k ∈ K, b n k * (ε k : 𝕜)‖ ^ q n ≤ 2 ^ Q * C := by
    have hterm (n : ℕ) :
        ‖∑ k ∈ K, b n k * (ε k : 𝕜)‖ ^ q n ≤
          max 1 (2 ^ (Q - 1)) * (‖∑ k ∈ Kpos, b n k‖ ^ q n + ‖∑ k ∈ Kneg, b n k‖ ^ q n) := by
      rw [hε_split n, sub_eq_add_neg]
      simpa only [norm_neg] using
        norm_add_rpow_le_const (∑ k ∈ Kpos, b n k) (-(∑ k ∈ Kneg, b n k))
          (zero_lt_one.trans_le (hq1 n)) (hqQ n)
    have h1Q : 1 ≤ Q := (hq1 0).trans (hqQ 0)
    have hmax_eq : max (1 : ℝ) (2 ^ (Q - 1)) = 2 ^ (Q - 1) :=
      max_eq_right (Real.one_le_rpow (by norm_num) (by linarith))
    have h2 : (2 : ℝ) ^ (Q - 1) * 2 = (2 : ℝ) ^ Q := by
      conv_lhs => rhs; rw [← Real.rpow_one (2 : ℝ)]
      rw [← Real.rpow_add zero_lt_two, sub_add_cancel]
    calc ∑ n ∈ N, ‖∑ k ∈ K, b n k * (ε k : 𝕜)‖ ^ q n
        ≤ ∑ n ∈ N, max 1 (2 ^ (Q - 1)) *
            (‖∑ k ∈ Kpos, b n k‖ ^ q n + ‖∑ k ∈ Kneg, b n k‖ ^ q n) :=
          Finset.sum_le_sum fun n _ ↦ hterm n
      _ = max 1 (2 ^ (Q - 1)) *
            ((∑ n ∈ N, ‖∑ k ∈ Kpos, b n k‖ ^ q n) + ∑ n ∈ N, ‖∑ k ∈ Kneg, b n k‖ ^ q n) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 2 ^ (Q - 1) * (C + C) := by
          rw [hmax_eq]
          exact mul_le_mul_of_nonneg_left (add_le_add (hC N Kpos) (hC N Kneg)) (by positivity)
      _ = 2 ^ Q * C := by
          calc 2 ^ (Q - 1) * (C + C) = (2 ^ (Q - 1) * 2) * C := by ring
            _ = 2 ^ Q * C := by rw [h2]
  exact hε_le.trans hpm_bound

/-- **Finite-cube convexity bound (finite row sum form)**: if `1 ≤ q_n ≤ Q` and
`∑_{n ∈ N} ‖∑_{k ∈ K} b_{n,k}‖^{q_n} ≤ C` uniformly over all finite subsets `N, K ⊆ ℕ`, and each
row of `b` is absolutely summable, then for every sequence `z` with `‖z_k‖ ≤ 1` and every finite
`N`, `∑_{n ∈ N} ‖∑' k, b_{n,k} z_k‖^{q_n} ≤ 4^Q * C`. -/
theorem sum_rpow_sum_mul_le_cube_finset {q : ℕ → ℝ} (hq1 : ∀ n, 1 ≤ q n) {Q : ℝ}
    (hqQ : ∀ n, q n ≤ Q) {b : ℕ → ℕ → 𝕜} (hb : ∀ n, Summable fun k ↦ ‖b n k‖) {C : ℝ}
    (hC : ∀ N K : Finset ℕ, ∑ n ∈ N, ‖∑ k ∈ K, b n k‖ ^ q n ≤ C) (N : Finset ℕ)
    {z : ℕ → 𝕜} (hz : ∀ k, ‖z k‖ ≤ 1) :
    ∑ n ∈ N, ‖∑' k, b n k * z k‖ ^ q n ≤ 4 ^ Q * C := by
  have hsum_bz (n : ℕ) : Summable fun k ↦ b n k * z k :=
    ((hb n).of_norm_bounded fun k ↦ by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hz k))
  have htend :
      Tendsto (fun m : ℕ ↦ ∑ n ∈ N, ‖∑ k ∈ Finset.range m, b n k * z k‖ ^ q n) atTop
        (𝓝 (∑ n ∈ N, ‖∑' k, b n k * z k‖ ^ q n)) := by
    refine tendsto_finsetSum N fun n _ ↦ ?_
    exact ((hsum_bz n).hasSum.tendsto_sum_nat.norm).rpow_const
      (Or.inr (zero_le_one.trans (hq1 n)))
  refine le_of_tendsto htend (Eventually.of_forall fun m ↦ ?_)
  let K : Finset ℕ := Finset.range m
  let u : ℕ → ℝ := fun k ↦ RCLike.re (z k)
  let v : ℕ → ℝ := fun k ↦ RCLike.im (z k)
  have hu : ∀ k ∈ K, |u k| ≤ 1 := fun k _ ↦ (RCLike.abs_re_le_norm (z k)).trans (hz k)
  have hv : ∀ k ∈ K, |v k| ≤ 1 := fun k _ ↦ (RCLike.abs_im_le_norm (z k)).trans (hz k)
  have h_re := sum_rpow_cube_real hq1 hqQ hC N K u hu
  have h_im := sum_rpow_cube_real hq1 hqQ hC N K v hv
  have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by rw [RCLike.norm_I]; split_ifs <;> norm_num
  have hsplit (n : ℕ) :
      ‖∑ k ∈ K, b n k * z k‖ ^ q n ≤
        2 ^ (Q - 1) * (‖∑ k ∈ K, b n k * (u k : 𝕜)‖ ^ q n +
          ‖∑ k ∈ K, b n k * (v k : 𝕜)‖ ^ q n) := by
    have heq : ∑ k ∈ K, b n k * z k =
        (∑ k ∈ K, b n k * (u k : 𝕜)) + RCLike.I * (∑ k ∈ K, b n k * (v k : 𝕜)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hzk : z k = (u k : 𝕜) + (v k : 𝕜) * RCLike.I := (RCLike.re_add_im (z k)).symm
      calc b n k * z k = b n k * ((u k : 𝕜) + (v k : 𝕜) * RCLike.I) := by rw [hzk]
        _ = b n k * (u k : 𝕜) + RCLike.I * (b n k * (v k : 𝕜)) := by ring
    have hnorm : ‖∑ k ∈ K, b n k * z k‖ ≤
        ‖∑ k ∈ K, b n k * (u k : 𝕜)‖ + ‖∑ k ∈ K, b n k * (v k : 𝕜)‖ := by
      rw [heq]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hI
    have hpow := Real.rpow_le_rpow (norm_nonneg _) hnorm (zero_le_one.trans (hq1 n))
    have hhalf_conv := (convexOn_rpow (hq1 n)).2
      (Set.mem_Ici.2 (norm_nonneg (∑ k ∈ K, b n k * (u k : 𝕜))))
      (Set.mem_Ici.2 (norm_nonneg (∑ k ∈ K, b n k * (v k : 𝕜))))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmean : (‖∑ k ∈ K, b n k * (u k : 𝕜)‖ + ‖∑ k ∈ K, b n k * (v k : 𝕜)‖) ^ q n ≤
        (2 : ℝ) ^ (q n - 1) * (‖∑ k ∈ K, b n k * (u k : 𝕜)‖ ^ q n +
          ‖∑ k ∈ K, b n k * (v k : 𝕜)‖ ^ q n) := by
      have hmul_eq :
          (2 : ℝ) ^ (q n) *
            ((1 / 2 : ℝ) * ‖∑ k ∈ K, b n k * (u k : 𝕜)‖ +
              (1 / 2 : ℝ) * ‖∑ k ∈ K, b n k * (v k : 𝕜)‖) ^ q n =
          (‖∑ k ∈ K, b n k * (u k : 𝕜)‖ + ‖∑ k ∈ K, b n k * (v k : 𝕜)‖) ^ q n := by
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
        congr 1; ring
      have hrpow_rel : (2 : ℝ) ^ (q n) * (1 / 2 : ℝ) = (2 : ℝ) ^ (q n - 1) := by
        rw [one_div, ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_add zero_lt_two, sub_eq_add_neg]
      rw [← hmul_eq]
      calc (2 : ℝ) ^ (q n) *
            ((1 / 2 : ℝ) * ‖∑ k ∈ K, b n k * (u k : 𝕜)‖ +
              (1 / 2 : ℝ) * ‖∑ k ∈ K, b n k * (v k : 𝕜)‖) ^ q n
          ≤ (2 : ℝ) ^ (q n) *
              ((1 / 2 : ℝ) * ‖∑ k ∈ K, b n k * (u k : 𝕜)‖ ^ q n +
                (1 / 2 : ℝ) * ‖∑ k ∈ K, b n k * (v k : 𝕜)‖ ^ q n) :=
            mul_le_mul_of_nonneg_left (by simpa [smul_eq_mul] using hhalf_conv) (by positivity)
        _ = ((2 : ℝ) ^ (q n) * (1 / 2 : ℝ)) *
              (‖∑ k ∈ K, b n k * (u k : 𝕜)‖ ^ q n + ‖∑ k ∈ K, b n k * (v k : 𝕜)‖ ^ q n) := by ring
        _ = (2 : ℝ) ^ (q n - 1) *
              (‖∑ k ∈ K, b n k * (u k : 𝕜)‖ ^ q n + ‖∑ k ∈ K, b n k * (v k : 𝕜)‖ ^ q n) := by
            rw [hrpow_rel]
    have h2q : (2 : ℝ) ^ (q n - 1) ≤ (2 : ℝ) ^ (Q - 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (sub_le_sub_right (hqQ n) 1)
    exact hpow.trans (hmean.trans (mul_le_mul_of_nonneg_right h2q (by positivity)))
  have h2Q : (2 : ℝ) ^ (Q - 1) * 2 = (2 : ℝ) ^ Q := by
    conv_lhs => rhs; rw [← Real.rpow_one (2 : ℝ)]
    rw [← Real.rpow_add zero_lt_two, sub_add_cancel]
  have h4Q : (2 : ℝ) ^ Q * (2 : ℝ) ^ Q = (4 : ℝ) ^ Q := by
    rw [← Real.mul_rpow zero_le_two zero_le_two]; norm_num
  calc ∑ n ∈ N, ‖∑ k ∈ K, b n k * z k‖ ^ q n
      ≤ ∑ n ∈ N, 2 ^ (Q - 1) * (‖∑ k ∈ K, b n k * (u k : 𝕜)‖ ^ q n +
          ‖∑ k ∈ K, b n k * (v k : 𝕜)‖ ^ q n) := Finset.sum_le_sum fun n _ ↦ hsplit n
    _ = 2 ^ (Q - 1) * ((∑ n ∈ N, ‖∑ k ∈ K, b n k * (u k : 𝕜)‖ ^ q n) +
          ∑ n ∈ N, ‖∑ k ∈ K, b n k * (v k : 𝕜)‖ ^ q n) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 ^ (Q - 1) * (2 ^ Q * C + 2 ^ Q * C) :=
        mul_le_mul_of_nonneg_left (add_le_add h_re h_im) (by positivity)
    _ = 4 ^ Q * C := by
        calc 2 ^ (Q - 1) * (2 ^ Q * C + 2 ^ Q * C)
            = (2 ^ (Q - 1) * 2) * 2 ^ Q * C := by ring
          _ = (2 ^ Q * 2 ^ Q) * C := by rw [h2Q]
          _ = 4 ^ Q * C := by rw [h4Q]

/-- **Finite-cube convexity bound (infinite sum form)**: if `1 ≤ q_n ≤ Q` and
`∑' n, ‖∑_{k ∈ K} b_{n,k}‖^{q_n} ≤ C` uniformly over all finite `K ⊆ ℕ`, and each row of `b` is
absolutely summable, then for every `z` with `‖z_k‖ ≤ 1`,
`∑' n, ‖∑' k, b_{n,k} z_k‖^{q_n} ≤ 4^Q * C`. -/
theorem tsum_rpow_sum_mul_le_cube {q : ℕ → ℝ} (hq1 : ∀ n, 1 ≤ q n) {Q : ℝ}
    (hqQ : ∀ n, q n ≤ Q) {b : ℕ → ℕ → 𝕜} (hb : ∀ n, Summable fun k ↦ ‖b n k‖) {C : ℝ}
    (hC_sum : ∀ K : Finset ℕ, Summable fun n ↦ ‖∑ k ∈ K, b n k‖ ^ q n)
    (hC : ∀ K : Finset ℕ, ∑' n, ‖∑ k ∈ K, b n k‖ ^ q n ≤ C)
    {z : ℕ → 𝕜} (hz : ∀ k, ‖z k‖ ≤ 1) :
    Summable (fun n ↦ ‖∑' k, b n k * z k‖ ^ q n) ∧
      ∑' n, ‖∑' k, b n k * z k‖ ^ q n ≤ 4 ^ Q * C := by
  have hfin : ∀ N K : Finset ℕ, ∑ n ∈ N, ‖∑ k ∈ K, b n k‖ ^ q n ≤ C := fun N K ↦
    ((hC_sum K).sum_le_tsum N fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _).trans (hC K)
  have hbound : ∀ N : Finset ℕ, ∑ n ∈ N, ‖∑' k, b n k * z k‖ ^ q n ≤ 4 ^ Q * C := fun N ↦
    sum_rpow_sum_mul_le_cube_finset hq1 hqQ hb hfin N hz
  have hsum : Summable fun n ↦ ‖∑' k, b n k * z k‖ ^ q n :=
    summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hbound
  exact ⟨hsum, le_of_tendsto hsum.hasSum.tendsto_sum_nat
    (Eventually.of_forall fun m ↦ hbound (Finset.range m))⟩

end CubeConvexity

/-! ### Section 4: Triangular matrix-domain dual reductions (`U^{(a)}` and `V^{(a)}`) -/

section DomainDualMatrices

variable {𝕜 : Type*}

/-- The lower-triangular matrix `U^{(a)}_{n,k} = a_n S_{n,k}` (`k ≤ n`) and `0` (`k > n`),
reducing `α`-duals of triangular matrix domains `X_T` (with `S = T⁻¹`) to `(X, ℓ₁)`. -/
def domainAlphaMatrix [Zero 𝕜] [Mul 𝕜] (S : ℕ → ℕ → 𝕜) (a : ℕ → 𝕜) (n k : ℕ) : 𝕜 :=
  if k ≤ n then a n * S n k else 0

theorem domainAlphaMatrix_def [Zero 𝕜] [Mul 𝕜] (S : ℕ → ℕ → 𝕜) (a : ℕ → 𝕜) (n k : ℕ) :
    domainAlphaMatrix S a n k = if k ≤ n then a n * S n k else 0 := (rfl)

@[simp]
theorem domainAlphaMatrix_apply_of_le [Zero 𝕜] [Mul 𝕜] (S : ℕ → ℕ → 𝕜) (a : ℕ → 𝕜) {n k : ℕ}
    (h : k ≤ n) : domainAlphaMatrix S a n k = a n * S n k := ite_eq_left h

@[simp]
theorem domainAlphaMatrix_apply_of_gt [Zero 𝕜] [Mul 𝕜] (S : ℕ → ℕ → 𝕜) (a : ℕ → 𝕜) {n k : ℕ}
    (h : n < k) : domainAlphaMatrix S a n k = 0 := ite_eq_right (not_le.2 h)

/-- `domainAlphaMatrix S a` is lower-triangular. -/
theorem isLowerTriangularMatrix_domainAlphaMatrix [Zero 𝕜] [Mul 𝕜] (S : ℕ → ℕ → 𝕜) (a : ℕ → 𝕜) :
    IsLowerTriangularMatrix (domainAlphaMatrix S a) :=
  (isLowerTriangularMatrix_def _).2 fun _ _ h ↦ domainAlphaMatrix_apply_of_gt S a h

/-- The lower-triangular matrix `V^{(a)}_{n,k} = ∑_{m=k}^n a_m S_{m,k}` (`k ≤ n`) and `0`
(`k > n`), reducing `β`- and `γ`-duals of triangular matrix domains `X_T` (with `S = T⁻¹`) to
`(X, c)` and `(X, ℓ_∞)`. -/
def domainBetaMatrix [AddCommMonoid 𝕜] [Mul 𝕜] (S : ℕ → ℕ → 𝕜) (a : ℕ → 𝕜) (n k : ℕ) : 𝕜 :=
  if k ≤ n then ∑ m ∈ Finset.Icc k n, a m * S m k else 0

theorem domainBetaMatrix_def [AddCommMonoid 𝕜] [Mul 𝕜] (S : ℕ → ℕ → 𝕜) (a : ℕ → 𝕜) (n k : ℕ) :
    domainBetaMatrix S a n k = if k ≤ n then ∑ m ∈ Finset.Icc k n, a m * S m k else 0 := (rfl)

@[simp]
theorem domainBetaMatrix_apply_of_le [AddCommMonoid 𝕜] [Mul 𝕜] (S : ℕ → ℕ → 𝕜) (a : ℕ → 𝕜)
    {n k : ℕ} (h : k ≤ n) :
    domainBetaMatrix S a n k = ∑ m ∈ Finset.Icc k n, a m * S m k := ite_eq_left h

@[simp]
theorem domainBetaMatrix_apply_of_gt [AddCommMonoid 𝕜] [Mul 𝕜] (S : ℕ → ℕ → 𝕜) (a : ℕ → 𝕜)
    {n k : ℕ} (h : n < k) : domainBetaMatrix S a n k = 0 := ite_eq_right (not_le.2 h)

/-- `domainBetaMatrix S a` is lower-triangular. -/
theorem isLowerTriangularMatrix_domainBetaMatrix [AddCommMonoid 𝕜] [Mul 𝕜] (S : ℕ → ℕ → 𝕜)
    (a : ℕ → 𝕜) : IsLowerTriangularMatrix (domainBetaMatrix S a) :=
  (isLowerTriangularMatrix_def _).2 fun _ _ h ↦ domainBetaMatrix_apply_of_gt S a h

section MatrixDomainDualEquivs

private lemma matrixTransform_domainAlphaMatrix [CommRing 𝕜] [TopologicalSpace 𝕜] [T2Space 𝕜]
    {S : ℕ → ℕ → 𝕜} (hS : IsLowerTriangularMatrix S) (a y : ℕ → 𝕜) (n : ℕ) :
    matrixTransform (domainAlphaMatrix S a) y n = a n * matrixTransform S y n := by
  rw [(isLowerTriangularMatrix_domainAlphaMatrix S a).matrixTransform_apply,
    hS.matrixTransform_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [domainAlphaMatrix_apply_of_le S a (Nat.le_of_lt_succ (Finset.mem_range.1 hk)), mul_assoc]

private lemma matrixTransform_domainBetaMatrix [CommRing 𝕜] [TopologicalSpace 𝕜] [T2Space 𝕜]
    {S : ℕ → ℕ → 𝕜} (hS : IsLowerTriangularMatrix S) (a y : ℕ → 𝕜) (n : ℕ) :
    matrixTransform (domainBetaMatrix S a) y n =
      ∑ m ∈ Finset.range (n + 1), a m * matrixTransform S y m := by
  rw [(isLowerTriangularMatrix_domainBetaMatrix S a).matrixTransform_apply]
  have h1 :
      ∑ k ∈ Finset.range (n + 1), domainBetaMatrix S a n k * y k =
        ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.Icc k n, a m * S m k * y k :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [domainBetaMatrix_apply_of_le S a (Nat.le_of_lt_succ (Finset.mem_range.1 hk)),
        Finset.sum_mul]
  have h2 :
      ∑ m ∈ Finset.range (n + 1), a m * matrixTransform S y m =
        ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1), a m * S m k * y k :=
    Finset.sum_congr rfl fun m _ ↦ by
      rw [hS.matrixTransform_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, h2]
  have hpad1 :
      ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.Icc k n, a m * S m k * y k =
        ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
          (if k ≤ m then a m * S m k * y k else 0) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext m; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
  have hpad2 :
      ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1), a m * S m k * y k =
        ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          (if k ≤ m then a m * S m k * y k else 0) :=
    Finset.sum_congr rfl fun m hm ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k; simp only [Finset.mem_range, Finset.mem_filter]
      have hmn := Nat.le_of_lt_succ (Finset.mem_range.1 hm)
      omega
  rw [hpad1, hpad2, Finset.sum_comm]

private lemma mem_matrixDomain_triangle_iff [Field 𝕜] [TopologicalSpace 𝕜]
    {T : ℕ → ℕ → 𝕜} (hT : IsTriangleMatrix T) {X : Set (ℕ → 𝕜)} {x : ℕ → 𝕜} :
    x ∈ matrixDomain T X ↔ matrixTransform T x ∈ X := by
  rw [mem_matrixDomain_iff]
  exact and_iff_right (((isTriangleMatrix_def T).1 hT).1.memCSSeq_mul x)

private lemma mem_betaDual_of_isLowerTriangular {𝕜 : Type*} [Semiring 𝕜] [TopologicalSpace 𝕜]
    {U : ℕ → ℕ → 𝕜} (hU : IsLowerTriangularMatrix U) (X : Set (ℕ → 𝕜)) (n : ℕ) :
    U n ∈ betaDual X :=
  mem_betaDual_iff.2 fun x _ ↦ hU.memCSSeq_mul x n

/-- Triangular matrix-domain `α`-dual reduction: for any triangle `T`,
`a ∈ (X_T)^α ↔ U^{(a)} ∈ (X, ℓ₁)`. -/
theorem mem_alphaDual_matrixDomain_iff [NormedField 𝕜]
    {T : ℕ → ℕ → 𝕜} (hT : IsTriangleMatrix T) (X : Set (ℕ → 𝕜)) (a : ℕ → 𝕜) :
    a ∈ alphaDual (matrixDomain T X) ↔
      MemMatrixClass (domainAlphaMatrix (triMatrixInv T) a) X {x | MemL1Seq x} := by
  have hS : IsLowerTriangularMatrix (triMatrixInv T) :=
    ((isTriangleMatrix_def _).1 hT.triMatrixInv_isTriangleMatrix).1
  rw [mem_alphaDual_iff, memMatrixClass_iff]
  refine ⟨fun h ↦ ⟨fun n ↦ mem_betaDual_of_isLowerTriangular
      (isLowerTriangularMatrix_domainAlphaMatrix _ _) X n, fun y hy ↦ ?_⟩, fun ⟨_, h⟩ x hx ↦ ?_⟩
  · have hx : matrixTransform (triMatrixInv T) y ∈ matrixDomain T X := by
      rw [mem_matrixDomain_triangle_iff hT, hT.matrixTransform_triMatrixInv_right]
      exact hy
    change MemL1Seq (matrixTransform (domainAlphaMatrix (triMatrixInv T) a) y)
    have heq : matrixTransform (domainAlphaMatrix (triMatrixInv T) a) y =
        fun n ↦ a n * matrixTransform (triMatrixInv T) y n :=
      funext (matrixTransform_domainAlphaMatrix hS a y)
    rw [heq]
    exact h _ hx
  · have hy : matrixTransform T x ∈ X := (mem_matrixDomain_triangle_iff hT).1 hx
    have hmul :
        (fun n ↦ a n * x n) = matrixTransform (domainAlphaMatrix (triMatrixInv T) a)
          (matrixTransform T x) := by
      ext n
      rw [matrixTransform_domainAlphaMatrix hS, hT.matrixTransform_triMatrixInv_left]
    rw [hmul]
    exact h _ hy

/-- Triangular matrix-domain `β`-dual reduction: for any triangle `T`,
`a ∈ (X_T)^β ↔ V^{(a)} ∈ (X, c)`. -/
theorem mem_betaDual_matrixDomain_iff [Field 𝕜] [TopologicalSpace 𝕜] [T2Space 𝕜]
    {T : ℕ → ℕ → 𝕜} (hT : IsTriangleMatrix T) (X : Set (ℕ → 𝕜)) (a : ℕ → 𝕜) :
    a ∈ betaDual (matrixDomain T X) ↔
      MemMatrixClass (domainBetaMatrix (triMatrixInv T) a) X {x | MemConvergentSeq x} := by
  have hS : IsLowerTriangularMatrix (triMatrixInv T) :=
    ((isTriangleMatrix_def _).1 hT.triMatrixInv_isTriangleMatrix).1
  rw [mem_betaDual_iff, memMatrixClass_iff]
  refine ⟨fun h ↦ ⟨fun n ↦ mem_betaDual_of_isLowerTriangular
      (isLowerTriangularMatrix_domainBetaMatrix _ _) X n, fun y hy ↦ ?_⟩, fun ⟨_, h⟩ x hx ↦ ?_⟩
  · have hx : matrixTransform (triMatrixInv T) y ∈ matrixDomain T X := by
      rw [mem_matrixDomain_triangle_iff hT, hT.matrixTransform_triMatrixInv_right]
      exact hy
    obtain ⟨s, hs⟩ := (memCSSeq_def _).1 (h _ hx)
    exact (memConvergentSeq_def _).2
      ⟨s, hs.congr fun n ↦ (matrixTransform_domainBetaMatrix hS a y n).symm⟩
  · have hy : matrixTransform T x ∈ X := (mem_matrixDomain_triangle_iff hT).1 hx
    obtain ⟨s, hs⟩ := (memConvergentSeq_def _).1 (h _ hy)
    exact (memCSSeq_def _).2 ⟨s, hs.congr fun n ↦ by
      rw [matrixTransform_domainBetaMatrix hS, hT.matrixTransform_triMatrixInv_left]⟩

/-- Triangular matrix-domain `γ`-dual reduction: for any triangle `T`,
`a ∈ (X_T)^γ ↔ V^{(a)} ∈ (X, ℓ_∞)`. -/
theorem mem_gammaDual_matrixDomain_iff [Field 𝕜] [TopologicalSpace 𝕜] [T2Space 𝕜] [Norm 𝕜]
    {T : ℕ → ℕ → 𝕜} (hT : IsTriangleMatrix T) (X : Set (ℕ → 𝕜)) (a : ℕ → 𝕜) :
    a ∈ gammaDual (matrixDomain T X) ↔
      MemMatrixClass (domainBetaMatrix (triMatrixInv T) a) X {x | MemLInftySeq x} := by
  have hS : IsLowerTriangularMatrix (triMatrixInv T) :=
    ((isTriangleMatrix_def _).1 hT.triMatrixInv_isTriangleMatrix).1
  rw [mem_gammaDual_iff, memMatrixClass_iff]
  refine ⟨fun h ↦ ⟨fun n ↦ mem_betaDual_of_isLowerTriangular
      (isLowerTriangularMatrix_domainBetaMatrix _ _) X n, fun y hy ↦ ?_⟩, fun ⟨_, h⟩ x hx ↦ ?_⟩
  · have hx : matrixTransform (triMatrixInv T) y ∈ matrixDomain T X := by
      rw [mem_matrixDomain_triangle_iff hT, hT.matrixTransform_triMatrixInv_right]
      exact hy
    obtain ⟨M, hM⟩ := (memBSSeq_def _).1 (h _ hx)
    exact (memLInftySeq_def _).2 ⟨M, Set.forall_mem_range.2 fun n ↦ by
      rw [matrixTransform_domainBetaMatrix hS]; exact hM ⟨n, rfl⟩⟩
  · have hy : matrixTransform T x ∈ X := (mem_matrixDomain_triangle_iff hT).1 hx
    obtain ⟨M, hM⟩ := (memLInftySeq_def _).1 (h _ hy)
    refine (memBSSeq_def _).2 ⟨M, Set.forall_mem_range.2 fun n ↦ ?_⟩
    have heq : ∑ k ∈ Finset.range (n + 1), a k * x k =
        matrixTransform (domainBetaMatrix (triMatrixInv T) a) (matrixTransform T x) n := by
      rw [matrixTransform_domainBetaMatrix hS, hT.matrixTransform_triMatrixInv_left]
    rw [heq]
    exact hM ⟨n, rfl⟩

end MatrixDomainDualEquivs

end DomainDualMatrices

end PaperLib.SequenceSpace
