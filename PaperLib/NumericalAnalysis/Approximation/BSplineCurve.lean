module

public import PaperLib.NumericalAnalysis.Approximation.BSpline

/-!
# Vector-Valued B-Spline Curves, Virtual Control Points, and Convex Inclusion

This module develops the algebraic and convex-hull geometry of vector-valued Cox–de Boor B-spline
curves in an arbitrary real vector space `E`:

1. **Vector-valued B-spline curves and knot shifting**: `BSpline.curve`, `BSpline.clampedCurve`,
   and `BSpline.clampedUniformCurve`, together with knot-shift identities for `BSpline.basis`,
   `BSpline.clampedBasis`, and `BSpline.clampedUniformKnot`, and left/right endpoint interpolation
   at clamped boundary knots.
2. **Virtual control points (VCPs) and derivative matrices**: recursive $r$-th order virtual
   control points `BSpline.vcp` padded to index range `0, ..., N + r`, explicit factorized
   derivative matrices `BSpline.derivStepMatrix`, `BSpline.derivActiveMatrix` ($M_{d, d-r}$),
   `BSpline.padMatrix` ($C_r$), and `BSpline.derivMatrix` ($B_r = M_{d, d-r} C_r$), together with
   the matrix identity $P^{(r)} = P B_r$ and the active VCP shift law.
3. **Global and local convex-hull inclusion**: `BSpline.vcpCurve` and `BSpline.clampedVcpCurve`,
   proving both global convex set inclusion on $[a, b)$ and $[a, b]$ from active VCPs
   $j = r, \ldots, N$, and local spanwise convex set inclusion on $[\tau_i, \tau_{i+1})$ from
   $j = i - d + r, \ldots, i$ ($i \in \{d, \ldots, N\}$).

## Main declarations

* `BSpline.curve`, `BSpline.clampedCurve`, `BSpline.clampedUniformCurve`
* `BSpline.vcp`, `BSpline.derivStepMatrix`, `BSpline.derivActiveMatrix`, `BSpline.padMatrix`,
  `BSpline.derivMatrix`, `BSpline.vcp_eq_sum_derivMatrix`
* `BSpline.vcpCurve`, `BSpline.clampedVcpCurve`, `BSpline.vcpCurve_mem_of_convex`,
  `BSpline.clampedVcpCurve_mem_of_convex`, `BSpline.vcpCurve_mem_of_convex_local`

## References

* Victor Freire, Xiangru Xu, *Optimal Control for Kinematic Bicycle Model with Continuous-time
  Safety Guarantees: A Sequential Second-order Cone Programming Approach*, arXiv:2204.08980
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace BSpline

/-! ### 1. Knot Shifting and Endpoint Interpolation for Cox–de Boor Bases -/

/-- Shifting a knot sequence by `r` shifts the index of `BSpline.basis` by `r`. -/
theorem basis_shift (k : ℕ → ℝ) (r d i : ℕ) (x : ℝ) :
    basis (fun j ↦ k (j + r)) d i x = basis k d (i + r) x := by
  induction d generalizing i with
  | zero =>
    rw [basis_zero_apply, basis_zero_apply]
    simp [Nat.add_right_comm]
  | succ d ih =>
    rw [basis_succ_apply, basis_succ_apply]
    have h1 : i + d + 1 + r = i + r + d + 1 := by omega
    have h2 : i + d + 2 + r = i + r + d + 2 := by omega
    have h3 : i + 1 + r = i + r + 1 := by omega
    rw [h1, h2, h3, ih i, ih (i + 1), h3]

/-- Shifting `BSpline.clampedUniformKnot N d a b` by `1` lowers both `N` and `d` by `1`. -/
theorem clampedUniformKnot_shift_one {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (a b : ℝ) (j : ℕ) :
    clampedUniformKnot N d a b (j + 1) = clampedUniformKnot (N - 1) (d - 1) a b j := by
  rw [clampedUniformKnot_def, clampedUniformKnot_def]
  have h1 : j + 1 ≤ d ↔ j ≤ d - 1 := by omega
  have h2 : N + 1 ≤ j + 1 ↔ N - 1 + 1 ≤ j := by omega
  simp only [h1, h2]
  split_ifs with ha hb
  · rfl
  · rfl
  · have hs1 : j + 1 - d = j - (d - 1) := by omega
    have hs2 : N - d + 1 = N - 1 - (d - 1) + 1 := by omega
    rw [hs1, hs2]

/-- Shifting `BSpline.clampedUniformKnot N d a b` by `r ≤ d ≤ N` lowers both `N` and `d` by `r`. -/
theorem clampedUniformKnot_shift {N d r : ℕ} (hrd : r ≤ d) (hdN : d ≤ N) (a b : ℝ) (j : ℕ) :
    clampedUniformKnot N d a b (j + r) = clampedUniformKnot (N - r) (d - r) a b j := by
  induction r generalizing j with
  | zero => simp
  | succ r ih =>
    rw [show j + (r + 1) = (j + 1) + r by omega, ih (by omega),
      clampedUniformKnot_shift_one (by omega) (by omega),
      show N - r - 1 = N - (r + 1) by omega, show d - r - 1 = d - (r + 1) by omega]

/-- Strict monotonicity of `BSpline.clampedUniformKnot` across active knot spans `d ≤ j ≤ N`. -/
theorem clampedUniformKnot_lt_succ {N d : ℕ} {a b : ℝ} (hab : a < b)
    {j : ℕ} (hj1 : d ≤ j) (hj2 : j ≤ N) :
    clampedUniformKnot N d a b j < clampedUniformKnot N d a b (j + 1) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hden : (0 : ℝ) < ((N - d + 1 : ℕ) : ℝ) := by positivity
  rw [clampedUniformKnot_def, clampedUniformKnot_def]
  split_ifs with h1 h2 h3 h4 h5 h6
  · omega
  · exact hab
  · have hpos : 0 < ((j + 1 - d : ℕ) : ℝ) / ((N - d + 1 : ℕ) : ℝ) * (b - a) := by
      have hnum : (0 : ℝ) < ((j + 1 - d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j + 1 - d)
      positivity
    linarith
  · omega
  · omega
  · omega
  · omega
  · have hnum : ((j - d : ℕ) : ℝ) < ((N - d + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : j - d < N - d + 1)
    have hlt : ((j - d : ℕ) : ℝ) / ((N - d + 1 : ℕ) : ℝ) * (b - a) < 1 * (b - a) :=
      mul_lt_mul_of_pos_right ((div_lt_one hden).mpr hnum) hba
    linarith
  · have hnum : ((j - d : ℕ) : ℝ) < ((j + 1 - d : ℕ) : ℝ) := by
      exact_mod_cast (by omega : j - d < j + 1 - d)
    have hlt : ((j - d : ℕ) : ℝ) / ((N - d + 1 : ℕ) : ℝ) * (b - a) <
        ((j + 1 - d : ℕ) : ℝ) / ((N - d + 1 : ℕ) : ℝ) * (b - a) :=
      mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hnum hden) hba
    linarith

/-- Left-endpoint Kronecker delta identity for Cox–de Boor bases on left-clamped monotone knots:
when `k 0 = ... = k d = a < k (d + 1)`, `basis k d i a = if i = 0 then 1 else 0`. -/
theorem basis_clamped_left {k : ℕ → ℝ} (hk : Monotone k) {d : ℕ} {a : ℝ}
    (hleft : ∀ j ≤ d, k j = a) (hgt : a < k (d + 1)) (i : ℕ) :
    basis k d i a = if i = 0 then 1 else 0 := by
  induction d generalizing k i with
  | zero =>
    rw [basis_zero_apply]
    rcases eq_or_ne i 0 with rfl | hi
    · rw [hleft 0 le_rfl]
      simp [hgt]
    · have hge : k 1 ≤ k i := hk (Nat.pos_of_ne_zero hi)
      have hnot : ¬ k i ≤ a := not_le_of_gt (hgt.trans_le hge)
      simp [hi, hnot]
  | succ d ih =>
    let k' : ℕ → ℝ := fun j ↦ k (j + 1)
    have hk' : Monotone k' := fun u v huv ↦ hk (Nat.add_le_add_right huv 1)
    have hleft' : ∀ j ≤ d, k' j = a := fun j hj ↦ hleft (j + 1) (by omega)
    have hgt' : a < k' (d + 1) := by simpa [k'] using hgt
    have hshift : ∀ m, basis k d (m + 1) a = basis k' d m a := fun m ↦ (basis_shift k 1 d m a).symm
    rw [basis_succ_apply]
    rcases eq_or_ne i 0 with rfl | hi
    · have h0 : k (0 + d + 1) = k 0 := by
        rw [Nat.zero_add, hleft (d + 1) le_rfl, hleft 0 (Nat.zero_le _)]
      have hgt2 : a < k (0 + d + 2) := by simpa [Nat.zero_add] using hgt
      have hne : k (0 + d + 2) ≠ k 1 := by
        rw [hleft 1 (by omega)]; exact ne_of_gt hgt2
      have h1 : basis k d 1 a = 1 := by simpa [hshift 0] using ih hk' hleft' hgt' 0
      rw [ite_eq_left h0, zero_add, ite_eq_right hne, hleft 1 (by omega), h1, mul_one,
        div_self (sub_ne_zero.mpr (ne_of_gt hgt2))]
      simp
    · rcases eq_or_ne i 1 with rfl | hi1
      · have hzero1 : a - k 1 = 0 := by rw [hleft 1 (by omega), sub_self]
        have h2 : basis k d 2 a = 0 := by simpa [hshift 1] using ih hk' hleft' hgt' 1
        simp [hzero1, h2]
      · have hi_sub : i = (i - 1) + 1 := by omega
        have hb1 : basis k d i a = 0 := by
          rw [hi_sub, hshift (i - 1), ih hk' hleft' hgt' (i - 1)]
          simp [show i - 1 ≠ 0 by omega]
        have hb2 : basis k d (i + 1) a = 0 := by
          rw [hshift i, ih hk' hleft' hgt' i]
          simp [hi]
        simp [hb1, hb2, hi]

/-- Left-endpoint Kronecker delta identity for `BSpline.clampedBasis` on clamped monotone knots. -/
theorem clampedBasis_left {k : ℕ → ℝ} (hk : Monotone k) {d N : ℕ} {a : ℝ}
    (hdN : d ≤ N) (hleft : ∀ j ≤ d, k j = a) (hgt : a < k (d + 1)) (i : ℕ) :
    clampedBasis k d N i a = if i = 0 then 1 else 0 := by
  have halt : a < k (N + 1) := hgt.trans_le (hk (by omega))
  rw [clampedBasis_eq_basis_of_lt k d N i halt]
  exact basis_clamped_left hk hleft hgt i

/-- Shifting `BSpline.clampedBasis` on clamped uniform knots by `1`. -/
theorem clampedBasis_clampedUniform_shift_one {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    (a b : ℝ) (i : ℕ) (x : ℝ) :
    clampedBasis (clampedUniformKnot (N - 1) (d - 1) a b) (d - 1) (N - 1) i x =
      clampedBasis (clampedUniformKnot N d a b) (d - 1) N (i + 1) x := by
  rw [clampedBasis_def, clampedBasis_def]
  have h1 : clampedUniformKnot (N - 1) (d - 1) a b (N - 1 + 1) = b :=
    clampedUniformKnot_of_ge (by omega) a b le_rfl
  have h2 : clampedUniformKnot (N - 1) (d - 1) a b (d - 1) = a :=
    clampedUniformKnot_of_le (N - 1) (d - 1) a b le_rfl
  have h3 : clampedUniformKnot N d a b (N + 1) = b :=
    clampedUniformKnot_of_ge hdN a b le_rfl
  have h4 : clampedUniformKnot N d a b (d - 1) = a :=
    clampedUniformKnot_of_le N d a b (by omega)
  rw [h1, h2, h3, h4]
  by_cases hxb : x = b ∧ a < b
  · rw [ite_eq_left hxb, ite_eq_left hxb]
    have hi : i = N - 1 ↔ i + 1 = N := by omega
    simp [hi]
  · rw [ite_eq_right hxb, ite_eq_right hxb]
    have hfun : clampedUniformKnot (N - 1) (d - 1) a b =
        fun j ↦ clampedUniformKnot N d a b (j + 1) :=
      funext fun j ↦ (clampedUniformKnot_shift_one hd hdN a b j).symm
    rw [hfun, basis_shift]

/-! ### 2. Vector-Valued B-Spline Curves, Virtual Control Points, and Derivative Matrices -/

section VectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Vector-valued Cox–de Boor B-spline curve `∑ i : Fin (N + 1), basis k d i t • p i`. -/
noncomputable def curve (k : ℕ → ℝ) (d N : ℕ) (p : Fin (N + 1) → E) (t : ℝ) : E :=
  ∑ i : Fin (N + 1), basis k d i.val t • p i

/-- Definitional formula for `BSpline.curve`. -/
theorem curve_def (k : ℕ → ℝ) (d N : ℕ) (p : Fin (N + 1) → E) :
    curve k d N p = fun t ↦ ∑ i : Fin (N + 1), basis k d i.val t • p i := by rfl

/-- Pointwise evaluation of `BSpline.curve`. -/
@[simp, grind =]
theorem curve_apply (k : ℕ → ℝ) (d N : ℕ) (p : Fin (N + 1) → E) (t : ℝ) :
    curve k d N p t = ∑ i : Fin (N + 1), basis k d i.val t • p i := by rfl

/-- Clamped vector-valued B-spline curve `∑ i : Fin (N + 1), clampedBasis k d N i t • p i`,
extending `BSpline.curve` continuously to the right endpoint `k (N + 1)`. -/
noncomputable def clampedCurve (k : ℕ → ℝ) (d N : ℕ) (p : Fin (N + 1) → E) (t : ℝ) : E :=
  ∑ i : Fin (N + 1), clampedBasis k d N i.val t • p i

/-- Definitional formula for `BSpline.clampedCurve`. -/
theorem clampedCurve_def (k : ℕ → ℝ) (d N : ℕ) (p : Fin (N + 1) → E) :
    clampedCurve k d N p = fun t ↦ ∑ i : Fin (N + 1), clampedBasis k d N i.val t • p i := by rfl

/-- Pointwise evaluation of `BSpline.clampedCurve`. -/
@[simp, grind =]
theorem clampedCurve_apply (k : ℕ → ℝ) (d N : ℕ) (p : Fin (N + 1) → E) (t : ℝ) :
    clampedCurve k d N p t = ∑ i : Fin (N + 1), clampedBasis k d N i.val t • p i := by rfl

/-- Clamped uniform vector-valued B-spline curve of degree `d` on `[a, b]` with `N + 1` control
points `p : Fin (N + 1) → E`. -/
noncomputable def clampedUniformCurve (d N : ℕ) (a b : ℝ) (p : Fin (N + 1) → E) (t : ℝ) : E :=
  clampedCurve (clampedUniformKnot N d a b) d N p t

/-- Definitional formula for `BSpline.clampedUniformCurve`. -/
theorem clampedUniformCurve_def (d N : ℕ) (a b : ℝ) (p : Fin (N + 1) → E) :
    clampedUniformCurve d N a b p = clampedCurve (clampedUniformKnot N d a b) d N p := by rfl

/-- Pointwise evaluation of `BSpline.clampedUniformCurve`. -/
@[simp, grind =]
theorem clampedUniformCurve_apply (d N : ℕ) (a b : ℝ) (p : Fin (N + 1) → E) (t : ℝ) :
    clampedUniformCurve d N a b p t =
      ∑ i : Fin (N + 1), clampedBasis (clampedUniformKnot N d a b) d N i.val t • p i := by rfl

/-- On `t < k (N + 1)`, `BSpline.clampedCurve` agrees with `BSpline.curve`. -/
theorem clampedCurve_eq_curve_of_lt (k : ℕ → ℝ) (d N : ℕ) (p : Fin (N + 1) → E) {t : ℝ}
    (ht : t < k (N + 1)) : clampedCurve k d N p t = curve k d N p t := by
  rw [clampedCurve_apply, curve_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [clampedBasis_eq_basis_of_lt k d N i.val ht]

/-- Left-endpoint interpolation: `BSpline.clampedCurve` equals `p 0` at `a`. -/
theorem clampedCurve_left {k : ℕ → ℝ} (hk : Monotone k) {d N : ℕ} {a : ℝ}
    (hdN : d ≤ N) (hleft : ∀ j ≤ d, k j = a) (hgt : a < k (d + 1)) (p : Fin (N + 1) → E) :
    clampedCurve k d N p a = p 0 := by
  rw [clampedCurve_apply, Finset.sum_eq_single (0 : Fin (N + 1))]
  · rw [Fin.val_zero, clampedBasis_left hk hdN hleft hgt 0, ite_eq_left rfl, one_smul]
  · intro i _ hi
    have hne : i.val ≠ 0 := by intro h; exact hi (Fin.ext h)
    rw [clampedBasis_left hk hdN hleft hgt i.val, ite_eq_right hne, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Right-endpoint interpolation: `BSpline.clampedCurve` equals `p (Fin.last N)` at `k (N + 1)`. -/
theorem clampedCurve_right {k : ℕ → ℝ} {d N : ℕ} (hk_lt : k d < k (N + 1))
    (p : Fin (N + 1) → E) : clampedCurve k d N p (k (N + 1)) = p (Fin.last N) := by
  rw [clampedCurve_apply, Finset.sum_eq_single (Fin.last N)]
  · rw [clampedBasis_right hk_lt, Fin.val_last, ite_eq_left rfl, one_smul]
  · intro i _ hi
    have hne : i.val ≠ N := by intro h; exact hi (Fin.ext h)
    rw [clampedBasis_right hk_lt, ite_eq_right hne, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Left-endpoint interpolation for `BSpline.clampedUniformCurve`: `s(a) = p 0`. -/
theorem clampedUniformCurve_left {d N : ℕ} (hdN : d ≤ N) {a b : ℝ} (hab : a < b)
    (p : Fin (N + 1) → E) : clampedUniformCurve d N a b p a = p 0 := by
  rw [clampedUniformCurve_def]
  have hgt : a < clampedUniformKnot N d a b (d + 1) := by
    have h := clampedUniformKnot_lt_succ (N := N) (d := d) hab le_rfl hdN
    rwa [clampedUniformKnot_of_le N d a b le_rfl] at h
  exact clampedCurve_left (monotone_clampedUniformKnot N d hab.le) hdN
    (fun j hj ↦ clampedUniformKnot_of_le N d a b hj) hgt p

/-- Right-endpoint interpolation for `BSpline.clampedUniformCurve`: `s(b) = p (Fin.last N)`. -/
theorem clampedUniformCurve_right {d N : ℕ} (hdN : d ≤ N) {a b : ℝ} (hab : a < b)
    (p : Fin (N + 1) → E) : clampedUniformCurve d N a b p b = p (Fin.last N) := by
  rw [clampedUniformCurve_def]
  have hkd : clampedUniformKnot N d a b d = a := clampedUniformKnot_of_le N d a b le_rfl
  have hkN : clampedUniformKnot N d a b (N + 1) = b := clampedUniformKnot_of_ge hdN a b le_rfl
  simpa [hkN] using clampedCurve_right (k := clampedUniformKnot N d a b) (d := d) (N := N)
    (by rw [hkd, hkN]; exact hab) p

/-- Recursive $r$-th order virtual control points (VCPs) $p_j^{(r)}$ (`j = 0, ..., N + r`) of a
degree-`d` B-spline with control points `p : Fin (N + 1) → E` over knot sequence `k`.
Active VCPs sit at `r ≤ j ≤ N`, with zero padding outside `[r, N]`. -/
noncomputable def vcp (k : ℕ → ℝ) (d N : ℕ) (p : Fin (N + 1) → E) :
    ∀ r : ℕ, Fin (N + r + 1) → E
  | 0, j => p j
  | r + 1, j =>
      if h : r + 1 ≤ j.val ∧ j.val ≤ N then
        (((d - r : ℕ) : ℝ) / (k (j.val + d - r) - k j.val)) •
          (vcp k d N p r ⟨j.val, by omega⟩ - vcp k d N p r ⟨j.val - 1, by omega⟩)
      else 0

/-- Evaluation of `BSpline.vcp` at derivative order `0`. -/
@[simp, grind =]
theorem vcp_zero (k : ℕ → ℝ) (d N : ℕ) (p : Fin (N + 1) → E) (j : Fin (N + 1)) :
    vcp k d N p 0 j = p j := by rfl

/-- Evaluation of `BSpline.vcp` at derivative order `r + 1` on an active index `r + 1 ≤ j ≤ N`. -/
theorem vcp_succ_of_mem (k : ℕ → ℝ) (d N : ℕ) (p : Fin (N + 1) → E) (r : ℕ)
    {j : Fin (N + (r + 1) + 1)} (hlo : r + 1 ≤ j.val) (hhi : j.val ≤ N) :
    vcp k d N p (r + 1) j =
      (((d - r : ℕ) : ℝ) / (k (j.val + d - r) - k j.val)) •
        (vcp k d N p r ⟨j.val, by omega⟩ - vcp k d N p r ⟨j.val - 1, by omega⟩) := by
  simp [vcp, hlo, hhi]

/-- Vanishing of `BSpline.vcp` outside the active range `r ≤ j ≤ N` for `r ≥ 1`. -/
theorem vcp_succ_of_not_mem (k : ℕ → ℝ) (d N : ℕ) (p : Fin (N + 1) → E) (r : ℕ)
    {j : Fin (N + (r + 1) + 1)} (h : ¬ (r + 1 ≤ j.val ∧ j.val ≤ N)) :
    vcp k d N p (r + 1) j = 0 := by
  dsimp only [vcp]
  rw [dite_eq_right_of_eq_false (eq_false h)]

/-- Active $1$st-order VCP vector `i ↦ p_{i+1}^{(1)}` indexed by `Fin N`. -/
noncomputable def activeVcp1 (k : ℕ → ℝ) (d N : ℕ) (p : Fin (N + 1) → E) (i : Fin N) : E :=
  vcp k d N p 1 ⟨i.val + 1, by omega⟩

/-- Definitional formula for `BSpline.activeVcp1`. -/
theorem activeVcp1_def (k : ℕ → ℝ) (d N : ℕ) (p : Fin (N + 1) → E) :
    activeVcp1 k d N p = fun i ↦ vcp k d N p 1 ⟨i.val + 1, by omega⟩ := by rfl

/-- Explicit difference formula for `BSpline.activeVcp1`. -/
theorem activeVcp1_apply (k : ℕ → ℝ) (d N : ℕ) (p : Fin (N + 1) → E) (i : Fin N) :
    activeVcp1 k d N p i =
      ((d : ℝ) / (k (i.val + 1 + d) - k (i.val + 1))) •
        (p ⟨i.val + 1, by omega⟩ - p ⟨i.val, by omega⟩) := by
  have hi : i.val < N := i.isLt
  rw [activeVcp1_def]
  dsimp only
  rw [vcp_succ_of_mem k d N p 0 (by dsimp; omega) (by dsimp; omega)]
  simp

/-- Active $r$-th order VCP vector `i ↦ p_{i+r}^{(r)}` indexed by `Fin (N + 1 - r)`. -/
noncomputable def activeVcp (k : ℕ → ℝ) (d N : ℕ) (p : Fin (N + 1) → E) (r : ℕ)
    (i : Fin (N + 1 - r)) : E :=
  vcp k d N p r ⟨i.val + r, by omega⟩

/-- Definitional formula for `BSpline.activeVcp`. -/
theorem activeVcp_def (k : ℕ → ℝ) (d N : ℕ) (p : Fin (N + 1) → E) (r : ℕ) :
    activeVcp k d N p r = fun i ↦ vcp k d N p r ⟨i.val + r, by omega⟩ := by rfl

/-- Pointwise evaluation of `BSpline.activeVcp`. -/
@[simp, grind =]
theorem activeVcp_apply (k : ℕ → ℝ) (d N : ℕ) (p : Fin (N + 1) → E) (r : ℕ)
    (i : Fin (N + 1 - r)) : activeVcp k d N p r i = vcp k d N p r ⟨i.val + r, by omega⟩ := by rfl

/-- Shift invariance of `BSpline.vcp`: computing $r$-th order VCPs of `activeVcp1` on the
`1`-shifted knot sequence yields the `(r + 1)`-st order VCPs of `p`. -/
theorem vcp_activeVcp1_shift (k : ℕ → ℝ) {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (p : Fin (N + 1) → E) (r : ℕ) (i : Fin (N - 1 + r + 1)) :
    vcp (fun j ↦ k (j + 1)) (d - 1) (N - 1) (fun m : Fin (N - 1 + 1) ↦
        activeVcp1 k d N p ⟨m.val, by omega⟩) r i =
      vcp k d N p (r + 1) ⟨i.val + 1, by omega⟩ := by
  induction r with
  | zero =>
    simp [activeVcp1_def]
  | succ r ih =>
    by_cases h : r + 1 ≤ i.val ∧ i.val ≤ N - 1
    · have h' : r + 2 ≤ i.val + 1 ∧ i.val + 1 ≤ N := by omega
      rw [vcp_succ_of_mem _ _ _ _ r h.1 h.2, vcp_succ_of_mem _ _ _ _ (r + 1) h'.1 h'.2]
      have hnum : d - 1 - r = d - (r + 1) := by omega
      have hknot : i.val + (d - 1) - r + 1 = i.val + 1 + d - (r + 1) := by omega
      have hih1 := ih ⟨i.val, by omega⟩
      have hih2 := ih ⟨i.val - 1, by omega⟩
      rw [hnum, hknot, hih1, hih2]
      congr 2
      exact congrArg (vcp k d N p (r + 1)) (Fin.ext (by dsimp; omega))
    · have h' : ¬ (r + 2 ≤ i.val + 1 ∧ i.val + 1 ≤ N) := by omega
      rw [vcp_succ_of_not_mem _ _ _ _ r h, vcp_succ_of_not_mem _ _ _ _ (r + 1) h']

/-- One-step finite-difference matrix mapping `N + 1` control points to `N` active first-order
VCPs. -/
noncomputable def derivStepMatrix (k : ℕ → ℝ) (d N : ℕ) : Matrix (Fin (N + 1)) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    let c : ℝ := (d : ℝ) / (k (j.val + 1 + d) - k (j.val + 1))
    if i.val = j.val + 1 then c else if i.val = j.val then -c else 0

/-- Active derivative matrix $M_{d, d-r} \in \mathbb{R}^{(N+1) \times (N+1-r)}$ mapping control
points to the active $r$-th order VCPs `j = r, ..., N`. -/
noncomputable def derivActiveMatrix (k : ℕ → ℝ) (d N : ℕ) :
    ∀ r : ℕ, Matrix (Fin (N + 1)) (Fin (N + 1 - r)) ℝ
  | 0 => 1
  | r + 1 =>
      if h : r + 1 ≤ N then
        ((derivActiveMatrix k d N r).submatrix id (Fin.cast (by omega : N - r + 1 = N + 1 - r)) *
          derivStepMatrix (fun m ↦ k (m + r)) (d - r) (N - r)).submatrix
          id (Fin.cast (by omega : N + 1 - (r + 1) = N - r))
      else 0

/-- Zero-padding matrix $C_r \in \mathbb{R}^{(N+1-r) \times (N+r+1)}$ placing active VCPs at columns
`r, ..., N` and zeros elsewhere. -/
def padMatrix (N r : ℕ) : Matrix (Fin (N + 1 - r)) (Fin (N + r + 1)) ℝ :=
  Matrix.of fun i j ↦ if j.val = i.val + r then 1 else 0

/-- Full $r$-th order VCP transformation matrix $B_r = M_{d, d-r} C_r \in
\mathbb{R}^{(N+1) \times (N+r+1)}$. -/
noncomputable def derivMatrix (k : ℕ → ℝ) (d N r : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + r + 1)) ℝ :=
  derivActiveMatrix k d N r * padMatrix N r

/-- Definitional formula for `BSpline.derivMatrix`. -/
theorem derivMatrix_def (k : ℕ → ℝ) (d N r : ℕ) :
    derivMatrix k d N r = derivActiveMatrix k d N r * padMatrix N r := by rfl

private theorem sum_derivStepMatrix_smul (k : ℕ → ℝ) (d N : ℕ) (q : Fin (N + 1) → E) (j : Fin N) :
    ∑ i : Fin (N + 1), derivStepMatrix k d N i j • q i =
      ((d : ℝ) / (k (j.val + 1 + d) - k (j.val + 1))) •
        (q ⟨j.val + 1, by omega⟩ - q ⟨j.val, by omega⟩) := by
  let j0 : Fin (N + 1) := ⟨j.val, by omega⟩
  let j1 : Fin (N + 1) := ⟨j.val + 1, by omega⟩
  have hne : j1 ≠ j0 := by intro h; have := congrArg Fin.val h; dsimp [j0, j1] at this; omega
  have hsub : ∀ i : Fin (N + 1), i ∉ ({j1, j0} : Finset (Fin (N + 1))) →
      derivStepMatrix k d N i j • q i = 0 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have h1 : i.val ≠ j.val + 1 := fun h ↦ hi.1 (Fin.ext h)
    have h2 : i.val ≠ j.val := fun h ↦ hi.2 (Fin.ext h)
    simp [derivStepMatrix, h1, h2]
  rw [← Finset.sum_subset (Finset.subset_univ ({j1, j0} : Finset (Fin (N + 1))))
    (fun i _ hi ↦ hsub i hi), Finset.sum_pair hne]
  have h1 : derivStepMatrix k d N j1 j = (d : ℝ) / (k (j.val + 1 + d) - k (j.val + 1)) := by
    simp [derivStepMatrix, j1]
  have h0 : derivStepMatrix k d N j0 j = -((d : ℝ) / (k (j.val + 1 + d) - k (j.val + 1))) := by
    simp [derivStepMatrix, j0]
  rw [h1, h0, neg_smul, ← sub_eq_add_neg, ← smul_sub]

/-- Active VCP matrix representation: the columns of `derivActiveMatrix` compute `BSpline.activeVcp`
for `r ≤ d` and `r ≤ N`. -/
theorem activeVcp_eq_sum_derivActiveMatrix (k : ℕ → ℝ) (d N : ℕ) (p : Fin (N + 1) → E)
    {r : ℕ} (hrd : r ≤ d) (hrN : r ≤ N) (j : Fin (N + 1 - r)) :
    activeVcp k d N p r j = ∑ i : Fin (N + 1), derivActiveMatrix k d N r i j • p i := by
  induction r with
  | zero =>
    simp [activeVcp_apply, derivActiveMatrix, Matrix.one_apply]
  | succ r ih =>
    have hcond : r + 1 ≤ N := hrN
    have hstep : derivActiveMatrix k d N (r + 1) =
        ((derivActiveMatrix k d N r).submatrix id (Fin.cast (by omega : N - r + 1 = N + 1 - r)) *
          derivStepMatrix (fun m ↦ k (m + r)) (d - r) (N - r)).submatrix
          id (Fin.cast (by omega : N + 1 - (r + 1) = N - r)) := by
      dsimp only [derivActiveMatrix]
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
    rw [hstep]
    let j' : Fin (N - r) := Fin.cast (by omega : N + 1 - (r + 1) = N - r) j
    have hsum :
        ∑ i : Fin (N + 1),
            (((derivActiveMatrix k d N r).submatrix id
                (Fin.cast (by omega : N - r + 1 = N + 1 - r)) *
              derivStepMatrix (fun m ↦ k (m + r)) (d - r) (N - r)).submatrix
              id (Fin.cast (by omega : N + 1 - (r + 1) = N - r))) i j • p i =
        ∑ m : Fin (N - r + 1),
          derivStepMatrix (fun t ↦ k (t + r)) (d - r) (N - r) m j' •
            (∑ i : Fin (N + 1),
              derivActiveMatrix k d N r i
                (Fin.cast (by omega : N - r + 1 = N + 1 - r) m) • p i) := by
      have hterm : ∀ i : Fin (N + 1),
          (((derivActiveMatrix k d N r).submatrix id
                (Fin.cast (by omega : N - r + 1 = N + 1 - r)) *
              derivStepMatrix (fun m ↦ k (m + r)) (d - r) (N - r)).submatrix
              id (Fin.cast (by omega : N + 1 - (r + 1) = N - r))) i j • p i =
          ∑ m : Fin (N - r + 1),
            (derivActiveMatrix k d N r i (Fin.cast (by omega : N - r + 1 = N + 1 - r) m) *
              derivStepMatrix (fun t ↦ k (t + r)) (d - r) (N - r) m j') • p i := fun i ↦ by
        rw [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Finset.sum_smul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rfl
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, mul_comm]
    rw [hsum]
    have hih : ∀ m : Fin (N - r + 1),
        ∑ i : Fin (N + 1),
            derivActiveMatrix k d N r i (Fin.cast (by omega : N - r + 1 = N + 1 - r) m) • p i =
          activeVcp k d N p r (Fin.cast (by omega : N - r + 1 = N + 1 - r) m) :=
      fun m ↦ (ih (by omega) (by omega) (Fin.cast (by omega : N - r + 1 = N + 1 - r) m)).symm
    simp_rw [hih]
    have hj_lt : j.val < N + 1 - (r + 1) := j.isLt
    rw [sum_derivStepMatrix_smul, activeVcp_apply,
      vcp_succ_of_mem k d N p r (by dsimp; omega) (by dsimp; omega)]
    have hj'val : j'.val = j.val := rfl
    have hidx1 : j'.val + 1 + (d - r) + r = j.val + (r + 1) + d - r := by omega
    have hidx2 : j'.val + 1 + r = j.val + (r + 1) := by omega
    rw [hidx1, hidx2]
    congr 1
    simp only [activeVcp_apply, Fin.cast_mk]
    exact congrArg₂ (· - ·) (congrArg (vcp k d N p r) (Fin.ext (by dsimp; omega)))
      (congrArg (vcp k d N p r) (Fin.ext (by dsimp; omega)))

/-- **VCP matrix identity** ($P^{(r)} = P B_r$): for every `r ≤ d`, `r ≤ N`, and every column index
`j : Fin (N + r + 1)`, the $r$-th order virtual control point `BSpline.vcp k d N p r j` equals
`∑ i : Fin (N + 1), BSpline.derivMatrix k d N r i j • p i`. -/
theorem vcp_eq_sum_derivMatrix (k : ℕ → ℝ) (d N : ℕ) (p : Fin (N + 1) → E)
    {r : ℕ} (hrd : r ≤ d) (hrN : r ≤ N) (j : Fin (N + r + 1)) :
    vcp k d N p r j = ∑ i : Fin (N + 1), derivMatrix k d N r i j • p i := by
  rw [derivMatrix_def]
  by_cases h : r ≤ j.val ∧ j.val ≤ N
  · let m : Fin (N + 1 - r) := ⟨j.val - r, by omega⟩
    have hcol : ∀ i : Fin (N + 1),
        (derivActiveMatrix k d N r * padMatrix N r) i j = derivActiveMatrix k d N r i m := by
      intro i
      rw [Matrix.mul_apply, Finset.sum_eq_single m]
      · have heq : j.val = m.val + r := by dsimp [m]; omega
        rw [padMatrix, Matrix.of_apply, ite_eq_left heq, mul_one]
      · intro l _ hl
        have hne : j.val ≠ l.val + r := by
          intro heq; apply hl; exact Fin.ext (by dsimp [m]; omega)
        rw [padMatrix, Matrix.of_apply, ite_eq_right hne, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    simp_rw [hcol]
    rw [← activeVcp_eq_sum_derivActiveMatrix k d N p hrd hrN m, activeVcp_apply]
    exact congrArg (vcp k d N p r) (Fin.ext (by dsimp [m]; omega))
  · have hzero : ∀ i : Fin (N + 1), (derivActiveMatrix k d N r * padMatrix N r) i j = 0 := by
      intro i
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hne : j.val ≠ l.val + r := by have := l.isLt; omega
      rw [padMatrix, Matrix.of_apply, ite_eq_right hne, mul_zero]
    simp_rw [hzero, zero_smul, Finset.sum_const_zero]
    cases r with
    | zero => exfalso; exact h ⟨Nat.zero_le _, by have := j.isLt; omega⟩
    | succ r => exact vcp_succ_of_not_mem k d N p r h

/-! ### 3. Global and Local Convex-Hull Inclusion for VCP Curves -/

/-- The $r$-th order VCP curve `∑ j : Fin (N + r + 1), basis k (d - r) j t • vcp k d N p r j`,
pairing the degree-`(d - r)` Cox–de Boor basis with the $r$-th order virtual control points
`BSpline.vcp k d N p r`. -/
noncomputable def vcpCurve (k : ℕ → ℝ) (d N : ℕ) (p : Fin (N + 1) → E) (r : ℕ) (t : ℝ) : E :=
  ∑ j : Fin (N + r + 1), basis k (d - r) j.val t • vcp k d N p r j

/-- Definitional formula for `BSpline.vcpCurve`. -/
theorem vcpCurve_def (k : ℕ → ℝ) (d N : ℕ) (p : Fin (N + 1) → E) (r : ℕ) :
    vcpCurve k d N p r =
      fun t ↦ ∑ j : Fin (N + r + 1), basis k (d - r) j.val t • vcp k d N p r j := by rfl

/-- Pointwise evaluation of `BSpline.vcpCurve`. -/
@[simp, grind =]
theorem vcpCurve_apply (k : ℕ → ℝ) (d N : ℕ) (p : Fin (N + 1) → E) (r : ℕ) (t : ℝ) :
    vcpCurve k d N p r t =
      ∑ j : Fin (N + r + 1), basis k (d - r) j.val t • vcp k d N p r j := by rfl

/-- Clamped active $r$-th order VCP curve on `[k d, k (N + 1)]`, agreeing with `BSpline.vcpCurve`
on `[k d, k (N + 1))` and interpolating the final active VCP `p_N^{(r)}` at `k (N + 1)`. -/
noncomputable def clampedVcpCurve (k : ℕ → ℝ) (d N : ℕ) (p : Fin (N + 1) → E) (r : ℕ) (t : ℝ) : E :=
  clampedCurve (fun m ↦ k (m + r)) (d - r) (N - r)
    (fun j : Fin (N - r + 1) ↦ vcp k d N p r ⟨j.val + r, by omega⟩) t

/-- Definitional formula for `BSpline.clampedVcpCurve`. -/
theorem clampedVcpCurve_def (k : ℕ → ℝ) (d N : ℕ) (p : Fin (N + 1) → E) (r : ℕ) :
    clampedVcpCurve k d N p r =
      clampedCurve (fun m ↦ k (m + r)) (d - r) (N - r)
        (fun j : Fin (N - r + 1) ↦ vcp k d N p r ⟨j.val + r, by omega⟩) := by rfl

/-- Matrix-product expansion of `BSpline.vcpCurve`:
`vcpCurve k d N p r t = ∑ i, (∑ j, derivMatrix k d N r i j * basis k (d - r) j t) • p i`. -/
theorem vcpCurve_eq_sum_derivMatrix (k : ℕ → ℝ) (d N : ℕ) (p : Fin (N + 1) → E)
    {r : ℕ} (hrd : r ≤ d) (hrN : r ≤ N) (t : ℝ) :
    vcpCurve k d N p r t =
      ∑ i : Fin (N + 1),
        (∑ j : Fin (N + r + 1), derivMatrix k d N r i j * basis k (d - r) j.val t) • p i := by
  rw [vcpCurve_apply]
  simp_rw [vcp_eq_sum_derivMatrix k d N p hrd hrN, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]

/-- On `t < k (N + 1)`, `BSpline.clampedVcpCurve` agrees with `BSpline.vcpCurve`
whenever `r ≤ N`. -/
theorem clampedVcpCurve_eq_vcpCurve_of_lt {k : ℕ → ℝ} {d N r : ℕ} (hrN : r ≤ N)
    (p : Fin (N + 1) → E) {t : ℝ} (ht : t < k (N + 1)) :
    clampedVcpCurve k d N p r t = vcpCurve k d N p r t := by
  have ht' : t < k (N - r + 1 + r) := by rwa [show N - r + 1 + r = N + 1 by omega]
  rw [clampedVcpCurve_def, clampedCurve_eq_curve_of_lt _ _ _ _ ht', curve_apply, vcpCurve_apply]
  symm
  let f : Fin (N - r + 1) → Fin (N + r + 1) := fun j ↦ ⟨j.val + r, by omega⟩
  have hf_inj : Function.Injective f := fun u v h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
  have hsum :
      ∑ j : Fin (N + r + 1), basis k (d - r) j.val t • vcp k d N p r j =
      ∑ j ∈ Finset.univ.image f, basis k (d - r) j.val t • vcp k d N p r j := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro j _ hj
    have hnot : ¬ (r ≤ j.val ∧ j.val ≤ N) := by
      intro ⟨hlo, hhi⟩
      apply hj
      exact Finset.mem_image.mpr
        ⟨⟨j.val - r, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [f]; omega)⟩
    cases r with
    | zero => exfalso; exact hnot ⟨Nat.zero_le _, by have := j.isLt; omega⟩
    | succ r => rw [vcp_succ_of_not_mem k d N p r hnot, smul_zero]
  rw [hsum, Finset.sum_image (fun u _ v _ h ↦ hf_inj h)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [basis_shift]

/-- **Global convex-hull inclusion for clamped VCP curves**: if `S` is convex, `k` is monotone,
`r ≤ d ≤ N`, `k d < k (N + 1)`, and every active VCP `vcp k d N p r j` (`r ≤ j ≤ N`) lies in `S`,
then `BSpline.clampedVcpCurve k d N p r t ∈ S` for all `t ∈ Set.Icc (k d) (k (N + 1))`. -/
theorem clampedVcpCurve_mem_of_convex {k : ℕ → ℝ} (hk : Monotone k) {d N r : ℕ}
    (hrd : r ≤ d) (hdN : d ≤ N) (hk_lt : k d < k (N + 1))
    (p : Fin (N + 1) → E) {S : Set E} (hS : Convex ℝ S)
    (hp : ∀ j : Fin (N + r + 1), r ≤ j.val → j.val ≤ N → vcp k d N p r j ∈ S)
    {t : ℝ} (ht : t ∈ Set.Icc (k d) (k (N + 1))) :
    clampedVcpCurve k d N p r t ∈ S := by
  let k' : ℕ → ℝ := fun m ↦ k (m + r)
  have hk' : Monotone k' := fun u v huv ↦ hk (Nat.add_le_add_right huv r)
  have hkd : k' (d - r) = k d := by dsimp [k']; congr 1; omega
  have hkN : k' (N - r + 1) = k (N + 1) := by dsimp [k']; congr 1; omega
  rw [clampedVcpCurve_def, clampedCurve_apply]
  refine hS.sum_mem
    (fun j _ ↦ clampedBasis_nonneg hk' (d - r) (N - r) j.val t)
    (sum_clampedBasis_fin_eq_one hk' (by omega) (by rw [hkd, hkN]; exact hk_lt)
      (by rw [hkd, hkN]; exact ht))
    (fun j _ ↦ hp ⟨j.val + r, by omega⟩ (by dsimp; omega) (by have := j.isLt; dsimp; omega))

/-- **Global convex-hull inclusion (half-open interval)**:
if `S` is convex, `k` is monotone, `r ≤ d ≤ N`, and every active VCP `vcp k d N p r j`
(`r ≤ j ≤ N`) lies in `S`, then `BSpline.vcpCurve k d N p r t ∈ S` for all
`t ∈ Set.Ico (k d) (k (N + 1))`. -/
theorem vcpCurve_mem_of_convex {k : ℕ → ℝ} (hk : Monotone k) {d N r : ℕ}
    (hrd : r ≤ d) (hdN : d ≤ N) (p : Fin (N + 1) → E) {S : Set E} (hS : Convex ℝ S)
    (hp : ∀ j : Fin (N + r + 1), r ≤ j.val → j.val ≤ N → vcp k d N p r j ∈ S)
    {t : ℝ} (ht : t ∈ Set.Ico (k d) (k (N + 1))) :
    vcpCurve k d N p r t ∈ S := by
  rw [← clampedVcpCurve_eq_vcpCurve_of_lt (by omega) p ht.2]
  exact clampedVcpCurve_mem_of_convex hk hrd hdN (ht.1.trans_lt ht.2) p hS hp ⟨ht.1, ht.2.le⟩

/-- **Local spanwise convex-hull inclusion**:
if `S` is convex, `k` is monotone, `r ≤ d ≤ i ≤ N`, and every locally active VCP `vcp k d N p r j`
for `i - d + r ≤ j ≤ i` lies in `S`, then `BSpline.vcpCurve k d N p r t ∈ S` for all
`t ∈ Set.Ico (k i) (k (i + 1))`. -/
theorem vcpCurve_mem_of_convex_local {k : ℕ → ℝ} (hk : Monotone k) {d N r i : ℕ}
    (hrd : r ≤ d) (hdi : d ≤ i) (hiN : i ≤ N) (p : Fin (N + 1) → E) {S : Set E} (hS : Convex ℝ S)
    (hp : ∀ j : Fin (N + r + 1), i - d + r ≤ j.val → j.val ≤ i → vcp k d N p r j ∈ S)
    {t : ℝ} (ht : t ∈ Set.Ico (k i) (k (i + 1))) :
    vcpCurve k d N p r t ∈ S := by
  let A : Finset (Fin (N + r + 1)) :=
    Finset.univ.filter fun j ↦ i - d + r ≤ j.val ∧ j.val ≤ i
  have hvanish : ∀ j : Fin (N + r + 1), j ∉ A → basis k (d - r) j.val t = 0 := by
    intro j hj
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hj
    rcases hj with hlt | hgt
    · exact basis_eq_zero_of_le hk ((hk (by omega : j.val + (d - r) + 1 ≤ i)).trans ht.1)
    · exact basis_eq_zero_of_lt hk (ht.2.trans_le (hk (by omega : i + 1 ≤ j.val)))
  have hsum_curve : vcpCurve k d N p r t = ∑ j ∈ A, basis k (d - r) j.val t • vcp k d N p r j := by
    rw [vcpCurve_apply]
    refine (Finset.sum_subset (Finset.subset_univ A) fun j _ hj ↦ ?_).symm
    rw [hvanish j hj, zero_smul]
  have hsum_one : ∑ j ∈ A, basis k (d - r) j.val t = 1 := by
    have ht' : t ∈ Set.Ico (k d) (k (N + 1)) :=
      ⟨(hk hdi).trans ht.1, ht.2.trans_le (hk (by omega : i + 1 ≤ N + 1))⟩
    have hfull : ∑ j : Fin (N + r + 1), basis k (d - r) j.val t = 1 := by
      let k' : ℕ → ℝ := fun m ↦ k (m + r)
      have hk' : Monotone k' := fun u v huv ↦ hk (Nat.add_le_add_right huv r)
      have hkd : k' (d - r) = k d := by dsimp [k']; congr 1; omega
      have hkN : k' (N - r + 1) = k (N + 1) := by dsimp [k']; congr 1; omega
      have hactive := sum_basis_fin_eq_one hk' (p := d - r) (n := N - r) (by omega)
        (by rw [hkd, hkN]; exact ht')
      let f : Fin (N - r + 1) → Fin (N + r + 1) := fun j ↦ ⟨j.val + r, by omega⟩
      have hf_inj : Function.Injective f := fun u v h ↦
        Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
      have hzero_out : ∀ j : Fin (N + r + 1), j ∉ Finset.univ.image f →
          basis k (d - r) j.val t = 0 := by
        intro j hj
        refine hvanish j ?_
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        intro ⟨hlo, hhi⟩
        exact hj (Finset.mem_image.mpr ⟨⟨j.val - r, by omega⟩, Finset.mem_univ _,
          Fin.ext (by dsimp [f]; omega)⟩)
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))
        (fun j _ hj ↦ hzero_out j hj), Finset.sum_image (fun u _ v _ h ↦ hf_inj h)]
      simpa [f, k', basis_shift] using hactive
    rw [← hfull]
    exact Finset.sum_subset (Finset.subset_univ A) fun j _ hj ↦ hvanish j hj
  rw [hsum_curve]
  refine hS.sum_mem (fun j _ ↦ basis_nonneg hk (d - r) j.val t) hsum_one fun j hj ↦ ?_
  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact hp j hj.1 hj.2

/-- Local spanwise convex-hull inclusion for `BSpline.clampedVcpCurve` on `[k i, k (i + 1))`. -/
theorem clampedVcpCurve_mem_of_convex_local {k : ℕ → ℝ} (hk : Monotone k) {d N r i : ℕ}
    (hrd : r ≤ d) (hdi : d ≤ i) (hiN : i ≤ N) (p : Fin (N + 1) → E) {S : Set E} (hS : Convex ℝ S)
    (hp : ∀ j : Fin (N + r + 1), i - d + r ≤ j.val → j.val ≤ i → vcp k d N p r j ∈ S)
    {t : ℝ} (ht : t ∈ Set.Ico (k i) (k (i + 1))) :
    clampedVcpCurve k d N p r t ∈ S := by
  have ht_lt : t < k (N + 1) := ht.2.trans_le (hk (by omega))
  rw [clampedVcpCurve_eq_vcpCurve_of_lt (by omega) p ht_lt]
  exact vcpCurve_mem_of_convex_local hk hrd hdi hiN p hS hp ht

/-- Right-endpoint evaluation of `BSpline.clampedVcpCurve`: equals `vcp k d N p r ⟨N, _⟩`. -/
theorem clampedVcpCurve_right {k : ℕ → ℝ} {d N r : ℕ} (hrd : r ≤ d) (hdN : d ≤ N)
    (hk_lt : k d < k (N + 1)) (p : Fin (N + 1) → E) :
    clampedVcpCurve k d N p r (k (N + 1)) = vcp k d N p r ⟨N, by omega⟩ := by
  rw [clampedVcpCurve_def]
  have h1 : k (d - r + r) = k d := by congr 1; omega
  have h2 : k (N - r + 1 + r) = k (N + 1) := by congr 1; omega
  have hcr := clampedCurve_right (k := fun m ↦ k (m + r)) (d := d - r) (N := N - r)
    (by rw [h1, h2]; exact hk_lt)
    (fun j : Fin (N - r + 1) ↦ vcp k d N p r ⟨j.val + r, by omega⟩)
  rw [h2] at hcr
  rw [hcr]
  exact congrArg (vcp k d N p r) (Fin.ext (by simp; omega))

/-- Left-endpoint evaluation of `BSpline.clampedVcpCurve`: equals `vcp k d N p r ⟨r, _⟩`. -/
theorem clampedVcpCurve_left {k : ℕ → ℝ} (hk : Monotone k) {d N r : ℕ} (hrd : r ≤ d)
    (hdN : d ≤ N) {a : ℝ} (hleft : ∀ j ≤ d, k j = a) (hgt : a < k (d + 1))
    (p : Fin (N + 1) → E) :
    clampedVcpCurve k d N p r a = vcp k d N p r ⟨r, by omega⟩ := by
  rw [clampedVcpCurve_def]
  have hk' : Monotone (fun m ↦ k (m + r)) := fun u v huv ↦ hk (Nat.add_le_add_right huv r)
  have hleft' : ∀ j ≤ d - r, k (j + r) = a := fun j hj ↦ hleft (j + r) (by omega)
  have hgt' : a < k (d - r + 1 + r) := by rwa [show d - r + 1 + r = d + 1 by omega]
  have hcl := clampedCurve_left hk' (by omega) hleft' hgt'
    (fun j : Fin (N - r + 1) ↦ vcp k d N p r ⟨j.val + r, by omega⟩)
  rw [hcl]
  exact congrArg (vcp k d N p r) (Fin.ext (by simp))

end VectorSpace

end BSpline
