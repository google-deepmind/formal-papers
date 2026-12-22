module

public import PaperLib.Topology.Homeomorph.Homogeneous
public import PaperLib.Topology.InfiniteDimensionalManifolds.ModelSpace
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence

import PaperLib.Topology.Homeomorph.Gluing
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Inductive Convergence and Keller--Fort Homogeneity of Infinite Cubes
This module establishes the inductive convergence criterion for homeomorphisms of compact metric
spaces, constructs explicit strip boundary-absorption homeomorphisms on the unit square, and proves
the Keller--Fort theorem that the Hilbert cube $Q = [0, 1]^{\mathbb{N}}$ and every infinite
Tychonoff cube $[0, 1]^I$ are topologically homogeneous, contrasted with the failure of homogeneity
for the one-dimensional cube $[0, 1]^{\mathrm{Fin}\,1}$.

## Main declarations
* `Homeomorph.sepModulus`, `Homeomorph.sepModulus_pos`, `Homeomorph.sepModulus_le_dist`:
  separation modulus $\delta_f(r) = \inf \{d(f(x), f(y)) \mid d(x, y) \ge r\}$ on a compact metric
  space.
* `Homeomorph.iteratedTrans`, `Homeomorph.exists_homeomorph_tendstoUniformly_of_iteratedTrans`,
  `Homeomorph.exists_homeomorph_tendstoUniformly_of_iteratedTrans_inf`,
  `Homeomorph.exists_homeomorph_tendstoUniformly_of_step`: inductive convergence criterion turning
  rapidly shrinking compositions $H_{n+1} = h_n \circ H_n$ into a limit homeomorphism $H$.
* `Homeomorph.iccPwlShift`, `Homeomorph.unitIntervalPwlShift`: two-piece piecewise-linear
  self-homeomorphism of $[a, b]$ (and $[0, 1]$) fixing the endpoints and sending $p \in (a, b)$ to
  $q \in (a, b)$.
* `Homeomorph.stripAbsorbZero`, `Homeomorph.stripAbsorbOne`,
  `Homeomorph.abs_fst_stripAbsorbZero_sub_le`, `Homeomorph.abs_fst_stripAbsorbOne_sub_le`,
  `Homeomorph.stripAbsorbZero_apply_zero`, `Homeomorph.stripAbsorbOne_apply_one`:
  $\delta$-localized strip boundary-absorption homeomorphisms on $[0, 1]^2$ moving $(0, v_0)$ to
  $(\delta / 2, 0)$ and $(1, v_0)$ to $(1 - \delta / 2, 0)$ while fixing the opposite side.
* `Homeomorph.twoCoordHomeomorph`,
  `TopologicalSpace.exists_homeomorph_hilbertCube_mem_pseudoInterior`,
  `TopologicalSpace.exists_homeomorph_hilbertCube_apply_eq_of_mem_pseudoInterior`: absorption of
  every point of `TopologicalSpace.HilbertCube` into `TopologicalSpace.hilbertCubePseudoInterior`
  and coordinatewise piecewise-linear transitivity on the pseudo-interior.
* `TopologicalSpace.instIsTopologicallyHomogeneousHilbertCube`,
  `TopologicalSpace.isTopologicallyHomogeneous_hilbertCube`,
  `TopologicalSpace.instIsTopologicallyHomogeneousPiUnitInterval`,
  `TopologicalSpace.isTopologicallyHomogeneous_pi_unitInterval`,
  `TopologicalSpace.not_isTopologicallyHomogeneous_fin_one_pi_unitInterval`: Keller--Fort
  homogeneity of $Q$ and $[0, 1]^I$ for every `[Infinite I]`, and sharpness on $\mathrm{Fin}\,1$.

## References
* István Juhász, Jan van Mill, Lajos Soukup, *Condensations with extra properties*,
  arXiv:2511.13850 (2025) (source licensed under CC0 1.0). -/

public section

noncomputable section

open Filter Function Metric Set Topology

namespace Homeomorph

/-! ### 1. Inductive Convergence Criterion for Homeomorphisms of Compact Metric Spaces -/

section SeparationModulus

variable {X : Type*} [MetricSpace X]

/-- The **separation modulus** `f.sepModulus r` of a self-homeomorphism `f : X ≃ₜ X` at scale
`r : ℝ`: the infimum of `dist (f x) (f y)` over all pairs `(x, y)` with `r ≤ dist x y`, defaulting
to `1` when no such pair exists. -/
@[expose] def sepModulus (f : X ≃ₜ X) (r : ℝ) : ℝ :=
  let : Decidable ({p : X × X | r ≤ dist p.1 p.2}.Nonempty) := Classical.propDecidable _
  if ({p : X × X | r ≤ dist p.1 p.2}).Nonempty then
    sInf ((fun p : X × X ↦ dist (f p.1) (f p.2)) '' {p : X × X | r ≤ dist p.1 p.2})
  else 1

/-- Definitional unfolding of `Homeomorph.sepModulus`. -/
theorem sepModulus_def (f : X ≃ₜ X) (r : ℝ) :
    let : Decidable ({p : X × X | r ≤ dist p.1 p.2}.Nonempty) := Classical.propDecidable _
    f.sepModulus r =
      if ({p : X × X | r ≤ dist p.1 p.2}).Nonempty then
        sInf ((fun p : X × X ↦ dist (f p.1) (f p.2)) '' {p : X × X | r ≤ dist p.1 p.2})
      else 1 := rfl

/-- When `{p : X × X | r ≤ dist p.1 p.2}` is nonempty, `f.sepModulus r` equals the infimum of
`dist (f p.1) (f p.2)` over that set. -/
theorem sepModulus_eq_sInf (f : X ≃ₜ X) {r : ℝ}
    (hne : ({p : X × X | r ≤ dist p.1 p.2}).Nonempty) :
    f.sepModulus r =
      sInf ((fun p : X × X ↦ dist (f p.1) (f p.2)) '' {p : X × X | r ≤ dist p.1 p.2}) := by
  classical
  rw [sepModulus_def, ite_eq_left hne]

/-- When `{p : X × X | r ≤ dist p.1 p.2}` is empty, `f.sepModulus r` equals `1`. -/
theorem sepModulus_eq_one (f : X ≃ₜ X) {r : ℝ}
    (hempty : ¬ ({p : X × X | r ≤ dist p.1 p.2}).Nonempty) : f.sepModulus r = 1 := by
  classical
  rw [sepModulus_def, ite_eq_right hempty]

/-- Whenever `r ≤ dist x y`, `f.sepModulus r ≤ dist (f x) (f y)`. -/
theorem sepModulus_le_dist (f : X ≃ₜ X) {r : ℝ} {x y : X} (hxy : r ≤ dist x y) :
    f.sepModulus r ≤ dist (f x) (f y) := by
  classical
  rw [sepModulus_def, ite_eq_left ⟨(x, y), hxy⟩]
  exact csInf_le ⟨0, fun _ ⟨_, _, hp⟩ ↦ hp ▸ dist_nonneg⟩
    (mem_image_of_mem _ (show ((x, y) : X × X) ∈ {p : X × X | r ≤ dist p.1 p.2} from hxy))

/-- The separation modulus is always nonnegative. -/
theorem sepModulus_nonneg (f : X ≃ₜ X) (r : ℝ) : 0 ≤ f.sepModulus r := by
  classical
  rw [sepModulus_def]; split_ifs with hne
  · exact le_csInf (hne.image _) fun _ ⟨_, _, hp⟩ ↦ hp ▸ dist_nonneg
  · exact zero_le_one

end SeparationModulus

section CompactInductiveConvergence

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- On a compact metric space `X`, the separation modulus `f.sepModulus r` is strictly positive
for every `r > 0`. -/
theorem sepModulus_pos (f : X ≃ₜ X) {r : ℝ} (hr : 0 < r) : 0 < f.sepModulus r := by
  classical
  rw [sepModulus_def]
  split_ifs with hne
  · let S : Set (X × X) := {p : X × X | r ≤ dist p.1 p.2}
    let g : X × X → ℝ := fun p ↦ dist (f p.1) (f p.2)
    have hS_closed : IsClosed S := isClosed_Ici.preimage (continuous_fst.dist continuous_snd)
    have hg_cont : Continuous g :=
      (f.continuous.comp continuous_fst).dist (f.continuous.comp continuous_snd)
    obtain ⟨p₀, hp₀, hp₀_min⟩ := hS_closed.isCompact.exists_isMinOn hne hg_cont.continuousOn
    have hmin_pos : 0 < g p₀ := dist_pos.mpr (f.injective.ne (dist_pos.mp (hr.trans_le hp₀)))
    exact hmin_pos.trans_le (le_csInf (hne.image g) fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ hp₀_min hp)
  · exact one_pos

end CompactInductiveConvergence

section IteratedTrans

variable {X : Type*} [TopologicalSpace X]

/-- The iterated left-to-right composition `H_n` of `h : ℕ → (X ≃ₜ X)` defined by
`H_0 = Homeomorph.refl X` and `H_{n+1} = H_n.trans (h n)` (so `H_{n+1} x = h n (H_n x)`). -/
@[expose] def iteratedTrans (h : ℕ → (X ≃ₜ X)) : ℕ → (X ≃ₜ X)
  | 0 => Homeomorph.refl X
  | n + 1 => (iteratedTrans h n).trans (h n)

/-- At `n = 0`, `iteratedTrans h 0` is `Homeomorph.refl X`. -/
@[simp, grind =] theorem iteratedTrans_zero (h : ℕ → (X ≃ₜ X)) :
    iteratedTrans h 0 = Homeomorph.refl X :=
  rfl

/-- Recursive step of `iteratedTrans`: `iteratedTrans h (n + 1) = (iteratedTrans h n).trans (h n)`.
-/
@[simp, grind =] theorem iteratedTrans_succ (h : ℕ → (X ≃ₜ X)) (n : ℕ) :
    iteratedTrans h (n + 1) = (iteratedTrans h n).trans (h n) :=
  rfl

/-- Pointwise evaluation of `iteratedTrans h 0`. -/
@[grind =] theorem iteratedTrans_apply_zero (h : ℕ → (X ≃ₜ X)) (x : X) :
    iteratedTrans h 0 x = x :=
  rfl

/-- Pointwise evaluation of `iteratedTrans h (n + 1)`: `h n (iteratedTrans h n x)`. -/
@[simp, grind =] theorem iteratedTrans_apply_succ (h : ℕ → (X ≃ₜ X)) (n : ℕ) (x : X) :
    iteratedTrans h (n + 1) x = h n (iteratedTrans h n x) :=
  rfl

end IteratedTrans

section InductiveConvergenceTheorems

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- **Inductive convergence criterion for homeomorphisms of compact metric spaces**: if
`h : ℕ → (X ≃ₜ X)` satisfies `dist (h n z) z ≤ ε n` for a summable sequence `ε` whose tail sums
satisfy `∑' m, ε (k + m) ≤ (iteratedTrans h k).sepModulus (1 / (k + 1)) / 3` for every `k`, then
`fun n ↦ iteratedTrans h n` converges uniformly on `X` to a limit homeomorphism `H : X ≃ₜ X`. -/
theorem exists_homeomorph_tendstoUniformly_of_iteratedTrans
    (h : ℕ → (X ≃ₜ X)) (ε : ℕ → ℝ) (hε_sum : Summable ε)
    (hdist : ∀ n z, dist (h n z) z ≤ ε n)
    (hsep : ∀ k, ∑' m, ε (k + m) ≤ (iteratedTrans h k).sepModulus (1 / ((k : ℝ) + 1)) / 3) :
    ∃ H : X ≃ₜ X, TendstoUniformly (fun n x ↦ iteratedTrans h n x) H atTop := by
  have : CompleteSpace X := complete_of_compact
  have hstep : ∀ n x, dist (iteratedTrans h n x) (iteratedTrans h (n + 1) x) ≤ ε n := fun n x ↦ by
    rw [dist_comm, iteratedTrans_apply_succ]; exact hdist n (iteratedTrans h n x)
  choose H_fun hH_tendsto using fun x : X ↦
    cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable ε (hstep · x) hε_sum)
  have hdist_lim : ∀ k x, dist (iteratedTrans h k x) (H_fun x) ≤ ∑' m, ε (k + m) :=
    fun k x ↦ dist_le_tsum_of_dist_le_of_tendsto ε (hstep · x) hε_sum (hH_tendsto x) k
  have hunif : TendstoUniformly (fun n x ↦ iteratedTrans h n x) H_fun atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro r hr
    have htail : Tendsto (fun k ↦ ∑' m, ε (k + m)) atTop (𝓝 0) := by
      simpa only [add_comm] using tendsto_sum_nat_add ε
    filter_upwards [(tendsto_order.1 htail).2 r hr] with k hk x
    rw [dist_comm]
    exact (hdist_lim k x).trans_lt hk
  have hcont : Continuous H_fun :=
    hunif.continuous (Frequently.of_forall fun n ↦ (iteratedTrans h n).continuous)
  have hinj : Function.Injective H_fun := by
    intro x y hxy; by_contra hne
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
    have hsep_pos :=
      sepModulus_pos (iteratedTrans h k) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
    have hsep_le := sepModulus_le_dist (iteratedTrans h k) hk.le
    have hx_dist := (hdist_lim k x).trans (hsep k)
    have hy_dist := (hdist_lim k y).trans (hsep k)
    have htri : dist (iteratedTrans h k x) (iteratedTrans h k y) ≤
        dist (iteratedTrans h k x) (H_fun x) + dist (iteratedTrans h k y) (H_fun y) := by
      rw [dist_comm (iteratedTrans h k y)]
      exact (dist_triangle _ (H_fun x) _).trans_eq (by rw [hxy])
    linarith
  have hsurj : Function.Surjective H_fun := fun y ↦ by
    change y ∈ range H_fun
    rw [← (isCompact_range hcont).isClosed.closure_eq, Metric.mem_closure_iff]
    intro r hr; obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.mp hunif r hr).exists
    refine ⟨H_fun ((iteratedTrans h n).symm y), mem_range_self _, ?_⟩
    rw [dist_comm]; simpa only [Homeomorph.apply_symm_apply] using hn ((iteratedTrans h n).symm y)
  exact ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective H_fun ⟨hinj, hsurj⟩), hunif⟩

private lemma summable_half_pow_add (c : ℝ) (s : ℕ) :
    Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + s) * c :=
  (summable_geometric_two.comp_injective (add_left_injective s)).mul_right c

private lemma tsum_half_pow_add_three (c : ℝ) : (∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 3) * c) = c / 4 := by
  have hpow : (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 3) * c) =
      fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * ((1 / 8 : ℝ) * c) := funext fun m ↦ by rw [pow_add]; ring
  rw [hpow, tsum_mul_right, tsum_geometric_two]; ring

/-- `Finset.inf'` step-bound form of `exists_homeomorph_tendstoUniformly_of_iteratedTrans`: if
`0 ≤ ε n` and `ε n ≤ (1 / 2) ^ (n + 3) * Finset.inf' (Finset.range (n + 1)) ...` over the
separation moduli `(iteratedTrans h k).sepModulus (1 / (k + 1))`, then `iteratedTrans h` converges
uniformly to a self-homeomorphism of `X`. -/
theorem exists_homeomorph_tendstoUniformly_of_iteratedTrans_inf
    (h : ℕ → (X ≃ₜ X)) (ε : ℕ → ℝ) (hε_nonneg : ∀ n, 0 ≤ ε n)
    (hdist : ∀ n z, dist (h n z) z ≤ ε n)
    (hinf : ∀ n : ℕ, ε n ≤ (1 / 2 : ℝ) ^ (n + 3) *
      (Finset.range (n + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
        fun k ↦ (iteratedTrans h k).sepModulus (1 / ((k : ℝ) + 1))) :
    ∃ H : X ≃ₜ X, TendstoUniformly (fun n x ↦ iteratedTrans h n x) H atTop := by
  have h_le_sep (k m : ℕ) : ε (k + m) ≤
      (1 / 2 : ℝ) ^ (m + 3) * (iteratedTrans h k).sepModulus (1 / ((k : ℝ) + 1)) := by
    have hinf_le := Finset.inf'_le (fun j ↦ (iteratedTrans h j).sepModulus (1 / ((j : ℝ) + 1)))
      (Finset.mem_range.mpr (by omega : k < k + m + 1))
    have hpow_le : (1 / 2 : ℝ) ^ (k + m + 3) ≤ (1 / 2 : ℝ) ^ (m + 3) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc ε (k + m)
        ≤ (1 / 2 : ℝ) ^ (k + m + 3) * (Finset.range (k + m + 1)).inf'
            ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
            fun j ↦ (iteratedTrans h j).sepModulus (1 / ((j : ℝ) + 1)) := hinf (k + m)
      _ ≤ (1 / 2 : ℝ) ^ (k + m + 3) * (iteratedTrans h k).sepModulus (1 / ((k : ℝ) + 1)) := by
          gcongr
      _ ≤ (1 / 2 : ℝ) ^ (m + 3) * (iteratedTrans h k).sepModulus (1 / ((k : ℝ) + 1)) := by
          gcongr; exact sepModulus_nonneg _ _
  have hε_sum : Summable ε := Summable.of_nonneg_of_le hε_nonneg
    (fun n ↦ by simpa using h_le_sep 0 n) (summable_half_pow_add _ 3)
  refine exists_homeomorph_tendstoUniformly_of_iteratedTrans h ε hε_sum hdist fun k ↦ ?_
  have htsum_le := (hε_sum.comp_injective (add_right_injective k)).tsum_le_tsum
    (h_le_sep k) (summable_half_pow_add _ 3)
  rw [tsum_half_pow_add_three] at htsum_le
  have hpos := sepModulus_pos (iteratedTrans h k) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
  linarith

/-- Inductive step constructor for homeomorphisms of a compact metric space `X`: given a
predicate `P n H h` such that at each stage `n` and any `H : X ≃ₜ X` and `η > 0`, there exists
`h : X ≃ₜ X` within `η` of `id` satisfying `P n H h`, there exist a sequence `h : ℕ → (X ≃ₜ X)`
with `∀ n, P n (iteratedTrans h n) (h n)` and a homeomorphism `H : X ≃ₜ X` to which
`iteratedTrans h` converges uniformly. -/
theorem exists_homeomorph_tendstoUniformly_of_step
    (P : ℕ → (X ≃ₜ X) → (X ≃ₜ X) → Prop)
    (hstep : ∀ (n : ℕ) (H : X ≃ₜ X) {η : ℝ}, 0 < η →
      ∃ h : X ≃ₜ X, (∀ z, dist (h z) z ≤ η) ∧ P n H h) :
    ∃ (h : ℕ → (X ≃ₜ X)) (H : X ≃ₜ X),
      (∀ n, P n (iteratedTrans h n) (h n)) ∧
      TendstoUniformly (fun n x ↦ iteratedTrans h n x) H atTop := by
  let State := {q : (X ≃ₜ X) × ℝ // 0 < q.2}
  let init : State := ⟨(Homeomorph.refl X, (Homeomorph.refl X).sepModulus 1),
    sepModulus_pos (Homeomorph.refl X) one_pos⟩
  let next : ℕ → State → State := fun n st ↦
    let h_n : X ≃ₜ X :=
      (hstep n st.val.1 (mul_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (n +
          3)) st.property)).choose
    let H_next : X ≃ₜ X := st.val.1.trans h_n
    ⟨(H_next, min st.val.2 (H_next.sepModulus (1 / ((n : ℝ) + 2)))),
      lt_min st.property (sepModulus_pos H_next (by positivity))⟩
  let seq : ℕ → State := Nat.rec init next
  let h : ℕ → (X ≃ₜ X) := fun n ↦
    (hstep n (seq n).val.1 (mul_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 3))
      (seq n).property)).choose
  have h_spec (n : ℕ) : (∀ z, dist (h n z) z ≤ (1 / 2 : ℝ) ^ (n + 3) * (seq n).val.2) ∧
      P n (seq n).val.1 (h n) :=
    (hstep n (seq n).val.1 (mul_pos (by positivity) (seq n).property)).choose_spec
  have h_iter (n : ℕ) : (seq n).val.1 = iteratedTrans h n := by
    induction n with
    | zero => rfl
    | succ n ih => change (seq n).val.1.trans (h n) = _; rw [ih, iteratedTrans_succ]
  have hm_anti (k n : ℕ) (hkn : k ≤ n) : (seq n).val.2 ≤ (seq k).val.2 := by
    induction n with
    | zero => obtain rfl : k = 0 := Nat.le_zero.mp hkn; exact le_rfl
    | succ n ih =>
      rcases Nat.le_succ_iff.mp hkn with h' | rfl
      · exact (min_le_left _ _).trans (ih h')
      · exact le_rfl
  have hm_le_sep (k : ℕ) : (seq k).val.2 ≤ (iteratedTrans h k).sepModulus (1 / ((k : ℝ) + 1)) := by
    cases k with
    | zero =>
      change (Homeomorph.refl X).sepModulus 1 ≤ (Homeomorph.refl X).sepModulus (1 / ((0 : ℕ) + 1))
      norm_num
    | succ k =>
      have hmin : (seq (k + 1)).val.2 ≤
          ((seq k).val.1.trans (h k)).sepModulus (1 / ((k : ℝ) + 2)) :=
        min_le_right _ _
      rwa [show (seq k).val.1.trans (h k) = iteratedTrans h (k + 1) by
          rw [h_iter k, iteratedTrans_succ],
        show (1 / ((k : ℝ) + 2) : ℝ) = 1 / (((k + 1 : ℕ) : ℝ) + 1) by push_cast; ring] at hmin
  let ε : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 3) * (seq n).val.2
  have hε_bound (k m : ℕ) : ε (k + m) ≤
      (1 / 2 : ℝ) ^ (m + 3) * (iteratedTrans h k).sepModulus (1 / ((k : ℝ) + 1)) := by
    have hpow : (1 / 2 : ℝ) ^ (k + m + 3) ≤ (1 / 2 : ℝ) ^ (m + 3) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc ε (k + m) = (1 / 2 : ℝ) ^ (k + m + 3) * (seq (k + m)).val.2 := rfl
      _ ≤ (1 / 2 : ℝ) ^ (k + m + 3) * (seq k).val.2 := by gcongr; exact hm_anti k (k + m) (by omega)
      _ ≤ (1 / 2 : ℝ) ^ (m + 3) * (seq k).val.2 := by gcongr; exact (seq k).property.le
      _ ≤ (1 / 2 : ℝ) ^ (m + 3) * (iteratedTrans h k).sepModulus (1 / ((k : ℝ) + 1)) := by
          gcongr; exact hm_le_sep k
  have hε_sum : Summable ε := Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (by positivity) (seq n).property.le) (fun n ↦ by simpa using hε_bound 0 n)
    (summable_half_pow_add _ 3)
  obtain ⟨H, hunif⟩ := exists_homeomorph_tendstoUniformly_of_iteratedTrans h ε hε_sum
    (fun n z ↦ (h_spec n).1 z) fun k ↦ by
      have htsum_le := (hε_sum.comp_injective (add_right_injective k)).tsum_le_tsum
        (hε_bound k) (summable_half_pow_add _ 3)
      rw [tsum_half_pow_add_three] at htsum_le
      have hpos := sepModulus_pos (iteratedTrans h k) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
      linarith
  exact ⟨h, H, fun n ↦ by rw [← h_iter n]; exact (h_spec n).2, hunif⟩

end InductiveConvergenceTheorems

/-! ### 2. Piecewise-Linear Interval Shift and Strip Boundary-Absorption Homeomorphisms -/

section PwlShift

private lemma continuous_pwlShift {a b p q : ℝ} (hp : p ∈ Ioo a b) :
    Continuous (fun t : ℝ ↦
      let : Decidable (t ≤ p) := Classical.propDecidable _
      if t ≤ p then a + (q - a) / (p - a) * (t - a) else q + (b - q) / (b - p) * (t - p)) := by
  classical
  refine continuous_if_le continuous_id continuous_const
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    fun x hx ↦ ?_
  rw [hx, sub_self, mul_zero, add_zero, div_mul_cancel₀ _ (sub_ne_zero.mpr hp.1.ne'),
    add_sub_cancel]

private lemma pwlShift_mem_Icc {a b p q t : ℝ} (hp : p ∈ Ioo a b) (hq : q ∈ Ioo a b)
    (ht : t ∈ Icc a b) :
    (let : Decidable (t ≤ p) := Classical.propDecidable _
     if t ≤ p then a + (q - a) / (p - a) * (t - a) else q + (b - q) / (b - p) * (t - p)) ∈
      Icc a b := by
  classical
  have hpa : 0 < p - a := sub_pos.mpr hp.1; have hbp : 0 < b - p := sub_pos.mpr hp.2
  have hqa : 0 < q - a := sub_pos.mpr hq.1; have hbq : 0 < b - q := sub_pos.mpr hq.2
  dsimp only; split_ifs with htp
  · have hmul : (q - a) / (p - a) * (t - a) ≤ q - a := by
      calc (q - a) / (p - a) * (t - a) ≤ (q - a) / (p - a) * (p - a) := by gcongr
        _ = q - a := div_mul_cancel₀ _ hpa.ne'
    exact ⟨by nlinarith [div_pos hqa hpa, ht.1], by linarith [hq.2]⟩
  · push Not at htp
    have hmul : (b - q) / (b - p) * (t - p) ≤ b - q := by
      calc (b - q) / (b - p) * (t - p) ≤ (b - q) / (b - p) * (b - p) := by gcongr; exact ht.2
        _ = b - q := div_mul_cancel₀ _ hbp.ne'
    exact ⟨by nlinarith [div_pos hbq hbp, hq.1], by linarith⟩

private lemma pwlShift_left_inv {a b p q t : ℝ} (hp : p ∈ Ioo a b) (hq : q ∈ Ioo a b) :
    (let f := fun x : ℝ ↦ let : Decidable (x ≤ p) := Classical.propDecidable _
      if x ≤ p then a + (q - a) / (p - a) * (x - a) else q + (b - q) / (b - p) * (x - p)
     let g := fun y : ℝ ↦ let : Decidable (y ≤ q) := Classical.propDecidable _
      if y ≤ q then a + (p - a) / (q - a) * (y - a) else p + (b - p) / (b - q) * (y - q)
     g (f t)) = t := by
  classical
  have hpa : p - a ≠ 0 := sub_ne_zero.mpr hp.1.ne'
  have hbp : b - p ≠ 0 := sub_ne_zero.mpr hp.2.ne'
  have hqa : q - a ≠ 0 := sub_ne_zero.mpr hq.1.ne'
  have hbq : b - q ≠ 0 := sub_ne_zero.mpr hq.2.ne'
  dsimp only; by_cases htp : t ≤ p
  · have hft : (if t ≤ p then a + (q - a) / (p - a) * (t - a) else
        q + (b - q) / (b - p) * (t - p)) = a + (q - a) / (p - a) * (t - a) := ite_eq_left htp
    have hmul : (q - a) / (p - a) * (t - a) ≤ q - a := by
      calc (q - a) / (p - a) * (t - a) ≤ (q - a) / (p - a) * (p - a) := by
            gcongr; exact (div_pos (sub_pos.mpr hq.1) (sub_pos.mpr hp.1)).le
        _ = q - a := div_mul_cancel₀ _ hpa
    rw [ite_eq_left (by linarith [hft]), hft]; field_simp; ring
  · push Not at htp
    have hft : (if t ≤ p then a + (q - a) / (p - a) * (t - a) else
        q + (b - q) / (b - p) * (t - p)) = q + (b - q) / (b - p) * (t - p) :=
      ite_eq_right (not_le.mpr htp)
    have hnot : ¬ (if t ≤ p then a + (q - a) / (p - a) * (t - a) else
        q + (b - q) / (b - p) * (t - p)) ≤ q := by
      rw [hft]; linarith [mul_pos (div_pos (sub_pos.mpr hq.2) (sub_pos.mpr hp.2)) (sub_pos.mpr htp)]
    rw [ite_eq_right hnot, hft]; field_simp; ring

/-- **Two-piece piecewise-linear shift homeomorphism** on `Set.Icc a b` fixing the endpoints `a`
and `b` and mapping `p ∈ Set.Ioo a b` to `q ∈ Set.Ioo a b`. -/
def iccPwlShift (a b p q : ℝ) (hp : p ∈ Ioo a b) (hq : q ∈ Ioo a b) :
    Icc a b ≃ₜ Icc a b where
  toFun t := ⟨let : Decidable ((t : ℝ) ≤ p) := Classical.propDecidable _
      if (t : ℝ) ≤ p then a + (q - a) / (p - a) * ((t : ℝ) - a)
      else q + (b - q) / (b - p) * ((t : ℝ) - p),
    pwlShift_mem_Icc hp hq t.property⟩
  invFun s := ⟨let : Decidable ((s : ℝ) ≤ q) := Classical.propDecidable _
      if (s : ℝ) ≤ q then a + (p - a) / (q - a) * ((s : ℝ) - a)
      else p + (b - p) / (b - q) * ((s : ℝ) - q),
    pwlShift_mem_Icc hq hp s.property⟩
  left_inv t := Subtype.ext (pwlShift_left_inv (t := (t : ℝ)) hp hq)
  right_inv s := Subtype.ext (pwlShift_left_inv (t := (s : ℝ)) hq hp)
  continuous_toFun := ((continuous_pwlShift hp).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((continuous_pwlShift hq).comp continuous_subtypeVal).subtype_mk _

/-- Definitional evaluation formula for `Homeomorph.iccPwlShift`. -/
theorem iccPwlShift_def (a b p q : ℝ) (hp : p ∈ Ioo a b) (hq : q ∈ Ioo a b) (t : Icc a b) :
    let : Decidable ((t : ℝ) ≤ p) := Classical.propDecidable _
    (iccPwlShift a b p q hp hq t : ℝ) =
      if (t : ℝ) ≤ p then a + (q - a) / (p - a) * ((t : ℝ) - a)
      else q + (b - q) / (b - p) * ((t : ℝ) - p) := by
  rfl

/-- Left-piece evaluation of `Homeomorph.iccPwlShift` when `(t : ℝ) ≤ p`. -/
theorem iccPwlShift_apply_le (a b p q : ℝ) (hp : p ∈ Ioo a b) (hq : q ∈ Ioo a b)
    {t : Icc a b} (ht : (t : ℝ) ≤ p) :
    (iccPwlShift a b p q hp hq t : ℝ) = a + (q - a) / (p - a) * ((t : ℝ) - a) := by
  classical rw [iccPwlShift_def, ite_eq_left ht]

/-- Right-piece evaluation of `Homeomorph.iccPwlShift` when `p < (t : ℝ)`. -/
theorem iccPwlShift_apply_gt (a b p q : ℝ) (hp : p ∈ Ioo a b) (hq : q ∈ Ioo a b)
    {t : Icc a b} (ht : p < (t : ℝ)) :
    (iccPwlShift a b p q hp hq t : ℝ) = q + (b - q) / (b - p) * ((t : ℝ) - p) := by
  classical rw [iccPwlShift_def, ite_eq_right (not_le.mpr ht)]

/-- Inverting `Homeomorph.iccPwlShift a b p q hp hq` reverses `p` and `q`. -/
@[simp] theorem iccPwlShift_symm (a b p q : ℝ) (hp : p ∈ Ioo a b) (hq : q ∈ Ioo a b) :
    (iccPwlShift a b p q hp hq).symm = iccPwlShift a b q p hq hp := by
  rfl

/-- `Homeomorph.iccPwlShift` fixes the left endpoint `a`. -/
@[simp, grind =] theorem iccPwlShift_apply_left (a b p q : ℝ) (hp : p ∈ Ioo a b)
    (hq : q ∈ Ioo a b) :
    (iccPwlShift a b p q hp hq ⟨a, left_mem_Icc.mpr (hp.1.trans hp.2).le⟩ : ℝ) = a := by
  classical
  rw [iccPwlShift_def]; dsimp only
  rw [ite_eq_left hp.1.le, sub_self, mul_zero, add_zero]

/-- `Homeomorph.iccPwlShift` fixes the right endpoint `b`. -/
@[simp, grind =] theorem iccPwlShift_apply_right (a b p q : ℝ) (hp : p ∈ Ioo a b)
    (hq : q ∈ Ioo a b) :
    (iccPwlShift a b p q hp hq ⟨b, right_mem_Icc.mpr (hp.1.trans hp.2).le⟩ : ℝ) = b := by
  classical
  rw [iccPwlShift_def]; dsimp only
  rw [ite_eq_right (not_le.mpr hp.2), div_mul_cancel₀ _ (sub_ne_zero.mpr hp.2.ne'), add_sub_cancel]

/-- `Homeomorph.iccPwlShift` sends `p` to `q`. -/
@[simp, grind =] theorem iccPwlShift_apply_mid (a b p q : ℝ) (hp : p ∈ Ioo a b)
    (hq : q ∈ Ioo a b) :
    (iccPwlShift a b p q hp hq ⟨p, hp.1.le, hp.2.le⟩ : ℝ) = q := by
  classical
  rw [iccPwlShift_def]; dsimp only
  rw [ite_eq_left le_rfl, div_mul_cancel₀ _ (sub_ne_zero.mpr hp.1.ne'), add_sub_cancel]

/-- Two-piece piecewise-linear self-homeomorphism of `unitInterval` sending `p ∈ (0, 1)` to
`q ∈ (0, 1)`. -/
def unitIntervalPwlShift (p q : unitInterval) (hp : (p : ℝ) ∈ Ioo 0 1)
    (hq : (q : ℝ) ∈ Ioo 0 1) : unitInterval ≃ₜ unitInterval :=
  iccPwlShift 0 1 p q hp hq

/-- Definitional unfolding of `Homeomorph.unitIntervalPwlShift`. -/
theorem unitIntervalPwlShift_def (p q : unitInterval) (hp : (p : ℝ) ∈ Ioo 0 1)
    (hq : (q : ℝ) ∈ Ioo 0 1) : unitIntervalPwlShift p q hp hq = iccPwlShift 0 1 p q hp hq := by
  unfold unitIntervalPwlShift; rfl

/-- `Homeomorph.unitIntervalPwlShift p q` sends `p` to `q`. -/
@[simp, grind =] theorem unitIntervalPwlShift_apply_self (p q : unitInterval)
    (hp : (p : ℝ) ∈ Ioo 0 1) (hq : (q : ℝ) ∈ Ioo 0 1) :
    unitIntervalPwlShift p q hp hq p = q :=
  Subtype.ext (iccPwlShift_apply_mid 0 1 p q hp hq)

/-- `Homeomorph.iccPwlShift` with equal parameters is the identity homeomorphism. -/
@[simp] theorem iccPwlShift_self (a b p : ℝ) (hp : p ∈ Ioo a b) :
    iccPwlShift a b p p hp hp = Homeomorph.refl _ := by
  ext1 t; apply Subtype.ext
  classical
  rw [iccPwlShift_def]; split_ifs
  · rw [div_self (sub_ne_zero.mpr hp.1.ne'), one_mul, add_sub_cancel]; rfl
  · rw [div_self (sub_ne_zero.mpr hp.2.ne'), one_mul, add_sub_cancel]; rfl

private lemma continuous_iccPwlShift_param (a b : ℝ) :
    Continuous (fun x : (Ioo a b × Ioo a b) × Icc a b ↦
      (iccPwlShift a b x.1.1.val x.1.2.val x.1.1.property x.1.2.property x.2 : ℝ)) := by
  classical
  rw [show (fun x : (Ioo a b × Ioo a b) × Icc a b ↦
        (iccPwlShift a b x.1.1.val x.1.2.val x.1.1.property x.1.2.property x.2 : ℝ)) =
      fun x ↦ if (x.2 : ℝ) ≤ x.1.1.val then a + (x.1.2.val - a) / (x.1.1.val - a) * ((x.2 : ℝ) - a)
        else x.1.2.val + (b - x.1.2.val) / (b - x.1.1.val) * ((x.2 : ℝ) - x.1.1.val) from
    funext fun x ↦ iccPwlShift_def a b x.1.1.val x.1.2.val x.1.1.property x.1.2.property x.2]
  have hp : Continuous fun x : (Ioo a b × Ioo a b) × Icc a b ↦ (x.1.1 : ℝ) :=
    continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)
  have hq : Continuous fun x : (Ioo a b × Ioo a b) × Icc a b ↦ (x.1.2 : ℝ) :=
    continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)
  have ht : Continuous fun x : (Ioo a b × Ioo a b) × Icc a b ↦ (x.2 : ℝ) :=
    continuous_subtypeVal.comp continuous_snd
  refine Continuous.if_le (continuous_const.add (((hq.sub continuous_const).div
      (hp.sub continuous_const) fun x ↦ sub_ne_zero.mpr x.1.1.property.1.ne').mul
      (ht.sub continuous_const)))
    (hq.add (((continuous_const.sub hq).div (continuous_const.sub hp)
      fun x ↦ sub_ne_zero.mpr x.1.1.property.2.ne').mul (ht.sub hp))) ht hp fun x hx ↦ by
      rw [hx, div_mul_cancel₀ _
          (sub_ne_zero.mpr x.1.1.property.1.ne'), add_sub_cancel, sub_self, mul_zero,
        add_zero]

/-- Joint continuity of `(q, t) ↦ Homeomorph.iccPwlShift a b p q hp hq t` on
`Ioo a b × Icc a b`. -/
theorem continuous_iccPwlShift_uncurry (a b p : ℝ) (hp : p ∈ Ioo a b) :
    Continuous (fun x : Ioo a b × Icc a b ↦ iccPwlShift a b p x.1.val hp x.1.property x.2) :=
  continuous_induced_rng.mpr <| (continuous_iccPwlShift_param a b).comp
    ((continuous_const (y := (⟨p, hp⟩ : Ioo a b)) |>.prodMk continuous_fst).prodMk continuous_snd)

/-- Joint continuity of `(q, t) ↦ (Homeomorph.iccPwlShift a b p q hp hq).symm t` on
`Ioo a b × Icc a b`. -/
theorem continuous_iccPwlShift_symm_uncurry (a b p : ℝ) (hp : p ∈ Ioo a b) :
    Continuous (fun x : Ioo a b × Icc a b ↦ (iccPwlShift a b p x.1.val hp x.1.property).symm x.2) :=
  continuous_induced_rng.mpr <| by
    rw [show (Subtype.val ∘ fun x : Ioo a b × Icc a b ↦
          (iccPwlShift a b p x.1.val hp x.1.property).symm x.2) =
        fun x ↦ (iccPwlShift a b x.1.val p x.1.property hp x.2 : ℝ) from
      funext fun x ↦ by dsimp only [Function.comp_apply]; rw [iccPwlShift_symm]]
    exact (continuous_iccPwlShift_param a b).comp
      ((continuous_fst.prodMk (continuous_const (y := (⟨p, hp⟩ : Ioo a b)))).prodMk continuous_snd)

end PwlShift

section StripAbsorption

private def glueClosedId {Z : Type*} [TopologicalSpace Z] {F₁ F₂ : Set Z}
    (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂) (hcov : F₁ ∪ F₂ = univ)
    (e₁ : F₁ ≃ₜ F₁) (hfix : ∀ x (hx₁ : x ∈ F₁), x ∈ F₂ → (e₁ ⟨x, hx₁⟩ : Z) = x) : Z ≃ₜ Z :=
  glueClosedUnion hF₁ hF₂ hcov hF₁ hF₂ hcov e₁ (Homeomorph.refl F₂)
    (fun x hx₁ hx₂ ↦ hfix x hx₁ hx₂) fun y hy₁ hy₂ ↦
      congrArg (Subtype.val : F₁ → Z) ((e₁.symm_apply_eq (y := ⟨y, hy₁⟩) (x := ⟨y, hy₁⟩)).mpr
        (Subtype.ext (hfix y hy₁ hy₂)).symm)

private lemma glueClosedId_apply_left {Z : Type*} [TopologicalSpace Z] {F₁ F₂ : Set Z}
    (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂) (hcov : F₁ ∪ F₂ = univ)
    (e₁ : F₁ ≃ₜ F₁) (hfix : ∀ x (hx₁ : x ∈ F₁), x ∈ F₂ → (e₁ ⟨x, hx₁⟩ : Z) = x)
    {x : Z} (hx : x ∈ F₁) : glueClosedId hF₁ hF₂ hcov e₁ hfix x = e₁ ⟨x, hx⟩ :=
  glueClosedUnion_apply_left hF₁ hF₂ hcov hF₁ hF₂ hcov e₁ (Homeomorph.refl F₂) _ _ hx

private lemma glueClosedId_apply_right {Z : Type*} [TopologicalSpace Z] {F₁ F₂ : Set Z}
    (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂) (hcov : F₁ ∪ F₂ = univ)
    (e₁ : F₁ ≃ₜ F₁) (hfix : ∀ x (hx₁ : x ∈ F₁), x ∈ F₂ → (e₁ ⟨x, hx₁⟩ : Z) = x)
    {x : Z} (hx : x ∈ F₂) : glueClosedId hF₁ hF₂ hcov e₁ hfix x = x :=
  glueClosedUnion_apply_right hF₁ hF₂ hcov hF₁ hF₂ hcov e₁ (Homeomorph.refl F₂) _ _ hx

private lemma glueClosedId_symm {Z : Type*} [TopologicalSpace Z] {F₁ F₂ : Set Z}
    (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂) (hcov : F₁ ∪ F₂ = univ)
    (e₁ : F₁ ≃ₜ F₁) (hfix : ∀ x (hx₁ : x ∈ F₁), x ∈ F₂ → (e₁ ⟨x, hx₁⟩ : Z) = x) :
    (glueClosedId hF₁ hF₂ hcov e₁ hfix).symm =
      glueClosedId hF₁ hF₂ hcov e₁.symm fun x hx₁ hx₂ ↦
        congrArg (Subtype.val : F₁ → Z) ((e₁.symm_apply_eq (y := ⟨x, hx₁⟩) (x := ⟨x, hx₁⟩)).mpr
          (Subtype.ext (hfix x hx₁ hx₂)).symm) := by
  ext1 y; rw [Homeomorph.symm_apply_eq]
  by_cases hy : y ∈ F₁
  · rw [glueClosedId_apply_left hF₁ hF₂ hcov e₁.symm _ hy,
      glueClosedId_apply_left hF₁ hF₂ hcov e₁ hfix (e₁.symm ⟨y, hy⟩).property]
    exact (congrArg Subtype.val (e₁.apply_symm_apply ⟨y, hy⟩)).symm
  · have hy₂ : y ∈ F₂ := (hcov.symm ▸ mem_univ y).resolve_left hy
    rw [glueClosedId_apply_right hF₁ hF₂ hcov e₁.symm _ hy₂,
      glueClosedId_apply_right hF₁ hF₂ hcov e₁ hfix hy₂]

private lemma continuous_glueClosedId_param {P Z : Type*} [TopologicalSpace P]
    [TopologicalSpace Z] {F₁ F₂ : Set Z} (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂)
    (hcov : F₁ ∪ F₂ = univ) (e₁ : P → (F₁ ≃ₜ F₁))
    (hfix : ∀ p x (hx₁ : x ∈ F₁), x ∈ F₂ → (e₁ p ⟨x, hx₁⟩ : Z) = x)
    (hc : Continuous fun x : P × F₁ ↦ (e₁ x.1 x.2 : Z)) :
    Continuous fun x : P × Z ↦ glueClosedId hF₁ hF₂ hcov (e₁ x.1) (hfix x.1) x.2 := by
  rw [← continuousOn_univ, show (univ : Set (P × Z)) = univ ×ˢ F₁ ∪ univ ×ˢ F₂ by
    rw [← prod_union, hcov, univ_prod_univ]]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod hF₁) (isClosed_univ.prod hF₂)
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (hc.comp ((continuous_fst.comp continuous_subtypeVal).prodMk
      ((continuous_snd.comp continuous_subtypeVal).subtype_mk _))).congr fun x ↦
        (glueClosedId_apply_left hF₁ hF₂ hcov (e₁ x.val.1) (hfix x.val.1) x.property.2).symm
  · exact continuous_snd.continuousOn.congr fun x hx ↦
      glueClosedId_apply_right hF₁ hF₂ hcov (e₁ x.1) (hfix x.1) hx.2

private lemma norm_prod_real_eq (p : ℝ × ℝ) : ‖p‖ = max |p.1| |p.2| := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]

private lemma mem_closedBall_prod_iff (p : ℝ × ℝ) :
    p ∈ closedBall (0 : ℝ × ℝ) 1 ↔ p.1 ∈ Icc (-1) 1 ∧ p.2 ∈ Icc (-1) 1 := by
  rw [mem_closedBall_zero_iff, norm_prod_real_eq, max_le_iff, abs_le, abs_le, mem_Icc, mem_Icc]

private lemma mem_sphere_prod_iff (p : ℝ × ℝ) :
    p ∈ sphere (0 : ℝ × ℝ) 1 ↔ max |p.1| |p.2| = 1 := by
  rw [mem_sphere_zero_iff_norm, norm_prod_real_eq]

private def arcSet : Set (sphere (0 : ℝ × ℝ) 1) := {p | p.val.2 = 1 ∨ p.val.1 = -1 ∨ p.val.2 = -1}
private def rightEdgeSet : Set (sphere (0 : ℝ × ℝ) 1) := {p | p.val.1 = 1}

private lemma isClosed_arcSet : IsClosed arcSet :=
  (isClosed_singleton.preimage (continuous_snd.comp continuous_subtypeVal)).union
    ((isClosed_singleton.preimage (continuous_fst.comp continuous_subtypeVal)).union
      (isClosed_singleton.preimage (continuous_snd.comp continuous_subtypeVal)))

private lemma isClosed_rightEdgeSet : IsClosed rightEdgeSet :=
  isClosed_singleton.preimage (continuous_fst.comp continuous_subtypeVal)

private lemma arcSet_union_rightEdgeSet : arcSet ∪ rightEdgeSet = univ := by
  ext p; simp only [mem_union, mem_univ, iff_true]
  have hmax : max |p.val.1| |p.val.2| = 1 := (mem_sphere_prod_iff p.val).mp p.property
  rcases max_choice |p.val.1| |p.val.2| with h1 | h2
  · rcases (abs_eq zero_le_one).mp (h1 ▸ hmax) with h | h
    exacts [Or.inr h, Or.inl (Or.inr (Or.inl h))]
  · rcases (abs_eq zero_le_one).mp (h2 ▸ hmax) with h | h
    exacts [Or.inl (Or.inl h), Or.inl (Or.inr (Or.inr h))]

private def arcParamFun (s : ℝ) : ℝ × ℝ :=
  let : Decidable (s ≤ 1) := Classical.propDecidable _
  let : Decidable (s ≤ 2) := Classical.propDecidable _
  if s ≤ 1 then (1 - 2 * s, 1) else if s ≤ 2 then (-1, 3 - 2 * s) else (2 * s - 5, -1)

private lemma continuous_arcParamFun : Continuous arcParamFun := by
  classical
  change Continuous (fun s : ℝ ↦
    if s ≤ 1 then (1 - 2 * s, 1) else if s ≤ 2 then (-1, 3 - 2 * s) else (2 * s - 5, -1))
  refine continuous_if_le continuous_id continuous_const ?_ ?_
      fun x hx ↦ by change x = 1 at hx; rw [hx, ite_eq_left (by norm_num)]; norm_num
  · exact ((continuous_const.sub (continuous_const.mul continuous_id)).prodMk
      continuous_const).continuousOn
  · refine (continuous_if_le continuous_id continuous_const ?_ ?_
        fun x hx ↦ by change x = 2 at hx; rw [hx]; norm_num).continuousOn
    · exact (continuous_const.prodMk
        (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn
    · exact (((continuous_const.mul continuous_id).sub continuous_const).prodMk
        continuous_const).continuousOn

private lemma arcParamFun_mem_arcSet {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 3) :
    arcParamFun s ∈ sphere (0 : ℝ × ℝ) 1 ∧
      ((arcParamFun s).2 = 1 ∨ (arcParamFun s).1 = -1 ∨ (arcParamFun s).2 = -1) := by
  classical
  rw [mem_sphere_prod_iff, arcParamFun]; split_ifs with h1 h2
  · have habs : |1 - 2 * s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith [hs.1]⟩
    exact ⟨by simpa [abs_one] using max_eq_right habs, Or.inl rfl⟩
  · have habs : |3 - 2 * s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨by simpa [abs_neg, abs_one] using max_eq_left habs, Or.inr (Or.inl rfl)⟩
  · have habs : |2 * s - 5| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith [hs.2]⟩
    exact ⟨by simpa [abs_neg, abs_one] using max_eq_right habs, Or.inr (Or.inr rfl)⟩

private def arcParamInvFun (p : ℝ × ℝ) : ℝ :=
  let : Decidable (p.2 = 1) := Classical.propDecidable _
  let : Decidable (p.1 = -1) := Classical.propDecidable _
  if p.2 = 1 then (1 - p.1) / 2 else if p.1 = -1 then (3 - p.2) / 2 else (p.1 + 5) / 2

private lemma arcParamInvFun_mem_Icc {p : sphere (0 : ℝ × ℝ) 1} (hp : p ∈ arcSet) :
    arcParamInvFun p.val ∈ Icc (0 : ℝ) 3 := by
  classical
  have hcb := (mem_closedBall_prod_iff p.val).mp (sphere_subset_closedBall p.property)
  rw [arcParamInvFun]; split_ifs with h1 h2
  · exact ⟨by linarith [hcb.1.2], by linarith [hcb.1.1]⟩
  · exact ⟨by linarith [hcb.2.2], by linarith [hcb.2.1]⟩
  · rcases hp with hp1 | hp2 | _; exacts [absurd hp1 h1, absurd hp2 h2,
      ⟨by linarith [hcb.1.1], by linarith [hcb.1.2]⟩]

private lemma arcParam_left_inv (s : ℝ) : arcParamInvFun (arcParamFun s) = s := by
  classical
  rw [arcParamFun]; split_ifs
  · simp [arcParamInvFun]
  · simp [arcParamInvFun, show 3 - 2 * s ≠ 1 by linarith]
  · simp [arcParamInvFun, show 2 * s - 5 ≠ -1 by linarith, show (-1 : ℝ) ≠ 1 by norm_num]

private lemma arcParam_right_inv {p : sphere (0 : ℝ × ℝ) 1} (hp : p ∈ arcSet) :
    arcParamFun (arcParamInvFun p.val) = p.val := by
  classical
  have hcb := (mem_closedBall_prod_iff p.val).mp (sphere_subset_closedBall p.property)
  rw [arcParamInvFun]; split_ifs with h1 h2
  · rw [arcParamFun, ite_eq_left (by linarith [hcb.1.1])]; ext <;> [ring; exact h1.symm]
  · rw [arcParamFun, ite_eq_right (by linarith [lt_of_le_of_ne hcb.2.2 h1]),
      ite_eq_left (by linarith [hcb.2.1])]; ext <;> [exact h2.symm; ring]
  · rcases hp with hp1 | hp2 | hp3; exacts [absurd hp1 h1, absurd hp2 h2, by
      rw [arcParamFun, ite_eq_right (by linarith [lt_of_le_of_ne hcb.1.1 (Ne.symm h2)]),
        ite_eq_right (by linarith [lt_of_le_of_ne hcb.1.1 (Ne.symm h2)])]
      ext <;> [ring; exact hp3.symm]]

private def arcHomeomorph : Icc (0 : ℝ) 3 ≃ₜ arcSet :=
  (((continuous_arcParamFun.comp continuous_subtypeVal).subtype_mk _).subtype_mk _
    ).homeoOfEquivCompactToT2 (f := {
      toFun := fun s ↦ ⟨⟨arcParamFun s.val, (arcParamFun_mem_arcSet s.property).1⟩,
        (arcParamFun_mem_arcSet s.property).2⟩
      invFun := fun p ↦ ⟨arcParamInvFun p.val.val, arcParamInvFun_mem_Icc p.property⟩
      left_inv := fun s ↦ Subtype.ext (arcParam_left_inv s.val)
      right_inv := fun p ↦ Subtype.ext (Subtype.ext (arcParam_right_inv p.property)) })

private lemma arcHomeomorph_mid {w₀ : ℝ} (hw₀ : w₀ ∈ Icc (-1 : ℝ) 1) :
    ((arcHomeomorph ⟨(3 - w₀) / 2, by linarith [hw₀.2], by linarith [hw₀.1]⟩ : arcSet) :
        ℝ × ℝ) = (-1, w₀) := by
  classical
  change arcParamFun ((3 - w₀) / 2) = (-1, w₀); rw [arcParamFun]; split_ifs
  · have hw1 : w₀ = 1 := by linarith [hw₀.2]
    subst hw1; ext <;> norm_num
  · ext <;> [rfl; ring]
  · linarith [hw₀.1]

private lemma midParam_mem_Ioo (w₀ : Icc (-1 : ℝ) 1) : (3 - w₀.val) / 2 ∈ Ioo (0 : ℝ) 3 :=
  ⟨by linarith [w₀.property.1, w₀.property.2], by linarith [w₀.property.1, w₀.property.2]⟩

private lemma fiveHalf_mem_Ioo : (5 / 2 : ℝ) ∈ Ioo (0 : ℝ) 3 := ⟨by norm_num, by norm_num⟩

private def bdyArcHomeoPQ (p q : ℝ) (hp : p ∈ Ioo (0 : ℝ) 3) (hq : q ∈ Ioo (0 : ℝ) 3) :
    arcSet ≃ₜ arcSet :=
  arcHomeomorph.symm.trans ((iccPwlShift 0 3 p q hp hq).trans arcHomeomorph)

private lemma bdyArcHomeoPQ_fwd (p q : ℝ) (hp : p ∈ Ioo (0 : ℝ) 3) (hq : q ∈ Ioo (0 : ℝ) 3)
    (z : sphere (0 : ℝ × ℝ) 1) (hz1 : z ∈ arcSet) (hz2 : z ∈ rightEdgeSet) :
    (bdyArcHomeoPQ p q hp hq ⟨z, hz1⟩ : sphere (0 : ℝ × ℝ) 1) = z := by
  have hx : z.val.1 = 1 := hz2
  have fix_end {s : Icc (0 : ℝ) 3} (hs : s.val = 0 ∨ s.val = 3)
      (hzeq : ((arcHomeomorph s : arcSet) : ℝ × ℝ) = z.val) :
      (bdyArcHomeoPQ p q hp hq ⟨z, hz1⟩ : sphere (0 : ℝ × ℝ) 1) = z := by
    rw [show (⟨z, hz1⟩ : arcSet) = arcHomeomorph s from Subtype.ext (Subtype.ext hzeq.symm)]
    dsimp only [bdyArcHomeoPQ, Homeomorph.trans_apply]; rw [arcHomeomorph.symm_apply_apply]
    have hfix : iccPwlShift 0 3 p q hp hq s = s := by
      rcases hs with h0 | h3
      · obtain rfl : s = ⟨0, by norm_num, by norm_num⟩ := Subtype.ext h0
        exact Subtype.ext (iccPwlShift_apply_left 0 3 p q hp hq)
      · obtain rfl : s = ⟨3, by norm_num, by norm_num⟩ := Subtype.ext h3
        exact Subtype.ext (iccPwlShift_apply_right 0 3 p q hp hq)
    rw [hfix]; exact Subtype.ext hzeq
  classical
  rcases hz1 with hy | hx' | hy
  · refine fix_end (s := ⟨0, by norm_num, by norm_num⟩) (Or.inl rfl) ?_
    change arcParamFun 0 = z.val; rw [arcParamFun, ite_eq_left (by norm_num)]
    exact Prod.ext (by linarith) hy.symm
  · exfalso; linarith
  · refine fix_end (s := ⟨3, by norm_num, by norm_num⟩) (Or.inr rfl) ?_
    change arcParamFun 3 = z.val
    rw [arcParamFun, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
    exact Prod.ext (by linarith) hy.symm

private def bdyAbsorbZeroPQ (p q : ℝ) (hp : p ∈ Ioo (0 : ℝ) 3) (hq : q ∈ Ioo (0 : ℝ) 3) :
    sphere (0 : ℝ × ℝ) 1 ≃ₜ sphere (0 : ℝ × ℝ) 1 :=
  glueClosedId isClosed_arcSet isClosed_rightEdgeSet arcSet_union_rightEdgeSet
    (bdyArcHomeoPQ p q hp hq) (bdyArcHomeoPQ_fwd p q hp hq)

private lemma bdyAbsorbZeroPQ_symm (p q : ℝ) (hp : p ∈ Ioo (0 : ℝ) 3) (hq : q ∈ Ioo (0 : ℝ) 3) :
    (bdyAbsorbZeroPQ p q hp hq).symm = bdyAbsorbZeroPQ q p hq hp := by
  unfold bdyAbsorbZeroPQ
  rw [glueClosedId_symm isClosed_arcSet isClosed_rightEdgeSet arcSet_union_rightEdgeSet]
  congr 1

private lemma bdyAbsorbZeroPQ_self (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 3) :
    bdyAbsorbZeroPQ p p hp hp = Homeomorph.refl _ := by
  ext1 z; by_cases hz : z ∈ arcSet
  · unfold bdyAbsorbZeroPQ
    rw [glueClosedId_apply_left isClosed_arcSet isClosed_rightEdgeSet arcSet_union_rightEdgeSet
      _ _ hz]
    simp [bdyArcHomeoPQ]
  · exact glueClosedId_apply_right isClosed_arcSet isClosed_rightEdgeSet arcSet_union_rightEdgeSet
      _ _ ((arcSet_union_rightEdgeSet.symm ▸ mem_univ z).resolve_left hz)

private lemma sphere_smul_inv_norm {p : ℝ × ℝ} (hp : p ≠ 0) :
    ‖p‖⁻¹ • p ∈ sphere (0 : ℝ × ℝ) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr
    (norm_nonneg p)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]

private def coneFun (Φ : sphere (0 : ℝ × ℝ) 1 ≃ₜ sphere (0 : ℝ × ℝ) 1) (p : ℝ × ℝ) : ℝ × ℝ :=
  let : Decidable (p = 0) := Classical.propDecidable _
  if hp : p = 0 then 0 else ‖p‖ • (Φ ⟨‖p‖⁻¹ • p, sphere_smul_inv_norm hp⟩ : ℝ × ℝ)

private lemma norm_coneFun (Φ : sphere (0 : ℝ × ℝ) 1 ≃ₜ sphere (0 : ℝ × ℝ) 1) (p : ℝ × ℝ) :
    ‖coneFun Φ p‖ = ‖p‖ := by
  by_cases hp : p = 0
  · subst hp; simp [coneFun]
  · simp only [coneFun, hp, ↓reduceDIte, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg p), mem_sphere_zero_iff_norm.mp (Φ _).property, mul_one]

private lemma coneFun_left_inv (Φ : sphere (0 : ℝ × ℝ) 1 ≃ₜ sphere (0 : ℝ × ℝ) 1) (p : ℝ × ℝ) :
    coneFun Φ.symm (coneFun Φ p) = p := by
  by_cases hp : p = 0
  · subst hp; simp [coneFun]
  · set q := coneFun Φ p
    have hnorm : ‖q‖ = ‖p‖ := norm_coneFun Φ p
    have hq : q ≠ 0 := fun h ↦ hp (norm_eq_zero.mp (by rw [← hnorm, h, norm_zero]))
    have hunit : (⟨‖q‖⁻¹ • q, sphere_smul_inv_norm hq⟩ : sphere (0 : ℝ × ℝ) 1) =
        Φ ⟨‖p‖⁻¹ • p, sphere_smul_inv_norm hp⟩ := by
      ext1; dsimp only [q]; rw [hnorm]
      simp only [coneFun, hp, ↓reduceDIte, smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp),
        one_smul]
    simp only [coneFun, hq, ↓reduceDIte]
    rw [hunit, Φ.symm_apply_apply, hnorm, smul_inv_smul₀ (norm_ne_zero_iff.mpr hp)]

private lemma continuous_coneFun_param {P : Type*} [TopologicalSpace P]
    (Φ : P → (sphere (0 : ℝ × ℝ) 1 ≃ₜ sphere (0 : ℝ × ℝ) 1))
    (hc : Continuous fun x : P × sphere (0 : ℝ × ℝ) 1 ↦ (Φ x.1 x.2 : ℝ × ℝ)) :
    Continuous fun x : P × ℝ × ℝ ↦ coneFun (Φ x.1) x.2 := by
  rw [continuous_iff_continuousAt]; rintro ⟨p₀, q₀⟩
  by_cases hq : q₀ = 0
  · subst hq; dsimp only [ContinuousAt]
    rw [show coneFun (Φ p₀) 0 = 0 by simp [coneFun], tendsto_iff_dist_tendsto_zero]
    have hc2 : Continuous fun x : P × ℝ × ℝ ↦ ‖x.2‖ := continuous_norm.comp continuous_snd
    have hlim : Tendsto (fun x : P × ℝ × ℝ ↦ ‖x.2‖) (𝓝 (p₀, 0)) (𝓝 0) := by
      simpa only [norm_zero] using (hc2.continuousAt (x := (p₀, (0 : ℝ × ℝ))).tendsto)
    exact squeeze_zero (f := fun x : P × ℝ × ℝ ↦ dist (coneFun (Φ x.1) x.2) 0)
      (g := fun x : P × ℝ × ℝ ↦ ‖x.2‖) (fun _ ↦ dist_nonneg)
      (fun x ↦ by rw [dist_zero_right, norm_coneFun]) hlim
  · let D : Set (P × ℝ × ℝ) := univ ×ˢ {q : ℝ × ℝ | q ≠ 0}
    refine ContinuousOn.continuousAt ?_ ((isOpen_univ.prod isOpen_ne).mem_nhds ⟨trivial, hq⟩)
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : D.domRestrict (fun x : P × ℝ × ℝ ↦ coneFun (Φ x.1) x.2) = fun x ↦
        ‖x.val.2‖ •
          (Φ x.val.1 ⟨‖x.val.2‖⁻¹ • x.val.2, sphere_smul_inv_norm x.property.2⟩ : ℝ × ℝ) := by
      ext x <;> exact congrArg _ (by unfold coneFun; exact dite_eq_right x.property.2)
    rw [heq]
    have hfst : Continuous fun x : D ↦ x.val.1 := continuous_fst.comp continuous_subtypeVal
    have hsnd : Continuous fun x : D ↦ x.val.2 := continuous_snd.comp continuous_subtypeVal
    exact (continuous_norm.comp hsnd).smul (hc.comp (hfst.prodMk
      ((((continuous_norm.comp hsnd).inv₀ (fun x ↦ norm_ne_zero_iff.mpr x.property.2)).smul hsnd
        ).subtype_mk _)))

private lemma coneHomeomorph_cont (Φ : sphere (0 : ℝ × ℝ) 1 ≃ₜ sphere (0 : ℝ × ℝ) 1) :
    Continuous (fun p : closedBall (0 : ℝ × ℝ) 1 ↦ (⟨coneFun Φ p.val,
      by rw [mem_closedBall_zero_iff, norm_coneFun]; exact mem_closedBall_zero_iff.mp p.property⟩ :
        closedBall (0 : ℝ × ℝ) 1)) :=
  (((continuous_coneFun_param (P := Unit) (fun _ ↦ Φ) (continuous_subtypeVal.comp
    (Φ.continuous.comp continuous_snd))).comp (continuous_const (y := ()) |>.prodMk
    continuous_id)).comp continuous_subtypeVal).subtype_mk _

private def coneHomeomorph (Φ : sphere (0 : ℝ × ℝ) 1 ≃ₜ sphere (0 : ℝ × ℝ) 1) :
    closedBall (0 : ℝ × ℝ) 1 ≃ₜ closedBall (0 : ℝ × ℝ) 1 where
  toFun p := ⟨coneFun Φ p.val,
    by rw [mem_closedBall_zero_iff, norm_coneFun]; exact mem_closedBall_zero_iff.mp p.property⟩
  invFun q := ⟨coneFun Φ.symm q.val,
    by rw [mem_closedBall_zero_iff, norm_coneFun]; exact mem_closedBall_zero_iff.mp q.property⟩
  left_inv p := Subtype.ext (coneFun_left_inv Φ p.val)
  right_inv q := Subtype.ext (coneFun_left_inv Φ.symm q.val)
  continuous_toFun := coneHomeomorph_cont Φ
  continuous_invFun := coneHomeomorph_cont Φ.symm

private lemma coneHomeomorph_apply_sphere (Φ : sphere (0 : ℝ × ℝ) 1 ≃ₜ sphere (0 : ℝ × ℝ) 1)
    {p : ℝ × ℝ} (hp : p ∈ sphere (0 : ℝ × ℝ) 1) :
    (coneHomeomorph Φ ⟨p, sphere_subset_closedBall hp⟩ : ℝ × ℝ) = (Φ ⟨p, hp⟩ : ℝ × ℝ) := by
  have hp0 : p ≠ 0 := fun h0 ↦ by subst h0; simp at hp
  have hn : ‖p‖ = 1 := mem_sphere_zero_iff_norm.mp hp
  change coneFun Φ p = (Φ ⟨p, hp⟩ : ℝ × ℝ); simp only [coneFun, hp0, ↓reduceDIte]
  rw [show (⟨‖p‖⁻¹ • p, sphere_smul_inv_norm hp0⟩ : sphere (0 : ℝ × ℝ) 1) = ⟨p, hp⟩ from
    Subtype.ext (by simp [hn]), hn, one_smul]

private def unitSquareToClosedBall :
    unitInterval × unitInterval ≃ₜ closedBall (0 : ℝ × ℝ) 1 where
  toFun p := ⟨(2 * p.1.val - 1, 2 * p.2.val - 1), (mem_closedBall_prod_iff _).mpr
    ⟨⟨by linarith [p.1.property.1], by linarith [p.1.property.2]⟩,
     ⟨by linarith [p.2.property.1], by linarith [p.2.property.2]⟩⟩⟩
  invFun q :=
    (⟨(q.val.1 + 1) / 2, by linarith [((mem_closedBall_prod_iff q.val).mp q.property).1.1],
        by linarith [((mem_closedBall_prod_iff q.val).mp q.property).1.2]⟩,
     ⟨(q.val.2 + 1) / 2, by linarith [((mem_closedBall_prod_iff q.val).mp q.property).2.1],
        by linarith [((mem_closedBall_prod_iff q.val).mp q.property).2.2]⟩)
  left_inv _ := Prod.ext (Subtype.ext (by ring)) (Subtype.ext (by ring))
  right_inv _ := Subtype.ext (Prod.ext (by ring) (by ring))
  continuous_toFun :=
    (((continuous_const.mul (continuous_subtypeVal.comp continuous_fst)).sub
      continuous_const).prodMk ((continuous_const.mul
      (continuous_subtypeVal.comp continuous_snd)).sub continuous_const)).subtype_mk _
  continuous_invFun :=
    ((((continuous_fst.comp continuous_subtypeVal).add continuous_const).div_const 2).subtype_mk
      _).prodMk ((((continuous_snd.comp continuous_subtypeVal).add continuous_const).div_const
      2).subtype_mk _)

private def innerAbsorbZeroPQ (p q : ℝ) (hp : p ∈ Ioo (0 : ℝ) 3) (hq : q ∈ Ioo (0 : ℝ) 3) :
    unitInterval × unitInterval ≃ₜ unitInterval × unitInterval :=
  unitSquareToClosedBall.trans
    ((coneHomeomorph (bdyAbsorbZeroPQ p q hp hq)).trans unitSquareToClosedBall.symm)

private lemma innerAbsorbZeroPQ_symm (p q : ℝ) (hp : p ∈ Ioo (0 : ℝ) 3) (hq : q ∈ Ioo (0 : ℝ) 3) :
    (innerAbsorbZeroPQ p q hp hq).symm = innerAbsorbZeroPQ q p hq hp := by
  ext1 x; change unitSquareToClosedBall.symm (coneHomeomorph (bdyAbsorbZeroPQ p q hp hq).symm
    (unitSquareToClosedBall x)) = _
  rw [bdyAbsorbZeroPQ_symm]; rfl

private lemma innerAbsorbZeroPQ_apply_one (p q : ℝ) (hp : p ∈ Ioo (0 : ℝ) 3)
    (hq : q ∈ Ioo (0 : ℝ) 3) (y : unitInterval) : innerAbsorbZeroPQ p q hp hq (1, y) = (1, y) := by
  let wy : Icc (-1 : ℝ) 1 := ⟨2 * y.val - 1, by linarith [y.property.1], by linarith [y.property.2]⟩
  have hpt : (unitSquareToClosedBall (1, y) : ℝ × ℝ) = (1, wy.val) := by
    change (2 * ((1 : unitInterval) : ℝ) - 1, wy.val) = (1, wy.val); norm_num
  have hsphere : (1, wy.val) ∈ sphere (0 : ℝ × ℝ) 1 := by
    rw [mem_sphere_prod_iff]; simp [max_eq_left (abs_le.mpr wy.property)]
  have hcone : (coneHomeomorph (bdyAbsorbZeroPQ p q hp hq)
      (unitSquareToClosedBall (1, y)) : ℝ × ℝ) = (1, wy.val) := by
    rw [show unitSquareToClosedBall (1, y) = ⟨(1, wy.val), sphere_subset_closedBall hsphere⟩ from
        Subtype.ext hpt, coneHomeomorph_apply_sphere _ hsphere]
    exact congrArg Subtype.val (glueClosedId_apply_right isClosed_arcSet isClosed_rightEdgeSet
      arcSet_union_rightEdgeSet _ _ (show (⟨(1, wy.val), hsphere⟩ : sphere (0 : ℝ × ℝ) 1) ∈
      rightEdgeSet from rfl))
  change unitSquareToClosedBall.symm
      (coneHomeomorph (bdyAbsorbZeroPQ p q hp hq) (unitSquareToClosedBall (1, y))) = (1, y)
  rw [show coneHomeomorph (bdyAbsorbZeroPQ p q hp hq) (unitSquareToClosedBall (1, y)) =
      unitSquareToClosedBall (1, y) from Subtype.ext (hcone.trans hpt.symm),
    unitSquareToClosedBall.symm_apply_apply]

private lemma innerAbsorbZeroPQ_self (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 3) :
    innerAbsorbZeroPQ p p hp hp = Homeomorph.refl _ := by
  ext1 x; change unitSquareToClosedBall.symm
    (coneHomeomorph (bdyAbsorbZeroPQ p p hp hp) (unitSquareToClosedBall x)) = x
  rw [bdyAbsorbZeroPQ_self]
  have hcone : coneHomeomorph (Homeomorph.refl _) (unitSquareToClosedBall x) =
      unitSquareToClosedBall x := by
    ext1; change coneFun (Homeomorph.refl _) (unitSquareToClosedBall x).val = _
    by_cases hx : (unitSquareToClosedBall x : ℝ × ℝ) = 0 <;> simp [coneFun, hx]
  rw [hcone, unitSquareToClosedBall.symm_apply_apply]

private lemma innerAbsorbZero_apply_zero (v₀ : unitInterval) :
    let w₀ : Icc (-1 : ℝ) 1 :=
        ⟨2 * v₀.val - 1, by linarith [v₀.property.1], by linarith [v₀.property.2]⟩
    innerAbsorbZeroPQ ((3 - w₀.val) / 2) (5 / 2) (midParam_mem_Ioo w₀) fiveHalf_mem_Ioo (0, v₀) =
      (⟨1 / 2, by norm_num, by norm_num⟩, 0) := by
  intro w₀
  have hpt : (unitSquareToClosedBall (0, v₀) : ℝ × ℝ) = (-1, w₀.val) := by
    change (2 * ((0 : unitInterval) : ℝ) - 1, w₀.val) = (-1, w₀.val); norm_num
  have hsphere : (-1, w₀.val) ∈ sphere (0 : ℝ × ℝ) 1 := by
    rw [mem_sphere_prod_iff]; simp [max_eq_left (abs_le.mpr w₀.property)]
  have hcone : (coneHomeomorph (bdyAbsorbZeroPQ ((3 - w₀.val) / 2) (5 / 2)
      (midParam_mem_Ioo w₀) fiveHalf_mem_Ioo) (unitSquareToClosedBall (0, v₀)) : ℝ × ℝ) =
      (0, -1) := by
    rw [show unitSquareToClosedBall (0, v₀) = ⟨(-1, w₀.val), sphere_subset_closedBall hsphere⟩ from
        Subtype.ext hpt, coneHomeomorph_apply_sphere _ hsphere]
    have hp_arc : (⟨(-1, w₀.val), hsphere⟩ : sphere (0 : ℝ × ℝ) 1) ∈ arcSet := Or.inr (Or.inl rfl)
    rw [bdyAbsorbZeroPQ, glueClosedId_apply_left isClosed_arcSet isClosed_rightEdgeSet
      arcSet_union_rightEdgeSet _ _ hp_arc, show (⟨⟨(-1, w₀.val), hsphere⟩, hp_arc⟩ : arcSet) =
        arcHomeomorph ⟨(3 -
            w₀.val) / 2, by linarith [w₀.property.2], by linarith [w₀.property.1]⟩ from
        Subtype.ext (Subtype.ext (arcHomeomorph_mid w₀.property).symm)]
    dsimp only [bdyArcHomeoPQ, Homeomorph.trans_apply]; rw [arcHomeomorph.symm_apply_apply]
    rw [show iccPwlShift 0 3 ((3 - w₀.val) / 2) (5 / 2) (midParam_mem_Ioo w₀) fiveHalf_mem_Ioo
      ⟨(3 - w₀.val) / 2, by linarith [w₀.property.2], by linarith [w₀.property.1]⟩ =
      ⟨5 / 2, by norm_num, by norm_num⟩ from
      Subtype.ext (iccPwlShift_apply_mid 0 3 _ _ (midParam_mem_Ioo w₀) fiveHalf_mem_Ioo)]
    classical
    change arcParamFun (5 / 2) = (0, -1)
    rw [arcParamFun, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]; norm_num
  change unitSquareToClosedBall.symm (coneHomeomorph _ (unitSquareToClosedBall (0, v₀))) = _
  rw [show coneHomeomorph (bdyAbsorbZeroPQ ((3 - w₀.val) / 2) (5 / 2) (midParam_mem_Ioo w₀)
      fiveHalf_mem_Ioo) (unitSquareToClosedBall (0, v₀)) = ⟨(0, -1), (mem_closedBall_prod_iff
      (0, -1)).mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩ from
      Subtype.ext hcone]
  ext <;> simp [unitSquareToClosedBall]

private def stripLeftSet (δ : ℝ) : Set (unitInterval × unitInterval) := {p | (p.1 : ℝ) ≤ δ}
private def stripRightSet (δ : ℝ) : Set (unitInterval × unitInterval) := {p | δ ≤ (p.1 : ℝ)}

private lemma isClosed_stripLeftSet (δ : ℝ) : IsClosed (stripLeftSet δ) :=
  isClosed_Iic.preimage (continuous_subtypeVal.comp continuous_fst)

private lemma isClosed_stripRightSet (δ : ℝ) : IsClosed (stripRightSet δ) :=
  isClosed_Ici.preimage (continuous_subtypeVal.comp continuous_fst)

private lemma stripLeftSet_union_right (δ : ℝ) : stripLeftSet δ ∪ stripRightSet δ = univ := by
  ext z; simpa [stripLeftSet, stripRightSet] using le_total (z.1 : ℝ) δ

private def stripLeftScale (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ 1) :
    stripLeftSet δ ≃ₜ unitInterval × unitInterval where
  toFun p := (⟨(p.val.1 : ℝ) / δ, div_nonneg p.val.1.property.1 hδ.1.le,
      (div_le_one hδ.1).mpr p.property⟩, p.val.2)
  invFun q := ⟨(⟨δ * (q.1 : ℝ), mul_nonneg hδ.1.le q.1.property.1,
      (mul_le_of_le_one_right hδ.1.le q.1.property.2).trans hδ.2⟩, q.2),
    mul_le_of_le_one_right hδ.1.le q.1.property.2⟩
  left_inv p := by ext <;> simp [mul_div_cancel₀ _ hδ.1.ne']
  right_inv q := by ext <;> simp [mul_div_cancel_left₀ _ hδ.1.ne']
  continuous_toFun :=
    (((continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)).div_const δ
      ).subtype_mk _).prodMk (continuous_snd.comp continuous_subtypeVal)
  continuous_invFun :=
    ((((continuous_const.mul (continuous_subtypeVal.comp continuous_fst)).subtype_mk _).prodMk
      continuous_snd).subtype_mk _)

private def stripLeftHomeoPQ (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ 1) (p q : ℝ) (hp : p ∈ Ioo (0 : ℝ) 3)
    (hq : q ∈ Ioo (0 : ℝ) 3) : stripLeftSet δ ≃ₜ stripLeftSet δ :=
  (stripLeftScale δ hδ).trans ((innerAbsorbZeroPQ p q hp hq).trans (stripLeftScale δ hδ).symm)

private lemma stripLeftHomeoPQ_fwd (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ 1) (p q : ℝ) (hp : p ∈ Ioo (0 : ℝ) 3)
    (hq : q ∈ Ioo (0 : ℝ) 3) (z : unitInterval × unitInterval) (hz1 : z ∈ stripLeftSet δ)
    (hz2 : z ∈ stripRightSet δ) :
    (stripLeftHomeoPQ δ hδ p q hp hq ⟨z, hz1⟩ : unitInterval × unitInterval) = z := by
  have hzeq : (z.1 : ℝ) = δ := le_antisymm hz1 hz2
  have hscale : stripLeftScale δ hδ ⟨z, hz1⟩ = (1, z.2) := by
    ext <;> simp [stripLeftScale, hzeq, div_self hδ.1.ne']
  dsimp only [stripLeftHomeoPQ, Homeomorph.trans_apply]
  rw [hscale, innerAbsorbZeroPQ_apply_one, ← hscale, (stripLeftScale δ hδ).symm_apply_apply]

private def stripAbsorbZeroPQ (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ 1) (p q : ℝ) (hp : p ∈ Ioo (0 : ℝ) 3)
    (hq : q ∈ Ioo (0 : ℝ) 3) : unitInterval × unitInterval ≃ₜ unitInterval × unitInterval :=
  glueClosedId (isClosed_stripLeftSet δ) (isClosed_stripRightSet δ) (stripLeftSet_union_right δ)
    (stripLeftHomeoPQ δ hδ p q hp hq) (stripLeftHomeoPQ_fwd δ hδ p q hp hq)

private lemma stripAbsorbZeroPQ_symm (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ 1) (p q : ℝ)
    (hp : p ∈ Ioo (0 : ℝ) 3) (hq : q ∈ Ioo (0 : ℝ) 3) :
    (stripAbsorbZeroPQ δ hδ p q hp hq).symm = stripAbsorbZeroPQ δ hδ q p hq hp := by
  unfold stripAbsorbZeroPQ
  rw [glueClosedId_symm (isClosed_stripLeftSet δ) (isClosed_stripRightSet δ)
    (stripLeftSet_union_right δ)]
  congr 1; ext1 z; simp [stripLeftHomeoPQ, innerAbsorbZeroPQ_symm]

private lemma stripAbsorbZeroPQ_apply_of_le (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ 1) (p q : ℝ)
    (hp : p ∈ Ioo (0 : ℝ) 3) (hq : q ∈ Ioo (0 : ℝ) 3) {z : unitInterval × unitInterval}
    (hz : δ ≤ (z.1 : ℝ)) : stripAbsorbZeroPQ δ hδ p q hp hq z = z :=
  glueClosedId_apply_right (isClosed_stripLeftSet δ) (isClosed_stripRightSet δ)
    (stripLeftSet_union_right δ) _ _ hz

private lemma abs_fst_stripAbsorbZeroPQ_sub_le (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ 1) (p q : ℝ)
    (hp : p ∈ Ioo (0 : ℝ) 3) (hq : q ∈ Ioo (0 : ℝ) 3) (z : unitInterval × unitInterval) :
    |((stripAbsorbZeroPQ δ hδ p q hp hq z).1 : ℝ) - (z.1 : ℝ)| ≤ δ := by
  by_cases hz : (z.1 : ℝ) ≤ δ
  · have hmem : stripAbsorbZeroPQ δ hδ p q hp hq z ∈ stripLeftSet δ := by
      unfold stripAbsorbZeroPQ
      rw [glueClosedId_apply_left (isClosed_stripLeftSet δ) (isClosed_stripRightSet δ)
        (stripLeftSet_union_right δ) _ _ hz]
      exact Subtype.prop _
    exact abs_le.mpr ⟨by linarith [(stripAbsorbZeroPQ δ hδ p q hp hq z).1.property.1, hz],
      by linarith [show ((stripAbsorbZeroPQ δ hδ p q hp hq z).1 : ℝ) ≤ δ from hmem, z.1.property.1]⟩
  · push Not at hz
    rw [stripAbsorbZeroPQ_apply_of_le δ hδ p q hp hq hz.le, sub_self, abs_zero]; exact hδ.1.le

private lemma stripAbsorbZeroPQ_eq_of_eq (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ 1) {p q q' : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 3) (hq : q ∈ Ioo (0 : ℝ) 3) (hq' : q' ∈ Ioo (0 : ℝ) 3) (h : q = q') :
    stripAbsorbZeroPQ δ hδ p q hp hq = stripAbsorbZeroPQ δ hδ p q' hp hq' := by
  subst h; rfl

private lemma continuous_bdyAbsorbZeroPQ_param :
    Continuous fun x : (Ioo (0 : ℝ) 3 × Ioo (0 : ℝ) 3) × sphere (0 : ℝ × ℝ) 1 ↦
      (bdyAbsorbZeroPQ x.1.1.val x.1.2.val x.1.1.property x.1.2.property x.2 : ℝ × ℝ) := by
  have hpwl : Continuous fun x : (Ioo (0 : ℝ) 3 × Ioo (0 : ℝ) 3) × arcSet ↦
      iccPwlShift 0 3 x.1.1.val x.1.2.val x.1.1.property x.1.2.property (arcHomeomorph.symm x.2) :=
    continuous_induced_rng.mpr <| (continuous_iccPwlShift_param 0 3).comp
      (continuous_fst.prodMk (arcHomeomorph.symm.continuous.comp continuous_snd))
  have harc : Continuous fun x : (Ioo (0 : ℝ) 3 × Ioo (0 : ℝ) 3) × arcSet ↦
      (bdyArcHomeoPQ x.1.1.val x.1.2.val x.1.1.property x.1.2.property x.2 : sphere
          (0 : ℝ × ℝ) 1) :=
    continuous_subtypeVal.comp (arcHomeomorph.continuous.comp hpwl)
  have h1 : Continuous fun x : (Ioo (0 : ℝ) 3 × Ioo (0 : ℝ) 3) × sphere (0 : ℝ × ℝ) 1 ↦
      bdyAbsorbZeroPQ x.1.1.val x.1.2.val x.1.1.property x.1.2.property x.2 :=
    continuous_glueClosedId_param (P := Ioo (0 : ℝ) 3 × Ioo (0 : ℝ) 3)
      isClosed_arcSet isClosed_rightEdgeSet arcSet_union_rightEdgeSet
      (fun pq ↦ bdyArcHomeoPQ pq.1.val pq.2.val pq.1.property pq.2.property)
      (fun pq ↦ bdyArcHomeoPQ_fwd pq.1.val pq.2.val pq.1.property pq.2.property) harc
  exact continuous_subtypeVal.comp h1

private lemma continuous_stripAbsorbZeroPQ_param (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ 1) :
    Continuous fun x : (Ioo (0 : ℝ) 3 × Ioo (0 : ℝ) 3) × (unitInterval × unitInterval) ↦
      stripAbsorbZeroPQ δ hδ x.1.1.val x.1.2.val x.1.1.property x.1.2.property x.2 := by
  have hcone := continuous_coneFun_param (P := Ioo (0 : ℝ) 3 × Ioo (0 : ℝ) 3)
    (fun pq ↦ bdyAbsorbZeroPQ pq.1.val pq.2.val pq.1.property pq.2.property)
    continuous_bdyAbsorbZeroPQ_param
  have hinner : Continuous fun x : (Ioo (0 : ℝ) 3 × Ioo (0 : ℝ) 3) × (unitInterval × unitInterval) ↦
      innerAbsorbZeroPQ x.1.1.val x.1.2.val x.1.1.property x.1.2.property x.2 :=
    unitSquareToClosedBall.symm.continuous.comp
      ((hcone.comp (continuous_fst.prodMk (continuous_subtypeVal.comp
        (unitSquareToClosedBall.continuous.comp continuous_snd)))).subtype_mk _)
  have hleft_inner := hinner.comp
    (continuous_fst.prodMk ((stripLeftScale δ hδ).continuous.comp continuous_snd))
  have hleft : Continuous fun x : (Ioo (0 : ℝ) 3 × Ioo (0 : ℝ) 3) × stripLeftSet δ ↦
      (stripLeftHomeoPQ δ hδ x.1.1.val x.1.2.val x.1.1.property x.1.2.property x.2 :
        unitInterval × unitInterval) := by
    have h2 := continuous_subtypeVal.comp ((stripLeftScale δ hδ).symm.continuous.comp hleft_inner)
    simpa only [stripLeftHomeoPQ, Homeomorph.trans_apply, Function.comp_def] using h2
  exact continuous_glueClosedId_param (P := Ioo (0 : ℝ) 3 × Ioo (0 : ℝ) 3)
    (isClosed_stripLeftSet δ) (isClosed_stripRightSet δ) (stripLeftSet_union_right δ)
    (fun pq ↦ stripLeftHomeoPQ δ hδ pq.1.val pq.2.val pq.1.property pq.2.property)
    (fun pq ↦ stripLeftHomeoPQ_fwd δ hδ pq.1.val pq.2.val pq.1.property pq.2.property) hleft

private lemma stripZeroHomotopyParam_mem_Ioo (v₀ s : unitInterval) :
    (1 - s.val) * ((3 - (2 * v₀.val - 1)) / 2) + s.val * (5 / 2) ∈ Ioo (0 : ℝ) 3 :=
  ⟨by nlinarith [v₀.property.2, s.property.1, s.property.2], by nlinarith [v₀.property.1,
      s.property.1, s.property.2]⟩

private lemma continuous_stripZeroHomotopyParam (v₀ : unitInterval) :
    Continuous fun s : unitInterval ↦
      (⟨(1 - s.val) * ((3 - (2 * v₀.val - 1)) / 2) + s.val * (5 / 2),
        stripZeroHomotopyParam_mem_Ioo v₀ s⟩ : Ioo (0 : ℝ) 3) :=
  (((continuous_const.sub continuous_subtypeVal).mul continuous_const).add
    (continuous_subtypeVal.mul continuous_const)).subtype_mk _

/-- Continuous-parameter isotopy from `Homeomorph.refl (unitInterval × unitInterval)` (at `s = 0`)
to `Homeomorph.stripAbsorbZero δ hδ v₀` (at `s = 1`), fixing `{p | δ ≤ (p.1 : ℝ)}` pointwise and
moving first coordinates by at most `δ`. -/
def stripAbsorbZeroHomotopy (s : unitInterval) (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ 1)
    (v₀ : unitInterval) : unitInterval × unitInterval ≃ₜ unitInterval × unitInterval :=
  let w₀ : Icc (-1 : ℝ) 1 :=
      ⟨2 * v₀.val - 1, by linarith [v₀.property.1], by linarith [v₀.property.2]⟩
  stripAbsorbZeroPQ δ hδ ((3 - w₀.val) / 2)
    ((1 - s.val) * ((3 - (2 * v₀.val - 1)) / 2) + s.val * (5 / 2))
    (midParam_mem_Ioo w₀) (stripZeroHomotopyParam_mem_Ioo v₀ s)

/-- **Zero-side strip boundary-absorption homeomorphism** on `unitInterval × unitInterval`: given
`0 < δ ≤ 1` and `v₀ : unitInterval`, moves `(0, v₀)` to `(⟨δ / 2, ...⟩, 0)` (first coordinate
strictly inside `(0, 1)`), fixes every point `(x, y)` with `δ ≤ (x : ℝ)`, and moves first
coordinates by at most `δ`. -/
def stripAbsorbZero (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ 1) (v₀ : unitInterval) :
    unitInterval × unitInterval ≃ₜ unitInterval × unitInterval :=
  stripAbsorbZeroHomotopy 1 δ hδ v₀

/-- At `s = 0`, `Homeomorph.stripAbsorbZeroHomotopy 0 δ hδ v₀` is the identity homeomorphism. -/
@[simp] theorem stripAbsorbZeroHomotopy_zero (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ 1) (v₀ : unitInterval) :
    stripAbsorbZeroHomotopy 0 δ hδ v₀ = Homeomorph.refl _ := by
  let w₀ : Icc (-1 : ℝ) 1 :=
      ⟨2 * v₀.val - 1, by linarith [v₀.property.1], by linarith [v₀.property.2]⟩
  have hEq : stripAbsorbZeroHomotopy 0 δ hδ v₀ =
      stripAbsorbZeroPQ δ hδ ((3 - w₀.val) / 2) ((3 - w₀.val) / 2)
        (midParam_mem_Ioo w₀) (midParam_mem_Ioo w₀) :=
    stripAbsorbZeroPQ_eq_of_eq δ hδ (midParam_mem_Ioo w₀) _ (midParam_mem_Ioo w₀)
      (by change (1 - (0 : ℝ)) * ((3 - (2 * v₀.val - 1)) / 2) + 0 * (5 / 2) = _; ring)
  rw [hEq]; ext1 z
  by_cases hz : (z.1 : ℝ) ≤ δ
  · have hz' : z ∈ stripLeftSet δ := hz
    unfold stripAbsorbZeroPQ
    rw [glueClosedId_apply_left (isClosed_stripLeftSet δ) (isClosed_stripRightSet δ)
      (stripLeftSet_union_right δ) _ _ hz']
    dsimp only [stripLeftHomeoPQ, Homeomorph.trans_apply]
    rw [innerAbsorbZeroPQ_self, Homeomorph.refl_apply]
    exact congrArg Subtype.val ((stripLeftScale δ hδ).symm_apply_apply ⟨z, hz'⟩)
  · push Not at hz; exact stripAbsorbZeroPQ_apply_of_le δ hδ _ _ _ _ hz.le

/-- At `s = 1`, `Homeomorph.stripAbsorbZeroHomotopy 1 δ hδ v₀` equals
`Homeomorph.stripAbsorbZero δ hδ v₀`. -/
@[simp] theorem stripAbsorbZeroHomotopy_one (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ 1) (v₀ : unitInterval) :
    stripAbsorbZeroHomotopy 1 δ hδ v₀ = stripAbsorbZero δ hδ v₀ := by unfold stripAbsorbZero; rfl

/-- `Homeomorph.stripAbsorbZeroHomotopy s δ hδ v₀` fixes every point with `δ ≤ (p.1 : ℝ)`. -/
theorem stripAbsorbZeroHomotopy_apply_of_le (s : unitInterval) (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ 1)
    (v₀ : unitInterval) {p : unitInterval × unitInterval} (hp : δ ≤ (p.1 : ℝ)) :
    stripAbsorbZeroHomotopy s δ hδ v₀ p = p :=
  stripAbsorbZeroPQ_apply_of_le δ hδ _ _ _ _ hp

/-- First-coordinate displacement of `Homeomorph.stripAbsorbZeroHomotopy s δ hδ v₀` is bounded by
`δ`. -/
theorem abs_fst_stripAbsorbZeroHomotopy_sub_le (s : unitInterval) (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ 1)
    (v₀ : unitInterval) (p : unitInterval × unitInterval) :
    |((stripAbsorbZeroHomotopy s δ hδ v₀ p).1 : ℝ) - (p.1 : ℝ)| ≤ δ :=
  abs_fst_stripAbsorbZeroPQ_sub_le δ hδ _ _ _ _ p

/-- Joint continuity of `(s, p) ↦ Homeomorph.stripAbsorbZeroHomotopy s δ hδ v₀ p` on
`unitInterval × (unitInterval × unitInterval)`. -/
theorem continuous_stripAbsorbZeroHomotopy_uncurry (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ 1)
    (v₀ : unitInterval) :
    Continuous fun x : unitInterval × (unitInterval × unitInterval) ↦
      stripAbsorbZeroHomotopy x.1 δ hδ v₀ x.2 := by
  let w₀ : Icc (-1 : ℝ) 1 :=
      ⟨2 * v₀.val - 1, by linarith [v₀.property.1], by linarith [v₀.property.2]⟩
  let g : unitInterval × (unitInterval × unitInterval) →
      (Ioo (0 : ℝ) 3 × Ioo (0 : ℝ) 3) × (unitInterval × unitInterval) :=
    fun x ↦ ((⟨(3 - w₀.val) / 2, midParam_mem_Ioo w₀⟩,
      ⟨(1 - x.1.val) * ((3 - (2 * v₀.val - 1)) / 2) + x.1.val * (5 / 2),
        stripZeroHomotopyParam_mem_Ioo v₀ x.1⟩), x.2)
  have hg : Continuous g :=
    (continuous_const.prodMk ((continuous_stripZeroHomotopyParam v₀).comp continuous_fst)).prodMk
      continuous_snd
  simpa only [g, Function.comp_def, stripAbsorbZeroHomotopy] using
    (continuous_stripAbsorbZeroPQ_param δ hδ).comp hg

/-- Joint continuity of `(s, p) ↦ (Homeomorph.stripAbsorbZeroHomotopy s δ hδ v₀).symm p` on
`unitInterval × (unitInterval × unitInterval)`. -/
theorem continuous_stripAbsorbZeroHomotopy_symm_uncurry (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ 1)
    (v₀ : unitInterval) :
    Continuous fun x : unitInterval × (unitInterval × unitInterval) ↦
      (stripAbsorbZeroHomotopy x.1 δ hδ v₀).symm x.2 := by
  let w₀ : Icc (-1 : ℝ) 1 :=
      ⟨2 * v₀.val - 1, by linarith [v₀.property.1], by linarith [v₀.property.2]⟩
  let g : unitInterval × (unitInterval × unitInterval) →
      (Ioo (0 : ℝ) 3 × Ioo (0 : ℝ) 3) × (unitInterval × unitInterval) :=
    fun x ↦ ((⟨(1 - x.1.val) * ((3 - (2 * v₀.val - 1)) / 2) + x.1.val * (5 / 2),
        stripZeroHomotopyParam_mem_Ioo v₀ x.1⟩,
      ⟨(3 - w₀.val) / 2, midParam_mem_Ioo w₀⟩), x.2)
  have hg : Continuous g :=
    (((continuous_stripZeroHomotopyParam v₀).comp continuous_fst).prodMk continuous_const).prodMk
      continuous_snd
  have hfun : (fun x : unitInterval × (unitInterval × unitInterval) ↦
        (stripAbsorbZeroHomotopy x.1 δ hδ v₀).symm x.2) =
      (fun y ↦ stripAbsorbZeroPQ δ hδ y.1.1.val y.1.2.val y.1.1.property y.1.2.property y.2) ∘ g :=
    funext fun x ↦ by
      dsimp only [g, Function.comp_apply]; rw [stripAbsorbZeroHomotopy, stripAbsorbZeroPQ_symm]
  rw [hfun]; exact (continuous_stripAbsorbZeroPQ_param δ hδ).comp hg

/-- `Homeomorph.stripAbsorbZero δ hδ v₀` fixes every point with `δ ≤ (p.1 : ℝ)`. -/
theorem stripAbsorbZero_apply_of_le (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ 1) (v₀ : unitInterval)
    {p : unitInterval × unitInterval} (hp : δ ≤ (p.1 : ℝ)) : stripAbsorbZero δ hδ v₀ p = p :=
  stripAbsorbZeroHomotopy_apply_of_le 1 δ hδ v₀ hp

/-- First-coordinate displacement of `Homeomorph.stripAbsorbZero δ hδ v₀` is bounded by `δ`. -/
theorem abs_fst_stripAbsorbZero_sub_le (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ 1) (v₀ : unitInterval)
    (p : unitInterval × unitInterval) : |((stripAbsorbZero δ hδ v₀ p).1 : ℝ) - (p.1 : ℝ)| ≤ δ :=
  abs_fst_stripAbsorbZeroHomotopy_sub_le 1 δ hδ v₀ p

/-- `Homeomorph.stripAbsorbZero δ hδ v₀` maps `(0, v₀)` to `(⟨δ / 2, ...⟩, 0)`. -/
@[simp, grind =] theorem stripAbsorbZero_apply_zero (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ 1)
    (v₀ : unitInterval) :
    stripAbsorbZero δ hδ v₀ (0, v₀) = (⟨δ / 2, by linarith [hδ.1], by linarith [hδ.2]⟩, 0) := by
  let w₀ : Icc (-1 : ℝ) 1 :=
      ⟨2 * v₀.val - 1, by linarith [v₀.property.1], by linarith [v₀.property.2]⟩
  have hEq : stripAbsorbZero δ hδ v₀ = stripAbsorbZeroPQ δ hδ ((3 - w₀.val) / 2) (5 / 2)
      (midParam_mem_Ioo w₀) fiveHalf_mem_Ioo :=
    stripAbsorbZeroPQ_eq_of_eq δ hδ (midParam_mem_Ioo w₀) _ fiveHalf_mem_Ioo
      (by change (1 - (1 : ℝ)) * ((3 - (2 * v₀.val - 1)) / 2) + 1 * (5 / 2) = _; ring)
  have hp : ((0, v₀) : unitInterval × unitInterval) ∈ stripLeftSet δ := hδ.1.le
  rw [hEq]; unfold stripAbsorbZeroPQ
  rw [glueClosedId_apply_left (isClosed_stripLeftSet δ) (isClosed_stripRightSet δ)
    (stripLeftSet_union_right δ) _ _ hp]
  have hscale : stripLeftScale δ hδ ⟨(0, v₀), hp⟩ = (0, v₀) := by ext <;> simp [stripLeftScale]
  dsimp only [stripLeftHomeoPQ, Homeomorph.trans_apply]; rw [hscale, innerAbsorbZero_apply_zero]
  ext <;> [simp [stripLeftScale, div_eq_mul_inv]; rfl]

/-- Real coercion of the first coordinate of `Homeomorph.stripAbsorbZero δ hδ v₀ (0, v₀)` equals
`δ / 2`. -/
theorem coe_fst_stripAbsorbZero_apply_zero (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ 1) (v₀ : unitInterval) :
    ((stripAbsorbZero δ hδ v₀ (0, v₀)).1 : ℝ) = δ / 2 := by rw [stripAbsorbZero_apply_zero]

/-- The first coordinate of `Homeomorph.stripAbsorbZero δ hδ v₀ (0, v₀)` lies in `Set.Ioo 0 1`. -/
theorem stripAbsorbZero_apply_zero_fst_mem_Ioo (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ 1) (v₀ : unitInterval) :
    ((stripAbsorbZero δ hδ v₀ (0, v₀)).1 : ℝ) ∈ Ioo 0 1 := by
  rw [coe_fst_stripAbsorbZero_apply_zero]; exact ⟨by linarith [hδ.1], by linarith [hδ.2]⟩

/-- **One-side strip boundary-absorption homeomorphism** on `unitInterval × unitInterval`:
conjugate of `stripAbsorbZero δ hδ v₀` by `unitInterval.symm` on the first coordinate. It moves
`(1, v₀)` to `(⟨1 - δ / 2, ...⟩, 0)` (first coordinate strictly inside `(0, 1)`), fixes every point
`(x, y)` with `(x : ℝ) ≤ 1 - δ`, and moves first coordinates by at most `δ`. -/
@[expose] def stripAbsorbOne (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ 1) (v₀ : unitInterval) :
    unitInterval × unitInterval ≃ₜ unitInterval × unitInterval :=
  let swap := unitInterval.symmHomeomorph.prodCongr (Homeomorph.refl unitInterval)
  swap.symm.trans ((stripAbsorbZero δ hδ v₀).trans swap)

/-- Definitional unfolding of `Homeomorph.stripAbsorbOne`. -/
theorem stripAbsorbOne_def (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ 1) (v₀ : unitInterval) :
    stripAbsorbOne δ hδ v₀ =
      (unitInterval.symmHomeomorph.prodCongr (Homeomorph.refl unitInterval)).symm.trans
        ((stripAbsorbZero δ hδ v₀).trans
          (unitInterval.symmHomeomorph.prodCongr (Homeomorph.refl unitInterval))) := rfl

/-- Pointwise evaluation of `Homeomorph.stripAbsorbOne`. -/
@[simp, grind =] theorem stripAbsorbOne_apply (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ 1) (v₀ : unitInterval)
    (p : unitInterval × unitInterval) :
    stripAbsorbOne δ hδ v₀ p =
      (unitInterval.symm (stripAbsorbZero δ hδ v₀ (unitInterval.symm p.1, p.2)).1,
        (stripAbsorbZero δ hδ v₀ (unitInterval.symm p.1, p.2)).2) := rfl

/-- `Homeomorph.stripAbsorbOne δ hδ v₀` fixes every point with `(p.1 : ℝ) ≤ 1 - δ`. -/
theorem stripAbsorbOne_apply_of_le (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ 1) (v₀ : unitInterval)
    {p : unitInterval × unitInterval} (hp : (p.1 : ℝ) ≤ 1 - δ) :
    stripAbsorbOne δ hδ v₀ p = p := by
  have hsymm : δ ≤ (unitInterval.symm p.1 : ℝ) := by rw [unitInterval.coe_symm_eq]; linarith
  rw [stripAbsorbOne_apply, stripAbsorbZero_apply_of_le δ hδ v₀ hsymm]; ext <;> simp

/-- First-coordinate displacement of `Homeomorph.stripAbsorbOne δ hδ v₀` is bounded by `δ`. -/
theorem abs_fst_stripAbsorbOne_sub_le (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ 1) (v₀ : unitInterval)
    (p : unitInterval × unitInterval) :
    |((stripAbsorbOne δ hδ v₀ p).1 : ℝ) - (p.1 : ℝ)| ≤ δ := by
  rw [stripAbsorbOne_apply, unitInterval.coe_symm_eq]
  rw [show (1 - ((stripAbsorbZero δ hδ v₀ (unitInterval.symm p.1, p.2)).1 : ℝ)) - (p.1 : ℝ) =
      -(((stripAbsorbZero δ hδ v₀ (unitInterval.symm p.1, p.2)).1 : ℝ) -
        (unitInterval.symm p.1 : ℝ)) by rw [unitInterval.coe_symm_eq]; ring, abs_neg]
  exact abs_fst_stripAbsorbZero_sub_le δ hδ v₀ (unitInterval.symm p.1, p.2)

/-- `Homeomorph.stripAbsorbOne δ hδ v₀` maps `(1, v₀)` to `(⟨1 - δ / 2, ...⟩, 0)`. -/
@[grind =] theorem stripAbsorbOne_apply_one (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ 1) (v₀ : unitInterval) :
    stripAbsorbOne δ hδ v₀ (1, v₀) =
      (⟨1 - δ / 2, by linarith [hδ.2], by linarith [hδ.1]⟩, 0) := by
  rw [stripAbsorbOne_apply, unitInterval.symm_one, stripAbsorbZero_apply_zero]; ext <;> simp

/-- Real coercion of the first coordinate of `Homeomorph.stripAbsorbOne δ hδ v₀ (1, v₀)`. -/
theorem coe_fst_stripAbsorbOne_apply_one (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ 1) (v₀ : unitInterval) :
    ((stripAbsorbOne δ hδ v₀ (1, v₀)).1 : ℝ) = 1 - δ / 2 := by rw [stripAbsorbOne_apply_one]

/-- The first coordinate of `Homeomorph.stripAbsorbOne δ hδ v₀ (1, v₀)` lies in `Set.Ioo 0 1`. -/
theorem stripAbsorbOne_apply_one_fst_mem_Ioo (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ 1) (v₀ : unitInterval) :
    ((stripAbsorbOne δ hδ v₀ (1, v₀)).1 : ℝ) ∈ Ioo 0 1 := by
  rw [coe_fst_stripAbsorbOne_apply_one]; exact ⟨by linarith [hδ.2], by linarith [hδ.1]⟩

end StripAbsorption

/-! ### 3. Two-Coordinate Homeomorphisms on the Hilbert Cube -/

section HilbertCubeLift

open TopologicalSpace

private lemma continuous_twoCoordMap (i j : ℕ)
    (φ : unitInterval × unitInterval ≃ₜ unitInterval × unitInterval) :
    Continuous (fun z : HilbertCube ↦ fun k : ℕ ↦
      if k = i then (φ (z i, z j)).1 else if k = j then (φ (z i, z j)).2 else z k) :=
  continuous_pi fun k ↦ by
    by_cases hki : k = i
    · subst hki; simp only [↓reduceIte]
      exact continuous_fst.comp
        (φ.continuous.comp ((continuous_apply k).prodMk (continuous_apply j)))
    · by_cases hkj : k = j
      · subst hkj; simp only [hki, ↓reduceIte]
        exact continuous_snd.comp
          (φ.continuous.comp ((continuous_apply i).prodMk (continuous_apply k)))
      · simp only [hki, hkj, ↓reduceIte]; exact continuous_apply k

/-- Lift a homeomorphism `φ : unitInterval × unitInterval ≃ₜ unitInterval × unitInterval` to a
self-homeomorphism of `TopologicalSpace.HilbertCube` acting on two distinct coordinates `i ≠ j`
and fixing all other coordinates. -/
def twoCoordHomeomorph (i j : ℕ) (hij : i ≠ j)
    (φ : unitInterval × unitInterval ≃ₜ unitInterval × unitInterval) :
    HilbertCube ≃ₜ HilbertCube where
  toFun z k := if k = i then (φ (z i, z j)).1 else if k = j then (φ (z i, z j)).2 else z k
  invFun z k :=
    if k = i then (φ.symm (z i, z j)).1 else if k = j then (φ.symm (z i, z j)).2 else z k
  left_inv z := by
    ext1 k
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, hij.symm]
  right_inv z := by
    ext1 k
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, hij.symm]
  continuous_toFun := continuous_twoCoordMap i j φ
  continuous_invFun := continuous_twoCoordMap i j φ.symm

/-- Evaluation of `Homeomorph.twoCoordHomeomorph` at the first coordinate `i`. -/
@[simp, grind =] theorem twoCoordHomeomorph_apply_fst (i j : ℕ) (hij : i ≠ j)
    (φ : unitInterval × unitInterval ≃ₜ unitInterval × unitInterval) (z : HilbertCube) :
    twoCoordHomeomorph i j hij φ z i = (φ (z i, z j)).1 := by
  change (if i = i then (φ (z i, z j)).1 else if i = j then (φ (z i, z j)).2 else z i) = _; simp

/-- Evaluation of `Homeomorph.twoCoordHomeomorph` at the second coordinate `j`. -/
@[simp, grind =] theorem twoCoordHomeomorph_apply_snd (i j : ℕ) (hij : i ≠ j)
    (φ : unitInterval × unitInterval ≃ₜ unitInterval × unitInterval) (z : HilbertCube) :
    twoCoordHomeomorph i j hij φ z j = (φ (z i, z j)).2 := by
  change (if j = i then (φ (z i, z j)).1 else if j = j then (φ (z i, z j)).2 else z j) = _
  simp [hij.symm]

/-- `Homeomorph.twoCoordHomeomorph` fixes every coordinate `k` distinct from both `i` and `j`. -/
@[simp, grind =] theorem twoCoordHomeomorph_apply_of_ne (i j : ℕ) (hij : i ≠ j)
    (φ : unitInterval × unitInterval ≃ₜ unitInterval × unitInterval) (z : HilbertCube) {k : ℕ}
    (hki : k ≠ i) (hkj : k ≠ j) : twoCoordHomeomorph i j hij φ z k = z k := by
  change (if k = i then (φ (z i, z j)).1 else if k = j then (φ (z i, z j)).2 else z k) = _
  simp [hki, hkj]

/-- Inversion commutes with `Homeomorph.twoCoordHomeomorph`. -/
@[simp] theorem twoCoordHomeomorph_symm (i j : ℕ) (hij : i ≠ j)
    (φ : unitInterval × unitInterval ≃ₜ unitInterval × unitInterval) :
    (twoCoordHomeomorph i j hij φ).symm = twoCoordHomeomorph i j hij φ.symm := by
  ext1 z; rfl

end HilbertCubeLift

end Homeomorph

/-! ### 4. Keller--Fort Homogeneity of `HilbertCube` and Infinite Tychonoff Cubes -/

namespace TopologicalSpace

section HilbertCubeHomogeneous

open scoped PiCountable Cardinal

private lemma dist_twoCoordHomeomorph_le {i j : ℕ} (hij : i ≠ j)
    {φ : unitInterval × unitInterval ≃ₜ unitInterval × unitInterval} {δ : ℝ}
    (hδ : ∀ p, |((φ p).1 : ℝ) - (p.1 : ℝ)| ≤ δ) (z : HilbertCube) :
    dist (Homeomorph.twoCoordHomeomorph i j hij φ z) z ≤ δ + (2⁻¹ : ℝ) ^ j := by
  rw [PiCountable.dist_eq_tsum]
  have hsum : (∑' k : ℕ, min ((2⁻¹ : ℝ) ^ Encodable.encode k)
      (dist (Homeomorph.twoCoordHomeomorph i j hij φ z k) (z k))) =
      ∑ k ∈ ({i, j} : Finset ℕ), min ((2⁻¹ : ℝ) ^ Encodable.encode k)
        (dist (Homeomorph.twoCoordHomeomorph i j hij φ z k) (z k)) := by
    refine tsum_eq_sum fun k hk ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [Homeomorph.twoCoordHomeomorph_apply_of_ne i j hij φ z hk.1 hk.2, dist_self,
      min_eq_right (by positivity)]
  rw [hsum, Finset.sum_pair hij, Homeomorph.twoCoordHomeomorph_apply_fst,
    Homeomorph.twoCoordHomeomorph_apply_snd]
  have h1 : min ((2⁻¹ : ℝ) ^ Encodable.encode i) (dist (φ (z i, z j)).1 (z i)) ≤ δ :=
    (min_le_right _ _).trans (by
      simpa only [Subtype.dist_eq, Real.dist_eq] using hδ (z i, z j))
  have h2 : min ((2⁻¹ : ℝ) ^ Encodable.encode j) (dist (φ (z i, z j)).2 (z j)) ≤ (2⁻¹ : ℝ) ^ j :=
    (min_le_left _ _).trans (by simp)
  exact add_le_add h1 h2

/-- **Boundary absorption into the pseudo-interior**: for every point `p : HilbertCube`, there
exists a self-homeomorphism `H : HilbertCube ≃ₜ HilbertCube` carrying `p` into
`TopologicalSpace.hilbertCubePseudoInterior`. -/
theorem exists_homeomorph_hilbertCube_mem_pseudoInterior (p : HilbertCube) :
    ∃ H : HilbertCube ≃ₜ HilbertCube, H p ∈ hilbertCubePseudoInterior := by
  let P : ℕ → (HilbertCube ≃ₜ HilbertCube) → (HilbertCube ≃ₜ HilbertCube) → Prop :=
    fun n H h ↦ (((h (H p)) n : ℝ) ∈ Ioo 0 1) ∧ (∀ k < n, ∀ z : HilbertCube, h z k = z k)
  have hstep : ∀ (n : ℕ) (H : HilbertCube ≃ₜ HilbertCube) {η : ℝ}, 0 < η →
      ∃ h : HilbertCube ≃ₜ HilbertCube, (∀ z, dist (h z) z ≤ η) ∧ P n H h := by
    intro n H η hη
    by_cases ht : ((H p n : unitInterval) : ℝ) ∈ Ioo 0 1
    · exact ⟨Homeomorph.refl HilbertCube, fun z ↦ by simp [hη.le], ht, fun _ _ _ ↦ rfl⟩
    · have h01 : (H p n : ℝ) = 0 ∨ (H p n : ℝ) = 1 := by
        rw [mem_Ioo] at ht
        exact (eq_or_lt_of_le (H p n).property.1).elim (fun h ↦ Or.inl h.symm) fun hlt ↦
          Or.inr (le_antisymm (H p n).property.2 (not_lt.mp fun hlt1 ↦ ht ⟨hlt, hlt1⟩))
      let δ : ℝ := min (η / 2) 1
      have hδ : 0 < δ ∧ δ ≤ 1 := ⟨lt_min (half_pos hη) one_pos, min_le_right _ _⟩
      obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (half_pos hη) (by norm_num : (2⁻¹ : ℝ) < 1)
      let N : ℕ := max (n + 1) N₀
      have hnN : n ≠ N := by omega
      have hN_pow : (2⁻¹ : ℝ) ^ N ≤ η / 2 :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)).trans hN₀.le
      rcases h01 with h0 | h1
      · let φ := Homeomorph.stripAbsorbZero δ hδ (H p N)
        refine ⟨Homeomorph.twoCoordHomeomorph n N hnN φ, fun z ↦ (dist_twoCoordHomeomorph_le hnN
          (Homeomorph.abs_fst_stripAbsorbZero_sub_le δ hδ (H p N)) z).trans
          (by linarith [min_le_left (η / 2) 1]), ?_, fun k hk z ↦
          Homeomorph.twoCoordHomeomorph_apply_of_ne n N hnN φ z (by omega) (by omega)⟩
        rw [Homeomorph.twoCoordHomeomorph_apply_fst, show H p n = 0 from Subtype.ext h0]
        exact Homeomorph.stripAbsorbZero_apply_zero_fst_mem_Ioo δ hδ (H p N)
      · let φ := Homeomorph.stripAbsorbOne δ hδ (H p N)
        refine ⟨Homeomorph.twoCoordHomeomorph n N hnN φ, fun z ↦ (dist_twoCoordHomeomorph_le hnN
          (Homeomorph.abs_fst_stripAbsorbOne_sub_le δ hδ (H p N)) z).trans
          (by linarith [min_le_left (η / 2) 1]), ?_, fun k hk z ↦
          Homeomorph.twoCoordHomeomorph_apply_of_ne n N hnN φ z (by omega) (by omega)⟩
        rw [Homeomorph.twoCoordHomeomorph_apply_fst, show H p n = 1 from Subtype.ext h1]
        exact Homeomorph.stripAbsorbOne_apply_one_fst_mem_Ioo δ hδ (H p N)
  let m : MetricSpace HilbertCube := PiCountable.metricSpace
  have hcomp : @CompactSpace HilbertCube m.toUniformSpace.toTopologicalSpace :=
    (inferInstance : CompactSpace HilbertCube)
  obtain ⟨h, H, hP, hunif⟩ :=
    @Homeomorph.exists_homeomorph_tendstoUniformly_of_step HilbertCube m hcomp P hstep
  refine ⟨H, mem_hilbertCubePseudoInterior_iff.mpr fun k ↦ ?_⟩
  have hconst (d : ℕ) : Homeomorph.iteratedTrans h (k + 1 + d) p k =
      Homeomorph.iteratedTrans h (k + 1) p k := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [show k + 1 + (d + 1) = k + 1 + d + 1 from rfl, Homeomorph.iteratedTrans_apply_succ,
        (hP (k + 1 + d)).2 k (by omega), ih]
  have hev : ∀ᶠ n in atTop, Homeomorph.iteratedTrans h n p k =
      Homeomorph.iteratedTrans h (k + 1) p k := eventually_atTop.mpr
    ⟨k + 1, fun n hn ↦ let ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn; hd ▸ hconst d⟩
  have htend_k : Tendsto (fun n ↦ Homeomorph.iteratedTrans h n p k) atTop (𝓝 (H p k)) :=
    (continuous_apply k).continuousAt.tendsto.comp (hunif.tendsto_at p)
  rw [tendsto_nhds_unique htend_k (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)),
    Homeomorph.iteratedTrans_apply_succ]
  exact (hP k).1

/-- Coordinatewise piecewise-linear transitivity on `TopologicalSpace.hilbertCubePseudoInterior`:
for any `x, y ∈ hilbertCubePseudoInterior`, there exists `H : HilbertCube ≃ₜ HilbertCube`
satisfying `H x = y`. -/
theorem exists_homeomorph_hilbertCube_apply_eq_of_mem_pseudoInterior
    {x y : HilbertCube} (hx : x ∈ hilbertCubePseudoInterior)
    (hy : y ∈ hilbertCubePseudoInterior) : ∃ H : HilbertCube ≃ₜ HilbertCube, H x = y := by
  rw [mem_hilbertCubePseudoInterior_iff] at hx hy
  exact ⟨Homeomorph.piCongrRight fun n ↦ Homeomorph.unitIntervalPwlShift (x n) (y n) (hx n)
    (hy n), by ext n; simp⟩

/-- **Keller--Fort theorem**: `TopologicalSpace.HilbertCube` is topologically homogeneous. -/
instance instIsTopologicallyHomogeneousHilbertCube : IsTopologicallyHomogeneous HilbertCube where
  exists_homeomorph_apply_eq x y := by
    obtain ⟨H₁, hH₁⟩ := exists_homeomorph_hilbertCube_mem_pseudoInterior x
    obtain ⟨H₂, hH₂⟩ := exists_homeomorph_hilbertCube_mem_pseudoInterior y
    obtain ⟨T, hT⟩ := exists_homeomorph_hilbertCube_apply_eq_of_mem_pseudoInterior hH₁ hH₂
    exact ⟨(H₁.trans T).trans H₂.symm, by simp [hT]⟩

/-- Theorem form of `TopologicalSpace.instIsTopologicallyHomogeneousHilbertCube`. -/
theorem isTopologicallyHomogeneous_hilbertCube : IsTopologicallyHomogeneous HilbertCube :=
  instIsTopologicallyHomogeneousHilbertCube

universe u
private lemma nonempty_equiv_prod_nat (I : Type u) [Infinite I] : Nonempty (I ≃ I × ℕ) := by
  have hcard : #(I × ULift.{u} ℕ) = #I := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_uLift,
      Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_mk I)]
  obtain ⟨e₁⟩ := Cardinal.eq.mp hcard
  exact ⟨e₁.symm.trans (Equiv.prodCongr (Equiv.refl I) Equiv.ulift)⟩

/-- **Keller--Fort theorem for arbitrary infinite Tychonoff cubes**: for every infinite index type
`I : Type u`, the Tychonoff cube `I → unitInterval` is topologically homogeneous. -/
instance instIsTopologicallyHomogeneousPiUnitInterval (I : Type u) [Infinite I] :
    IsTopologicallyHomogeneous (I → unitInterval) := by
  obtain ⟨e⟩ := nonempty_equiv_prod_nat I
  exact ((Homeomorph.piCongrLeft e).trans Homeomorph.piCurry).symm.isTopologicallyHomogeneous

/-- Theorem form of `TopologicalSpace.instIsTopologicallyHomogeneousPiUnitInterval`. -/
theorem isTopologicallyHomogeneous_pi_unitInterval (I : Type u) [Infinite I] :
    IsTopologicallyHomogeneous (I → unitInterval) := instIsTopologicallyHomogeneousPiUnitInterval I

/-- Sharpness witness for `instIsTopologicallyHomogeneousPiUnitInterval`: the finite $1$-cube
`Fin 1 → unitInterval` fails topological homogeneity. -/
theorem not_isTopologicallyHomogeneous_fin_one_pi_unitInterval :
    ¬ IsTopologicallyHomogeneous (Fin 1 → unitInterval) := fun _ ↦
  not_isTopologicallyHomogeneous_Icc_zero_one
    (Homeomorph.funUnique (Fin 1) unitInterval).isTopologicallyHomogeneous

end HilbertCubeHomogeneous
end TopologicalSpace
