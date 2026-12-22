module

public import PaperLib.Geometry.Convex.MixedVolume.SmoothVolume
public import PaperLib.Geometry.Convex.MixedVolume.PolytopeHyperbolicity

import PaperLib.Geometry.Convex.MixedVolume.SimplePolytopeApprox

/-!
# Classical Aleksandrov–Fenchel Inequality for Convex Bodies

This module bridges the simple-polytope Aleksandrov–Fenchel hyperbolicity theorem
(`PaperLib.Geometry.Convex.MixedVolume.PolytopeHyperbolicity`) and simultaneous simple-polytope
approximation (`PaperLib.Geometry.Convex.MixedVolume.SimplePolytopeApprox`) with Hausdorff
continuity of `ConvexBody.mixedVolume` (`PaperLib.Geometry.Convex.MixedVolume.SmoothVolume`) to
prove the **Classical Aleksandrov–Fenchel Inequality** unconditionally for all convex bodies in
`EuclideanSpace ℝ (Fin n)` (`2 ≤ n`, with zero interior or smoothness assumptions).

## Main declarations

- `Convex.SimplePolytopeType.coe_sum_convexBodyOfCone`: for any nonempty finite index set `I` and
  support vectors `h k ∈ T.cone`, the Minkowski sum `∑ k ∈ I, T.convexBodyOfCone (hh k)` has
  underlying set `Convex.halfspacePolytope T.normals (∑ k ∈ I, h k)`.
- `Convex.SimplePolytopeType.mixedVolume_convexBodyOfCone`: on `T.cone` (`2 ≤ n`),
  `ConvexBody.mixedVolume (fun k ↦ T.convexBodyOfCone (hh k)) = T.mixedVolForm h`.
- `ConvexBody.afTuple`: tuple builder inserting `(K, L)` into slots `0, 1` and `A` into the
  remaining `n - 2` slots, with `afTuple_def`, `afTuple_zero`, `afTuple_one`, `afTuple_add_two`,
  and `afTuple_eq_cons_cons`.
- `ConvexBody.mixedVolume_cons_sq_ge_mul`, `ConvexBody.mixedVolume_afTuple_sq_ge_mul`,
  `ConvexBody.mixedVolume_update_sq_ge_mul`: the Classical Aleksandrov–Fenchel Inequality
  $$V(K, K, A_1, \dots, A_{n-2}) \cdot V(L, L, A_1, \dots, A_{n-2})
    \le V(K, L, A_1, \dots, A_{n-2})^2$$
  for all convex bodies in `EuclideanSpace ℝ (Fin n)` (`2 ≤ n`).
- `ConvexBody.mixedVolume_afTuple_closedUnitBall_fin_two_eq` and
  `ConvexBody.mixedVolume_afTuple_strict_ineq_fin_two`: concrete `[Nontrivial]` equality and
  strict-inequality witnesses in `EuclideanSpace ℝ (Fin 2)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators Pointwise RealInnerProductSpace

/-! ### Cone mixed-volume bridge -/

namespace Convex

namespace SimplePolytopeType

private lemma sum_mem_cone_of_nonempty {n N : ℕ} {ι : Type*} (T : SimplePolytopeType n N)
    {I : Finset ι} (hI : I.Nonempty) {h : ι → Fin N → ℝ} (hh : ∀ k ∈ I, h k ∈ T.cone) :
    (∑ k ∈ I, h k) ∈ T.cone := by
  classical
  induction hI using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hh a (Finset.mem_singleton_self a)
  | cons a s _ _ ih =>
    rw [Finset.sum_cons]
    exact T.add_mem_cone (hh a (Finset.mem_cons_self a s))
      (ih fun k hk ↦ hh k (Finset.mem_cons_of_mem hk))

/-- For any nonempty finite index set `I` and support vectors `h k ∈ T.cone`, the Minkowski sum
of `T.convexBodyOfCone (hh k)` over `k ∈ I` has carrier
`Convex.halfspacePolytope T.normals (∑ k ∈ I, h k)`. -/
theorem coe_sum_convexBodyOfCone {n N : ℕ} {ι : Type*} (T : SimplePolytopeType n N)
    {I : Finset ι} (hI : I.Nonempty) {h : ι → Fin N → ℝ} (hh : ∀ k : ι, h k ∈ T.cone) :
    ((∑ k ∈ I, T.convexBodyOfCone (hh k) : ConvexBody (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))) = halfspacePolytope T.normals (∑ k ∈ I, h k) := by
  classical
  induction hI using Finset.Nonempty.cons_induction with
  | singleton a =>
    rw [Finset.sum_singleton, Finset.sum_singleton, T.coe_convexBodyOfCone]
  | cons a s ha hs ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ConvexBody.coe_add, T.coe_convexBodyOfCone, ih,
      T.halfspacePolytope_add (hh a) (T.sum_mem_cone_of_nonempty hs fun k _ ↦ hh k)]

/-- **Cone mixed-volume bridge**: for `2 ≤ n` and any `n`-tuple of height vectors
`h : Fin n → Fin N → ℝ` in `T.cone`, the Euclidean mixed volume `ConvexBody.mixedVolume` of the
realized simple polytopes equals the algebraic polytope mixed-volume form `T.mixedVolForm h`. -/
theorem mixedVolume_convexBodyOfCone {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    {h : Fin n → Fin N → ℝ} (hh : ∀ k : Fin n, h k ∈ T.cone) :
    ConvexBody.mixedVolume (fun k ↦ T.convexBodyOfCone (hh k)) = T.mixedVolForm h := by
  rw [ConvexBody.mixedVolume_def, T.mixedVolForm_eq_alternating_sum_volume hn hh]
  refine congrArg _ (Finset.sum_congr rfl fun I _ ↦ congrArg ((-1 : ℝ) ^ (n - I.card) * ·) ?_)
  by_cases hI : I.Nonempty
  · rw [T.coe_sum_convexBodyOfCone hI hh]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI, Finset.sum_empty, Finset.sum_empty]
    have hne : T.cone.Nonempty := ⟨h ⟨0, by omega⟩, hh ⟨0, by omega⟩⟩
    have hzero_set : halfspacePolytope T.normals 0 = {0} := by
      refine Set.Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ by rw [hx]; simp
      obtain ⟨J, _, w, hw, _, hx_sum⟩ := T.normalFan_complete hne x
      have hsq : ‖x‖ ^ 2 ≤ 0 := by
        rw [← real_inner_self_eq_norm_sq]
        conv_lhs => rhs; rw [hx_sum]
        rw [inner_sum]
        exact Finset.sum_nonpos fun j _ ↦ by
          rw [real_inner_smul_right]
          exact mul_nonpos_of_nonneg_of_nonpos (hw j) (hx j)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg ‖x‖)))
    rw [ConvexBody.coe_zero, hzero_set, Set.singleton_zero]

end SimplePolytopeType

end Convex

/-! ### Tuple helper and Classical Aleksandrov–Fenchel Inequality -/

namespace ConvexBody

section AfTuple

/-- Tuple constructor placing convex bodies `K` and `L` in slots `0` and `1` and the
`(n - 2)`-tuple `A` in slots `2, ..., n - 1`. -/
def afTuple {n : ℕ} (K L : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Fin n → ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  fun r ↦ if h0 : r.val = 0 then K else if h1 : r.val = 1 then L else A ⟨r.val - 2, by omega⟩

/-- Definitional unfolding of `ConvexBody.afTuple`. -/
theorem afTuple_def {n : ℕ} (K L : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    afTuple K L A =
      fun r ↦ if h0 : r.val = 0 then K else if h1 : r.val = 1 then L else A ⟨r.val - 2, by omega⟩ :=
  (rfl)

@[simp, grind =]
theorem afTuple_zero {n : ℕ} (hn : 2 ≤ n) (K L : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    afTuple K L A ⟨0, by omega⟩ = K := by
  simp [afTuple_def]

@[simp, grind =]
theorem afTuple_one {n : ℕ} (hn : 2 ≤ n) (K L : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    afTuple K L A ⟨1, by omega⟩ = L := by
  simp [afTuple_def]

@[simp, grind =]
theorem afTuple_add_two {n : ℕ} (K L : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n))) (i : Fin (n - 2)) :
    afTuple K L A ⟨i.val + 2, by omega⟩ = A i := by
  have h1 : i.val + 2 ≠ 1 := by omega
  simp [afTuple_def, h1]

/-- For `n = m + 2`, `afTuple K L A` coincides with `Fin.cons K (Fin.cons L A)`. -/
theorem afTuple_eq_cons_cons {m : ℕ} (K L : ConvexBody (EuclideanSpace ℝ (Fin (m + 2))))
    (A : Fin m → ConvexBody (EuclideanSpace ℝ (Fin (m + 2)))) :
    afTuple K L A = Fin.cons K (Fin.cons L A) := by
  funext r
  refine Fin.cases ?_ (Fin.cases ?_ fun i ↦ ?_) r
  · rw [Fin.cons_zero]
    exact afTuple_zero (Nat.le_add_left 2 m) K L A
  · rw [Fin.cons_succ, Fin.cons_zero]
    exact afTuple_one (Nat.le_add_left 2 m) K L A
  · rw [Fin.cons_succ, Fin.cons_succ]
    exact afTuple_add_two K L A i

end AfTuple

section AleksandrovFenchel

private lemma tendsto_pi_of_forall_dist_lt_inv {ι : Type*} {X : Type*}
    [PseudoMetricSpace X] {u : ℕ → ι → X} {x : ι → X}
    (hdist : ∀ k : ℕ, ∀ r : ι, dist (u k r) (x r) < 1 / ((k : ℝ) + 1)) :
    Tendsto u atTop (𝓝 x) := by
  rw [tendsto_pi_nhds]
  intro r
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ :=
    Metric.tendsto_atTop.mp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) ε hε
  refine ⟨N, fun k hk ↦ (hdist k r).trans ?_⟩
  have hnn : 0 ≤ (1 : ℝ) / ((k : ℝ) + 1) := by positivity
  have hclose := hN k hk
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hclose

/-- **Classical Aleksandrov–Fenchel Inequality** (`Fin.cons` form): for all convex bodies
`K, L` and `A : Fin m → ConvexBody (EuclideanSpace ℝ (Fin (m + 2)))` in dimension `m + 2`,
$$V(K, K, A_1, \dots, A_m) \cdot V(L, L, A_1, \dots, A_m)
  \le V(K, L, A_1, \dots, A_m)^2.$$ -/
theorem mixedVolume_cons_sq_ge_mul {m : ℕ}
    (K L : ConvexBody (EuclideanSpace ℝ (Fin (m + 2))))
    (A : Fin m → ConvexBody (EuclideanSpace ℝ (Fin (m + 2)))) :
    mixedVolume (Fin.cons K (Fin.cons K A)) * mixedVolume (Fin.cons L (Fin.cons L A)) ≤
      mixedVolume (Fin.cons K (Fin.cons L A)) ^ 2 := by
  let hn1 : 1 ≤ m + 2 := by omega
  let hn2 : 2 ≤ m + 2 := Nat.le_add_left 2 m
  let target : Fin (m + 2) → ConvexBody (EuclideanSpace ℝ (Fin (m + 2))) :=
    Fin.cons K (Fin.cons L A)
  have hex (k : ℕ) :
      ∃ (N : ℕ) (T : Convex.SimplePolytopeType (m + 2) N)
        (h : Fin (m + 2) → Fin N → ℝ) (hh : ∀ r, h r ∈ T.cone),
        ∀ r, dist (target r) (T.convexBodyOfCone (hh r)) < 1 / ((k : ℝ) + 1) :=
    Convex.exists_simplePolytopeType_approx hn1 target (by positivity)
  choose N T h hh hdist using hex
  let Kseq : ℕ → ConvexBody (EuclideanSpace ℝ (Fin (m + 2))) :=
    fun k ↦ (T k).convexBodyOfCone (hh k 0)
  let Lseq : ℕ → ConvexBody (EuclideanSpace ℝ (Fin (m + 2))) :=
    fun k ↦ (T k).convexBodyOfCone (hh k 1)
  let Aseq : ℕ → Fin m → ConvexBody (EuclideanSpace ℝ (Fin (m + 2))) :=
    fun k i ↦ (T k).convexBodyOfCone (hh k i.succ.succ)
  let tupleKK : Fin (m + 2) → ConvexBody (EuclideanSpace ℝ (Fin (m + 2))) :=
    Fin.cons K (Fin.cons K A)
  let tupleLL : Fin (m + 2) → ConvexBody (EuclideanSpace ℝ (Fin (m + 2))) :=
    Fin.cons L (Fin.cons L A)
  let seqKK : ℕ → Fin (m + 2) → ConvexBody (EuclideanSpace ℝ (Fin (m + 2))) :=
    fun k ↦ Fin.cons (Kseq k) (Fin.cons (Kseq k) (Aseq k))
  let seqLL : ℕ → Fin (m + 2) → ConvexBody (EuclideanSpace ℝ (Fin (m + 2))) :=
    fun k ↦ Fin.cons (Lseq k) (Fin.cons (Lseq k) (Aseq k))
  let seqKL : ℕ → Fin (m + 2) → ConvexBody (EuclideanSpace ℝ (Fin (m + 2))) :=
    fun k ↦ Fin.cons (Kseq k) (Fin.cons (Lseq k) (Aseq k))
  have hKK_tendsto : Tendsto seqKK atTop (𝓝 tupleKK) := by
    refine tendsto_pi_of_forall_dist_lt_inv fun k r ↦ ?_
    refine Fin.cases ?_ (Fin.cases ?_ fun i ↦ ?_) r
    · simpa [seqKK, tupleKK, Kseq, target, dist_comm] using hdist k 0
    · simpa [seqKK, tupleKK, Kseq, target, dist_comm] using hdist k 0
    · simpa [seqKK, tupleKK, Aseq, target, dist_comm] using hdist k i.succ.succ
  have hLL_tendsto : Tendsto seqLL atTop (𝓝 tupleLL) := by
    refine tendsto_pi_of_forall_dist_lt_inv fun k r ↦ ?_
    refine Fin.cases ?_ (Fin.cases ?_ fun i ↦ ?_) r
    · simpa [seqLL, tupleLL, Lseq, target, dist_comm] using hdist k 1
    · simpa [seqLL, tupleLL, Lseq, target, dist_comm] using hdist k 1
    · simpa [seqLL, tupleLL, Aseq, target, dist_comm] using hdist k i.succ.succ
  have hKL_tendsto : Tendsto seqKL atTop (𝓝 target) := by
    refine tendsto_pi_of_forall_dist_lt_inv fun k r ↦ ?_
    refine Fin.cases ?_ (Fin.cases ?_ fun i ↦ ?_) r
    · simpa [seqKL, Kseq, target, dist_comm] using hdist k 0
    · simpa [seqKL, Lseq, target, dist_comm] using hdist k 1
    · simpa [seqKL, Aseq, target, dist_comm] using hdist k i.succ.succ
  have hLHS :
      Tendsto (fun k ↦ mixedVolume (seqKK k) * mixedVolume (seqLL k)) atTop
        (𝓝 (mixedVolume tupleKK * mixedVolume tupleLL)) :=
    (continuous_mixedVolume.continuousAt.tendsto.comp hKK_tendsto).mul
      (continuous_mixedVolume.continuousAt.tendsto.comp hLL_tendsto)
  have hRHS :
      Tendsto (fun k ↦ mixedVolume (seqKL k) ^ 2) atTop (𝓝 (mixedVolume target ^ 2)) :=
    (continuous_mixedVolume.continuousAt.tendsto.comp hKL_tendsto).pow 2
  refine le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall fun k ↦ ?_)
  let a : Fin m → Fin (N k) → ℝ := fun i ↦ h k i.succ.succ
  have ha : ∀ i : Fin m, a i ∈ (T k).cone := fun i ↦ hh k i.succ.succ
  have hpoly := (T k).mixedBilinForm_mul_self_le_sq_of_mem_cone hn2 ha (h k 0) (hh k 1)
  simp only [Convex.SimplePolytopeType.mixedBilinForm_apply,
    Convex.SimplePolytopeType.mixedBilinTuple_succ_succ] at hpoly
  have hcons_eval : ∀ (x y : Fin (N k) → ℝ) (hx : x ∈ (T k).cone) (hy : y ∈ (T k).cone),
      mixedVolume (Fin.cons ((T k).convexBodyOfCone hx)
        (Fin.cons ((T k).convexBodyOfCone hy) (Aseq k))) =
        (T k).mixedVolForm (Fin.cons x (Fin.cons y a)) := fun x y hx hy ↦ by
    have hmem : ∀ r : Fin (m + 2),
        (Fin.cons x (Fin.cons y a) : Fin (m + 2) → Fin (N k) → ℝ) r ∈ (T k).cone :=
      Fin.cases hx (Fin.cases hy ha)
    have hfun : (Fin.cons ((T k).convexBodyOfCone hx)
        (Fin.cons ((T k).convexBodyOfCone hy) (Aseq k)) :
          Fin (m + 2) → ConvexBody (EuclideanSpace ℝ (Fin (m + 2)))) =
        fun r ↦ (T k).convexBodyOfCone (hmem r) := by
      funext r
      refine Fin.cases rfl (Fin.cases rfl fun i ↦ ?_) r
      rfl
    rw [hfun, (T k).mixedVolume_convexBodyOfCone hn2 hmem]
  change mixedVolume (Fin.cons ((T k).convexBodyOfCone (hh k 0))
      (Fin.cons ((T k).convexBodyOfCone (hh k 0)) (Aseq k))) *
    mixedVolume (Fin.cons ((T k).convexBodyOfCone (hh k 1))
      (Fin.cons ((T k).convexBodyOfCone (hh k 1)) (Aseq k))) ≤
    mixedVolume (Fin.cons ((T k).convexBodyOfCone (hh k 0))
      (Fin.cons ((T k).convexBodyOfCone (hh k 1)) (Aseq k))) ^ 2
  rw [hcons_eval _ _ (hh k 0) (hh k 0), hcons_eval _ _ (hh k 1) (hh k 1),
    hcons_eval _ _ (hh k 0) (hh k 1)]
  exact hpoly

/-- **Classical Aleksandrov–Fenchel Inequality** (`afTuple` form): for `2 ≤ n` and all convex
bodies `K, L` and `A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n))`,
$$V(K, K, A_1, \dots, A_{n-2}) \cdot V(L, L, A_1, \dots, A_{n-2})
  \le V(K, L, A_1, \dots, A_{n-2})^2.$$ -/
theorem mixedVolume_afTuple_sq_ge_mul {n : ℕ} (hn : 2 ≤ n)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (afTuple K K A) * mixedVolume (afTuple L L A) ≤
      mixedVolume (afTuple K L A) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [afTuple_eq_cons_cons, afTuple_eq_cons_cons, afTuple_eq_cons_cons]
  exact mixedVolume_cons_sq_ge_mul K L A

/-- **Classical Aleksandrov–Fenchel Inequality** (`Function.update` form): for `2 ≤ n` and any
`n`-tuple `C` of convex bodies in `EuclideanSpace ℝ (Fin n)`, updating slots `0` and `1` satisfies
$$V(K, K, C_2, \dots, C_{n-1}) \cdot V(L, L, C_2, \dots, C_{n-1})
  \le V(K, L, C_2, \dots, C_{n-1})^2.$$ -/
theorem mixedVolume_update_sq_ge_mul {n : ℕ} (hn : 2 ≤ n)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (C : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (Function.update (Function.update C ⟨0, by omega⟩ K) ⟨1, by omega⟩ K) *
        mixedVolume (Function.update (Function.update C ⟨0, by omega⟩ L) ⟨1, by omega⟩ L) ≤
      mixedVolume (Function.update (Function.update C ⟨0, by omega⟩ K) ⟨1, by omega⟩ L) ^ 2 := by
  let A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n)) := fun i ↦ C ⟨i.val + 2, by omega⟩
  have hupd (X Y : ConvexBody (EuclideanSpace ℝ (Fin n))) :
      Function.update (Function.update C ⟨0, by omega⟩ X) ⟨1, by omega⟩ Y = afTuple X Y A := by
    funext r
    by_cases h1 : r = ⟨1, by omega⟩
    · subst h1; simp [afTuple_one hn]
    · rw [Function.update_of_ne h1]
      by_cases h0 : r = ⟨0, by omega⟩
      · subst h0; simp [afTuple_zero hn]
      · rw [Function.update_of_ne h0]
        have hr0 : r.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
        have hr1 : r.val ≠ 1 := fun h ↦ h1 (Fin.ext h)
        have hr_eq : r = ⟨(r.val - 2) + 2, by omega⟩ :=
            Fin.ext (show r.val = (r.val - 2) + 2 by omega)
        conv_rhs => rw [hr_eq]
        rw [afTuple_add_two X Y A ⟨r.val - 2, by omega⟩]
        exact congrArg C hr_eq
  rw [hupd K K, hupd L L, hupd K L]
  exact mixedVolume_afTuple_sq_ge_mul hn K L A

end AleksandrovFenchel

/-! ### Concrete `[Nontrivial]` planar witnesses -/

section Witnesses

/-- Concrete equality witness in `EuclideanSpace ℝ (Fin 2)`: on
`(closedUnitBall (EuclideanSpace ℝ (Fin 2)), closedUnitBall (EuclideanSpace ℝ (Fin 2)))`, both
sides of the Aleksandrov–Fenchel inequality equal `Real.pi ^ 2`. -/
theorem mixedVolume_afTuple_closedUnitBall_fin_two_eq :
    mixedVolume (afTuple (closedUnitBall (EuclideanSpace ℝ (Fin 2)))
        (closedUnitBall (EuclideanSpace ℝ (Fin 2))) Fin.elim0) *
        mixedVolume (afTuple (closedUnitBall (EuclideanSpace ℝ (Fin 2)))
          (closedUnitBall (EuclideanSpace ℝ (Fin 2))) Fin.elim0) =
      mixedVolume (afTuple (closedUnitBall (EuclideanSpace ℝ (Fin 2)))
        (closedUnitBall (EuclideanSpace ℝ (Fin 2))) Fin.elim0) ^ 2 ∧
      mixedVolume (afTuple (closedUnitBall (EuclideanSpace ℝ (Fin 2)))
        (closedUnitBall (EuclideanSpace ℝ (Fin 2))) Fin.elim0) ^ 2 = Real.pi ^ 2 := by
  have hconst :
      afTuple (closedUnitBall (EuclideanSpace ℝ (Fin 2)))
          (closedUnitBall (EuclideanSpace ℝ (Fin 2))) Fin.elim0 =
        fun _ : Fin 2 ↦ closedUnitBall (EuclideanSpace ℝ (Fin 2)) := by
    funext r
    fin_cases r
    · exact afTuple_zero (le_refl 2) _ _ Fin.elim0
    · exact afTuple_one (le_refl 2) _ _ Fin.elim0
  rw [hconst, mixedVolume_closedUnitBall_fin_two]
  exact ⟨(sq Real.pi).symm, rfl⟩

/-- Concrete strict-inequality witness in `EuclideanSpace ℝ (Fin 2)`: there exist convex bodies
`K, L` (obtained by perturbing the unit square `[-1, 1]^2` inside
`Convex.squareSimplePolytopeType.cone` along a negative-square direction of its mixed bilinear
form) satisfying the strict Aleksandrov–Fenchel inequality `V(K, K) * V(L, L) < V(K, L) ^ 2`. -/
theorem mixedVolume_afTuple_strict_ineq_fin_two :
    ∃ K L : ConvexBody (EuclideanSpace ℝ (Fin 2)),
      mixedVolume (afTuple K K Fin.elim0) * mixedVolume (afTuple L L Fin.elim0) <
        mixedVolume (afTuple K L Fin.elim0) ^ 2 := by
  let one : Fin 4 → ℝ := fun _ ↦ 1
  have h1 : one ∈ Convex.squareSimplePolytopeType.cone :=
    Convex.ones_mem_squareSimplePolytopeType_cone
  let z : Fin 0 → Fin 4 → ℝ := fun k ↦ Fin.elim0 k
  let B := Convex.squareSimplePolytopeType.mixedBilinForm (le_refl 2) z
  have hsym := Convex.squareSimplePolytopeType.isSymm_mixedBilinForm (le_refl 2) ⟨_, h1⟩ z
  obtain ⟨w, hw_orth0, hw_neg0⟩ := Convex.exists_neg_mixedBilinForm_squareSimplePolytopeType
  have hw_orth : B w one = 0 := hw_orth0
  have hw_neg : B w w = -4 := hw_neg0
  have hw_orth' : B one w = 0 := by
    rw [hsym.eq one w]
    exact hw_orth
  have hB11 : B one one = 4 := by
    have hconst : (Fin.cons one (Fin.cons one z) : Fin 2 → Fin 4 → ℝ) = fun _ ↦ one := by
      funext r
      fin_cases r <;> rfl
    rw [show B one one = Convex.squareSimplePolytopeType.mixedVolForm
        (Fin.cons one (Fin.cons one z)) by
      simp only [B, Convex.SimplePolytopeType.mixedBilinForm_apply,
        Convex.SimplePolytopeType.mixedBilinTuple_succ_succ]]
    rw [hconst]
    exact Convex.squareSimplePolytopeType_mixedVolForm_ones
  have hcont : Continuous (fun t : ℝ ↦ one + t • w) := by fun_prop
  have hopen : IsOpen ((fun t : ℝ ↦ one + t • w) ⁻¹' Convex.squareSimplePolytopeType.cone) :=
    Convex.squareSimplePolytopeType.isOpen_cone.preimage hcont
  have h0 : (0 : ℝ) ∈ (fun t : ℝ ↦ one + t • w) ⁻¹' Convex.squareSimplePolytopeType.cone := by
    simpa [one] using h1
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  let ε : ℝ := δ / 2
  have hε : 0 < ε := by positivity
  have hε_lt : ε < δ := half_lt_self hδ
  have hplus : one + ε • w ∈ Convex.squareSimplePolytopeType.cone :=
    hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε]
      exact hε_lt)
  have hminus : one + (-ε) • w ∈ Convex.squareSimplePolytopeType.cone :=
    hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hε]
      exact hε_lt)
  have hB_eval (x y : Fin 4 → ℝ) (hx : x ∈ Convex.squareSimplePolytopeType.cone)
      (hy : y ∈ Convex.squareSimplePolytopeType.cone) :
      mixedVolume (afTuple (Convex.squareSimplePolytopeType.convexBodyOfCone hx)
        (Convex.squareSimplePolytopeType.convexBodyOfCone hy) Fin.elim0) = B x y := by
    rw [afTuple_eq_cons_cons]
    have hmem : ∀ r : Fin 2, (Fin.cons x (Fin.cons y z) : Fin 2 → Fin 4 → ℝ) r ∈
        Convex.squareSimplePolytopeType.cone := Fin.cases hx (Fin.cases hy fun i ↦ Fin.elim0 i)
    have hfun : (Fin.cons (Convex.squareSimplePolytopeType.convexBodyOfCone hx)
        (Fin.cons (Convex.squareSimplePolytopeType.convexBodyOfCone hy) Fin.elim0) :
          Fin 2 → ConvexBody (EuclideanSpace ℝ (Fin 2))) =
        fun r ↦ Convex.squareSimplePolytopeType.convexBodyOfCone (hmem r) := by
      funext r
      fin_cases r <;> rfl
    rw [hfun, Convex.squareSimplePolytopeType.mixedVolume_convexBodyOfCone (le_refl 2) hmem]
    simp only [B, Convex.SimplePolytopeType.mixedBilinForm_apply,
      Convex.SimplePolytopeType.mixedBilinTuple_succ_succ]
  refine ⟨Convex.squareSimplePolytopeType.convexBodyOfCone hplus,
    Convex.squareSimplePolytopeType.convexBodyOfCone hminus, ?_⟩
  rw [hB_eval _ _ hplus hplus, hB_eval _ _ hminus hminus, hB_eval _ _ hplus hminus]
  have hB_lin (s t : ℝ) : B (one + s • w) (one + t • w) = 4 - 4 * s * t := by
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hB11, hw_orth, hw_orth', hw_neg]
    ring
  rw [hB_lin ε ε, hB_lin (-ε) (-ε), hB_lin ε (-ε)]
  nlinarith [sq_pos_of_pos hε]

end Witnesses

end ConvexBody
