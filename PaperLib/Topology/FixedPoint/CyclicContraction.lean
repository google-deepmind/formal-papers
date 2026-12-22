module

public import PaperLib.Topology.FixedPoint.ComparisonFunction

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Rus–Păcurar Cyclic Comparison Contractions and Series Error Bounds

This module develops Rus cyclic representations $A_0, \dots, A_{m-1} \subseteq X$ for self-maps
$T : X \to X$, cyclic $\varphi$-contractions on pseudometric spaces, the Păcurar–Rus cyclic
fixed-point theorem on complete metric spaces with Berinde $(c)$-comparison functions together with
its a posteriori, a priori, and retraction-displacement series error estimates, and discontinuous
two-set cyclic contraction examples and non-examples on $\mathbb{R}$.

## Main declarations

- `cyclicUnion`, `cyclicShiftIndex`, `IsCyclicRepresentation`, `IsCyclicPhiContraction`: cyclic
  set unions, cyclic index shifts in $\mathrm{Fin}\,m$, Rus cyclic representations, and cyclic
  $\varphi$-contractions.
- `IsCyclicRepresentation.mem_iInter_of_isFixedPt`, `IsCyclicPhiContraction.eq_of_isFixedPt`,
  `IsCyclicPhiContraction.existsUnique_fixedPt`, `existsUnique_fixedPt_mem_cyclicUnion`,
  `tendsto_iterate_of_cyclic_cComparison`, `dist_iterate_le_comparisonSeriesFull_dist_succ`,
  `dist_iterate_le_comparisonSeriesFull_iterate`, `dist_le_comparisonSeriesFull_dist`: the
  Păcurar–Rus cyclic fixed-point theorem and comparison-series error bounds.
- `cyclicWitnessSets`, `cyclicWitnessMap`, `isCyclicPhiContraction_cyclicWitness`,
  `not_continuousOn_cyclicWitnessMap_cyclicUnion`: discontinuous two-set cyclic $(c)$-comparison
  contraction example on $\mathbb{R}$.

## References

* Vasile Berinde, Mădălina Păcurar, *Recent developments in the fixed point theory of enriched
  contractive mappings. A survey*, arXiv:2404.04928 (2024) (source licensed under CC BY 4.0).
-/

public section

section CyclicComparisonContractions

open Set Filter Function

variable {X : Type*} {m : ℕ} {φ : ℝ → ℝ}

/-- The union $\bigcup_{i=0}^{m-1} A_i$ of a finite cyclic family of subsets
$A : \mathrm{Fin}\,m \to \mathcal{P}(X)$. -/
@[expose]
def cyclicUnion (A : Fin m → Set X) : Set X := ⋃ i, A i

/-- Unfolding identity for `cyclicUnion A`. -/
lemma cyclicUnion_def (A : Fin m → Set X) : cyclicUnion A = ⋃ i, A i := rfl

/-- Membership characterization for `cyclicUnion A`. -/
@[simp]
lemma mem_cyclicUnion_iff {A : Fin m → Set X} {x : X} : x ∈ cyclicUnion A ↔ ∃ i, x ∈ A i :=
  mem_iUnion

/-- Cyclic index shift $(i + n) \bmod m$ in $\mathrm{Fin}\,m$ ($m \ge 1$). -/
@[expose]
def cyclicShiftIndex [NeZero m] (i : Fin m) (n : ℕ) : Fin m :=
  ⟨(i.val + n) % m, Nat.mod_lt _ (NeZero.pos m)⟩

/-- Unfolding identity for `cyclicShiftIndex i n`. -/
lemma cyclicShiftIndex_def [NeZero m] (i : Fin m) (n : ℕ) :
    cyclicShiftIndex i n = ⟨(i.val + n) % m, Nat.mod_lt _ (NeZero.pos m)⟩ := rfl

/-- Underlying natural-number value of `cyclicShiftIndex i n`. -/
@[simp, grind =]
lemma val_cyclicShiftIndex [NeZero m] (i : Fin m) (n : ℕ) :
    (cyclicShiftIndex i n).val = (i.val + n) % m := rfl

/-- Shifting by $0$ leaves the cyclic index unchanged. -/
@[simp, grind =]
lemma cyclicShiftIndex_zero [NeZero m] (i : Fin m) : cyclicShiftIndex i 0 = i :=
  Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])

/-- Stepping `cyclicShiftIndex i n` by one agrees with `cyclicShiftIndex i (n + 1)`. -/
lemma cyclicShiftIndex_succ [NeZero m] (i : Fin m) (n : ℕ) :
    (⟨((cyclicShiftIndex i n).val + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m) =
      cyclicShiftIndex i (n + 1) :=
  Fin.ext (by simp [Nat.mod_add_mod, Nat.add_assoc])

/-- Periodicity of `cyclicShiftIndex`: shifting from $i$ by $k m + (m - i + j)$ lands at $j$. -/
lemma cyclicShiftIndex_periodic [NeZero m] (i j : Fin m) (k : ℕ) :
    cyclicShiftIndex i (k * m + (m - i.val + j.val)) = j := by
  apply Fin.ext
  rw [val_cyclicShiftIndex]
  have hsum : i.val + (k * m + (m - i.val + j.val)) = j.val + m * (k + 1) := by
    have hi := i.isLt
    nlinarith [Nat.sub_add_cancel (le_of_lt hi)]
  rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]

/-- A family $A : \mathrm{Fin}\,m \to \mathcal{P}(X)$ ($m \ge 1$) is a *Rus cyclic representation*
with respect to $T : X \to X$ if every $A_i$ is nonempty and $T(A_i) \subseteq A_{(i+1) \bmod m}$
for each $i \in \mathrm{Fin}\,m$. -/
@[expose]
def IsCyclicRepresentation [NeZero m] (A : Fin m → Set X) (T : X → X) : Prop :=
  (∀ i, (A i).Nonempty) ∧
    ∀ i : Fin m, MapsTo T (A i) (A ⟨(i.val + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩)

/-- Unfolding identity for `IsCyclicRepresentation A T`. -/
lemma isCyclicRepresentation_def [NeZero m] (A : Fin m → Set X) (T : X → X) :
    IsCyclicRepresentation A T = ((∀ i, (A i).Nonempty) ∧
      ∀ i : Fin m, MapsTo T (A i) (A ⟨(i.val + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩)) := rfl

/-- Unfolding characterization of `IsCyclicRepresentation A T`. -/
lemma isCyclicRepresentation_iff [NeZero m] {A : Fin m → Set X} {T : X → X} :
    IsCyclicRepresentation A T ↔ (∀ i, (A i).Nonempty) ∧
      ∀ i : Fin m, MapsTo T (A i) (A ⟨(i.val + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩) := Iff.rfl

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *cyclic $\varphi$-contraction* with
respect to $A : \mathrm{Fin}\,m \to \mathcal{P}(X)$ ($m \ge 1$) if $A$ is a Rus cyclic
representation with respect to $T$, $\varphi$ is a Matkowski–Rus comparison function, and
$d(Tx, Ty) \le \varphi(d(x, y))$ whenever $x \in A_i$ and $y \in A_{(i+1) \bmod m}$. -/
@[expose]
def IsCyclicPhiContraction [PseudoMetricSpace X] [NeZero m] (φ : ℝ → ℝ) (A : Fin m → Set X)
    (T : X → X) : Prop :=
  IsCyclicRepresentation A T ∧ IsComparisonFunction φ ∧
    ∀ i : Fin m, ∀ x ∈ A i,
      ∀ y ∈ A ⟨(i.val + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩, dist (T x) (T y) ≤ φ (dist x y)

/-- Unfolding identity for `IsCyclicPhiContraction φ A T`. -/
lemma isCyclicPhiContraction_def [PseudoMetricSpace X] [NeZero m] (φ : ℝ → ℝ)
    (A : Fin m → Set X) (T : X → X) :
    IsCyclicPhiContraction φ A T = (IsCyclicRepresentation A T ∧ IsComparisonFunction φ ∧
      ∀ i : Fin m, ∀ x ∈ A i,
        ∀ y ∈ A ⟨(i.val + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩,
          dist (T x) (T y) ≤ φ (dist x y)) := rfl

/-- Unfolding characterization of `IsCyclicPhiContraction φ A T`. -/
lemma isCyclicPhiContraction_iff [PseudoMetricSpace X] [NeZero m] {A : Fin m → Set X} {T : X → X} :
    IsCyclicPhiContraction φ A T ↔ IsCyclicRepresentation A T ∧ IsComparisonFunction φ ∧
      ∀ i : Fin m, ∀ x ∈ A i,
        ∀ y ∈ A ⟨(i.val + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩,
          dist (T x) (T y) ≤ φ (dist x y) := Iff.rfl

/-- Under a cyclic representation, the $n$-th iterate of $x \in A_i$ lies in
$A_{(i + n) \bmod m}$. -/
lemma IsCyclicRepresentation.iterate_mem [NeZero m] {A : Fin m → Set X} {T : X → X}
    (hcyc : IsCyclicRepresentation A T) {i : Fin m} {x : X} (hx : x ∈ A i) (n : ℕ) :
    T^[n] x ∈ A (cyclicShiftIndex i n) := by
  induction n with
  | zero => rwa [cyclicShiftIndex_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← cyclicShiftIndex_succ]
    exact hcyc.2 (cyclicShiftIndex i k) ih

/-- If $A : \mathrm{Fin}\,m \to \mathcal{P}(X)$ ($m \ge 1$) is a Rus cyclic representation for
$T : X \to X$, every fixed point of $T$ in $\bigcup_{i=0}^{m-1} A_i$ lies in
$\bigcap_{i=0}^{m-1} A_i$. -/
theorem IsCyclicRepresentation.mem_iInter_of_isFixedPt [NeZero m] {A : Fin m → Set X} {T : X → X}
    (hcyc : IsCyclicRepresentation A T) {p : X} (hp_mem : p ∈ cyclicUnion A) (hp : IsFixedPt T p) :
    p ∈ ⋂ j, A j := by
  obtain ⟨i, hi⟩ := mem_cyclicUnion_iff.mp hp_mem
  refine mem_iInter.mpr fun j ↦ ?_
  have hiter := hcyc.iterate_mem hi (0 * m + (m - i.val + j.val))
  rwa [cyclicShiftIndex_periodic i j 0, hp.iterate] at hiter

/-- Step-distance contraction bound along Picard iterates of a cyclic $\varphi$-contraction
starting in $\bigcup_{i=0}^{m-1} A_i$. -/
lemma IsCyclicPhiContraction.dist_iterate_add_succ_le [PseudoMetricSpace X] [NeZero m]
    {A : Fin m → Set X} {T : X → X} (h : IsCyclicPhiContraction φ A T) {x₀ : X}
    (hx₀ : x₀ ∈ cyclicUnion A) (n k : ℕ) :
    dist (T^[n + k] x₀) (T^[n + k + 1] x₀) ≤ (φ^[k]) (dist (T^[n] x₀) (T^[n + 1] x₀)) := by
  obtain ⟨i, hi⟩ := mem_cyclicUnion_iff.mp hx₀
  induction k with
  | zero => simp
  | succ l ih =>
    have h1 : T^[n + l] x₀ ∈ A (cyclicShiftIndex i (n + l)) := h.1.iterate_mem hi (n + l)
    have h2 : T^[n + l + 1] x₀ ∈
        A ⟨((cyclicShiftIndex i (n + l)).val + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩ :=
      cyclicShiftIndex_succ i (n + l) ▸ h.1.iterate_mem hi (n + l + 1)
    have hstep : dist (T^[n + (l + 1)] x₀) (T^[n + (l + 1) + 1] x₀) ≤
        φ (dist (T^[n + l] x₀) (T^[n + l + 1] x₀)) := by
      conv_lhs => rw [← Nat.add_assoc, Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact h.2.2 (cyclicShiftIndex i (n + l)) _ h1 _ h2
    rw [Function.iterate_succ_apply' φ l]
    exact le_trans hstep (h.2.1.monotoneOn dist_nonneg (h.2.1.iterate_nonneg l dist_nonneg) ih)

/-- Any cyclic $\varphi$-contraction $T : X \to X$ on a metric space with respect to
$A : \mathrm{Fin}\,m \to \mathcal{P}(X)$ ($m \ge 1$) admits at most one fixed point in
$\bigcup_{i=0}^{m-1} A_i$. -/
theorem IsCyclicPhiContraction.eq_of_isFixedPt [MetricSpace X] [NeZero m] {A : Fin m → Set X}
    {T : X → X} (h : IsCyclicPhiContraction φ A T) {p q : X} (hp_mem : p ∈ cyclicUnion A)
    (hq_mem : q ∈ cyclicUnion A) (hp : IsFixedPt T p) (hq : IsFixedPt T q) : p = q := by
  by_contra hne
  have hp0 : p ∈ A 0 := mem_iInter.mp (h.1.mem_iInter_of_isFixedPt hp_mem hp) 0
  have hq1 : q ∈ A ⟨(0 + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩ :=
    mem_iInter.mp (h.1.mem_iInter_of_isFixedPt hq_mem hq) _
  have hle : dist p q ≤ φ (dist p q) := by simpa [hp.eq, hq.eq] using h.2.2 0 p hp0 q hq1
  exact lt_irrefl (dist p q) (lt_of_le_of_lt hle (h.2.1.apply_lt_self (dist_pos.mpr hne)))

/-- On a pseudometric space, for a Rus cyclic representation $A : \mathrm{Fin}\,m \to
\mathcal{P}(X)$ ($m \ge 1$) of $T : X \to X$ and a Berinde $(c)$-comparison function $\varphi$ with
$d(Tx, Ty) \le \varphi(d(x, y))$ on consecutive sets,
$S_\varphi(d(T^{[n]}(x_0), T^{[n+1]}(x_0))) \le S_\varphi(\varphi^{[n]}(d(x_0, Tx_0)))$ for all
$x_0 \in \bigcup_{i=0}^{m-1} A_i$ and $n \in \mathbb{N}$. -/
theorem comparisonSeriesFull_dist_iterate_succ_le [PseudoMetricSpace X] [NeZero m]
    {A : Fin m → Set X} {T : X → X} (hcyc : IsCyclicRepresentation A T)
    (hφ : IsCComparisonFunction φ)
    (hT : ∀ i : Fin m, ∀ x ∈ A i,
      ∀ y ∈ A ⟨(i.val + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩, dist (T x) (T y) ≤ φ (dist x y))
    {x₀ : X} (hx₀ : x₀ ∈ cyclicUnion A) (n : ℕ) :
    comparisonSeriesFull φ (dist (T^[n] x₀) (T^[n + 1] x₀)) ≤
      comparisonSeriesFull φ ((φ^[n]) (dist x₀ (T x₀))) := by
  have h : IsCyclicPhiContraction φ A T := ⟨hcyc, hφ.isComparisonFunction, hT⟩
  exact hφ.monotoneOn_comparisonSeriesFull dist_nonneg
    (hφ.isComparisonFunction.iterate_nonneg n dist_nonneg)
    (by simpa using h.dist_iterate_add_succ_le hx₀ 0 n)

end CyclicComparisonContractions

section CompleteCyclicContractions

open Set Filter Function

variable {X : Type*} [MetricSpace X] [CompleteSpace X] {m : ℕ} [NeZero m]
  {φ : ℝ → ℝ} {A : Fin m → Set X} {T : X → X}

/-- On a complete metric space, any Picard orbit of a cyclic $(c)$-comparison contraction with
closed sets converges to a fixed point in $\bigcap_{i=0}^{m-1} A_i$. -/
lemma IsCyclicPhiContraction.exists_tendsto_fixedPt (h : IsCyclicPhiContraction φ A T)
    (hA : ∀ i, IsClosed (A i)) (hφ : IsCComparisonFunction φ) {x₀ : X}
    (hx₀ : x₀ ∈ cyclicUnion A) :
    ∃ p ∈ ⋂ i, A i, IsFixedPt T p ∧ Tendsto (fun n ↦ T^[n] x₀) atTop (nhds p) := by
  have hcauchy : CauchySeq (fun k ↦ T^[k] x₀) :=
    cauchySeq_of_dist_le_of_summable (fun k ↦ (φ^[k]) (dist x₀ (T x₀)))
      (fun k ↦ by simpa using h.dist_iterate_add_succ_le hx₀ 0 k) (hφ.summable_iterate dist_nonneg)
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hcauchy
  obtain ⟨i, hi⟩ := mem_cyclicUnion_iff.mp hx₀
  have hp_inter : p ∈ ⋂ j, A j := mem_iInter.mpr fun j ↦ by
    let idx : ℕ → ℕ := fun k ↦ k * m + (m - i.val + j.val)
    have hidx : Tendsto idx atTop atTop :=
      tendsto_atTop_mono (fun k ↦ by dsimp only [idx, id_eq]; have := NeZero.pos m; nlinarith)
        tendsto_id
    exact (hA j).mem_of_tendsto (hp.comp hidx) (Eventually.of_forall fun k ↦ by
      simpa only [Function.comp_apply, idx, cyclicShiftIndex_periodic i j k] using
        h.1.iterate_mem hi (idx k))
  have hd_tp : Tendsto (fun n ↦ dist (T^[n + 1] x₀) (T p)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_iff_dist_tendsto_zero.mp hp) (fun _ ↦ dist_nonneg) fun n ↦ by
        rw [Function.iterate_succ_apply']
        exact le_trans
          (h.2.2 (cyclicShiftIndex i n) _ (h.1.iterate_mem hi n) p (mem_iInter.mp hp_inter _))
          (h.2.1.apply_le_self dist_nonneg)
  exact ⟨p, hp_inter, (tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr hp)
    (tendsto_iff_dist_tendsto_zero.mpr hd_tp)).symm, hp⟩

/-- On a complete metric space, every cyclic $\varphi$-contraction $T : X \to X$ with respect to
closed sets $A : \mathrm{Fin}\,m \to \mathcal{P}(X)$ ($m \ge 1$) and a Berinde $(c)$-comparison
function $\varphi$ admits a unique fixed point in $\bigcup_{i=0}^{m-1} A_i$. -/
theorem IsCyclicPhiContraction.existsUnique_fixedPt (h : IsCyclicPhiContraction φ A T)
    (hA : ∀ i, IsClosed (A i)) (hφ : IsCComparisonFunction φ) :
    ∃! p, p ∈ cyclicUnion A ∧ IsFixedPt T p := by
  obtain ⟨x₀, hx₀⟩ := h.1.1 0
  obtain ⟨p, hp_inter, hfp, _⟩ :=
    h.exists_tendsto_fixedPt hA hφ (mem_cyclicUnion_iff.mpr ⟨0, hx₀⟩)
  have hp_u : p ∈ cyclicUnion A := mem_cyclicUnion_iff.mpr ⟨0, mem_iInter.mp hp_inter 0⟩
  exact ⟨p, ⟨hp_u, hfp⟩, fun q ⟨hq_u, hq_fp⟩ ↦ h.eq_of_isFixedPt hq_u hp_u hq_fp hfp⟩

variable (hA : ∀ i, IsClosed (A i)) (hcyc : IsCyclicRepresentation A T)
  (hφ : IsCComparisonFunction φ)
  (hT : ∀ i : Fin m, ∀ x ∈ A i,
    ∀ y ∈ A ⟨(i.val + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩, dist (T x) (T y) ≤ φ (dist x y))
include hA hcyc hφ hT

/-- **Păcurar–Rus Cyclic Fixed-Point Theorem** (existence and uniqueness): on a complete metric
space, for a Rus cyclic representation $A : \mathrm{Fin}\,m \to \mathcal{P}(X)$ ($m \ge 1$) of
closed sets for $T$ and a Berinde $(c)$-comparison function $\varphi$ with $d(Tx, Ty) \le
\varphi(d(x, y))$ on consecutive sets, $T$ has a unique fixed point in $\bigcup_{i=0}^{m-1} A_i$.
-/
theorem existsUnique_fixedPt_mem_cyclicUnion : ∃! p, p ∈ cyclicUnion A ∧ IsFixedPt T p :=
  IsCyclicPhiContraction.existsUnique_fixedPt ⟨hcyc, hφ.isComparisonFunction, hT⟩ hA hφ

/-- **Păcurar–Rus Cyclic Fixed-Point Theorem** (Picard convergence): on a complete metric space,
for a Rus cyclic representation $A : \mathrm{Fin}\,m \to \mathcal{P}(X)$ ($m \ge 1$) of closed sets
for $T$ and a Berinde $(c)$-comparison function $\varphi$ with $d(Tx, Ty) \le \varphi(d(x, y))$ on
consecutive sets, every orbit from $x_0 \in \bigcup_{i=0}^{m-1} A_i$ converges to a fixed point
$p \in \bigcup_{i=0}^{m-1} A_i$. -/
theorem tendsto_iterate_of_cyclic_cComparison {p : X} (hp_mem : p ∈ cyclicUnion A)
    (hp : IsFixedPt T p) {x₀ : X} (hx₀ : x₀ ∈ cyclicUnion A) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (nhds p) := by
  have h : IsCyclicPhiContraction φ A T := ⟨hcyc, hφ.isComparisonFunction, hT⟩
  obtain ⟨q, hq_inter, hq_fp, hq_tend⟩ := h.exists_tendsto_fixedPt hA hφ hx₀
  have hqp : q = p := h.eq_of_isFixedPt
    (mem_cyclicUnion_iff.mpr ⟨0, mem_iInter.mp hq_inter 0⟩) hp_mem hq_fp hp
  rwa [hqp] at hq_tend

/-- **Păcurar–Rus Cyclic Fixed-Point Theorem** (a posteriori error bound): on a complete metric
space, for a Rus cyclic representation $A : \mathrm{Fin}\,m \to \mathcal{P}(X)$ ($m \ge 1$) of
closed sets for $T$, a Berinde $(c)$-comparison function $\varphi$ with $d(Tx, Ty) \le
\varphi(d(x, y))$ on consecutive sets, a fixed point $p \in \bigcup_{i=0}^{m-1} A_i$, and
$x_0 \in \bigcup_{i=0}^{m-1} A_i$,
$d(T^{[n]}(x_0), p) \le S_\varphi(d(T^{[n]}(x_0), T^{[n+1]}(x_0)))$. -/
theorem dist_iterate_le_comparisonSeriesFull_dist_succ {p : X} (hp_mem : p ∈ cyclicUnion A)
    (hp : IsFixedPt T p) {x₀ : X} (hx₀ : x₀ ∈ cyclicUnion A) (n : ℕ) :
    dist (T^[n] x₀) p ≤ comparisonSeriesFull φ (dist (T^[n] x₀) (T^[n + 1] x₀)) := by
  have h : IsCyclicPhiContraction φ A T := ⟨hcyc, hφ.isComparisonFunction, hT⟩
  have htend_shift : Tendsto (fun k ↦ T^[n + k] x₀) atTop (nhds p) := by
    simpa only [Nat.add_comm] using (tendsto_add_atTop_iff_nat n).mpr
      (tendsto_iterate_of_cyclic_cComparison hA hcyc hφ hT hp_mem hp hx₀)
  rw [comparisonSeriesFull_apply]
  simpa only [Nat.add_zero] using
    dist_le_tsum_of_dist_le_of_tendsto₀ (f := fun k ↦ T^[n + k] x₀)
      (fun k ↦ (φ^[k]) (dist (T^[n] x₀) (T^[n + 1] x₀)))
      (fun k ↦ by simpa only [Nat.add_assoc] using h.dist_iterate_add_succ_le hx₀ n k)
      (hφ.summable_iterate dist_nonneg) htend_shift

/-- **Păcurar–Rus Cyclic Fixed-Point Theorem** (a priori error bound): on a complete metric space,
for a Rus cyclic representation $A : \mathrm{Fin}\,m \to \mathcal{P}(X)$ ($m \ge 1$) of closed sets
for $T$, a Berinde $(c)$-comparison function $\varphi$ with $d(Tx, Ty) \le \varphi(d(x, y))$ on
consecutive sets, a fixed point $p \in \bigcup_{i=0}^{m-1} A_i$, and
$x_0 \in \bigcup_{i=0}^{m-1} A_i$, $d(T^{[n]}(x_0), p) \le S_\varphi(\varphi^{[n]}(d(x_0, Tx_0)))$.
-/
theorem dist_iterate_le_comparisonSeriesFull_iterate {p : X} (hp_mem : p ∈ cyclicUnion A)
    (hp : IsFixedPt T p) {x₀ : X} (hx₀ : x₀ ∈ cyclicUnion A) (n : ℕ) :
    dist (T^[n] x₀) p ≤ comparisonSeriesFull φ ((φ^[n]) (dist x₀ (T x₀))) :=
  le_trans (dist_iterate_le_comparisonSeriesFull_dist_succ hA hcyc hφ hT hp_mem hp hx₀ n)
    (comparisonSeriesFull_dist_iterate_succ_le hcyc hφ hT hx₀ n)

/-- **Păcurar–Rus Cyclic Fixed-Point Theorem** (retraction-displacement bound): on a complete
metric space, for a Rus cyclic representation $A : \mathrm{Fin}\,m \to \mathcal{P}(X)$ ($m \ge 1$)
of closed sets for $T$, a Berinde $(c)$-comparison function $\varphi$ with $d(Tx, Ty) \le
\varphi(d(x, y))$ on consecutive sets, a fixed point $p \in \bigcup_{i=0}^{m-1} A_i$, and
$x \in \bigcup_{i=0}^{m-1} A_i$, $d(x, p) \le S_\varphi(d(x, Tx))$. -/
theorem dist_le_comparisonSeriesFull_dist {p : X} (hp_mem : p ∈ cyclicUnion A)
    (hp : IsFixedPt T p) {x : X} (hx : x ∈ cyclicUnion A) :
    dist x p ≤ comparisonSeriesFull φ (dist x (T x)) := by
  simpa using dist_iterate_le_comparisonSeriesFull_dist_succ hA hcyc hφ hT hp_mem hp hx 0

end CompleteCyclicContractions

section CyclicWitnesses

open Set Filter Function

/-- Two-set cyclic family $A_0 = [-1, 0]$, $A_1 = [0, 1]$ on $\mathbb{R}$. -/
@[expose]
def cyclicWitnessSets (i : Fin 2) : Set ℝ := if i = 0 then Icc (-1) 0 else Icc 0 1

/-- Unfolding identity for `cyclicWitnessSets i`. -/
lemma cyclicWitnessSets_def (i : Fin 2) :
    cyclicWitnessSets i = if i = 0 then Icc (-1) 0 else Icc 0 1 := rfl

/-- The zeroth set in `cyclicWitnessSets` is $[-1, 0]$. -/
@[simp, grind =]
lemma cyclicWitnessSets_zero : cyclicWitnessSets 0 = Icc (-1) 0 := rfl

/-- The first set in `cyclicWitnessSets` is $[0, 1]$. -/
@[simp, grind =]
lemma cyclicWitnessSets_one : cyclicWitnessSets 1 = Icc 0 1 := rfl

/-- Discontinuous cyclic mapping on $\mathbb{R}$: $T(x) = 1/3$ for $x \le -1$, $-x/4$
for $-1 < x \le 1$, and $0$ for $x > 1$. -/
@[expose]
noncomputable def cyclicWitnessMap (x : ℝ) : ℝ :=
  if x ≤ -1 then 1 / 3 else if x ≤ 1 then -x / 4 else 0

/-- Unfolding identity for `cyclicWitnessMap`. -/
lemma cyclicWitnessMap_def :
    cyclicWitnessMap = fun x : ℝ ↦ if x ≤ -1 then 1 / 3 else if x ≤ 1 then -x / 4 else 0 := rfl

/-- Evaluation formula for `cyclicWitnessMap x`. -/
lemma cyclicWitnessMap_apply (x : ℝ) :
    cyclicWitnessMap x = if x ≤ -1 then 1 / 3 else if x ≤ 1 then -x / 4 else 0 := rfl

private lemma fin_two_shift_zero :
    (⟨((0 : Fin 2).val + 1) % 2, Nat.mod_lt _ (NeZero.pos 2)⟩ : Fin 2) = 1 := rfl

private lemma fin_two_shift_one :
    (⟨((1 : Fin 2).val + 1) % 2, Nat.mod_lt _ (NeZero.pos 2)⟩ : Fin 2) = 0 := rfl

/-- Both sets $A_0 = [-1, 0]$ and $A_1 = [0, 1]$ in `cyclicWitnessSets` are closed in
$\mathbb{R}$. -/
theorem isClosed_cyclicWitnessSets : ∀ i : Fin 2, IsClosed (cyclicWitnessSets i) :=
  Fin.forall_fin_two.mpr ⟨isClosed_Icc, isClosed_Icc⟩

/-- The cyclic union $A_0 \cup A_1$ of `cyclicWitnessSets` equals $[-1, 1]$. -/
theorem cyclicUnion_cyclicWitnessSets : cyclicUnion cyclicWitnessSets = Icc (-1) 1 := by
  rw [← Icc_union_Icc_eq_Icc (a := -1) (b := 0) (c := 1) (by norm_num) (by norm_num)]
  ext x
  simp only [mem_cyclicUnion_iff, Fin.exists_fin_two, cyclicWitnessSets_zero,
    cyclicWitnessSets_one, mem_union]

/-- The pair $A_0 = [-1, 0]$, $A_1 = [0, 1]$ forms a Rus cyclic representation for
`cyclicWitnessMap`. -/
theorem isCyclicRepresentation_cyclicWitness :
    IsCyclicRepresentation cyclicWitnessSets cyclicWitnessMap := by
  rw [isCyclicRepresentation_iff]
  refine ⟨Fin.forall_fin_two.mpr ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · intro x hx
    rw [cyclicWitnessSets_zero, mem_Icc] at hx
    rw [fin_two_shift_zero, cyclicWitnessSets_one, mem_Icc]
    by_cases hx1 : x ≤ -1
    · simp only [cyclicWitnessMap, hx1, ↓reduceIte]
      norm_num
    · have hle1 : x ≤ 1 := by linarith
      simp only [cyclicWitnessMap, hx1, hle1, ↓reduceIte]
      constructor <;> linarith
  · intro x hx
    rw [cyclicWitnessSets_one, mem_Icc] at hx
    rw [fin_two_shift_one, cyclicWitnessSets_zero, mem_Icc]
    have hx1 : ¬ x ≤ -1 := by linarith
    simp only [cyclicWitnessMap, hx1, hx.2, ↓reduceIte]
    constructor <;> linarith

/-- `cyclicWitnessMap` is discontinuous at $-1$ within $A_0 \cup A_1 = [-1, 1]$. -/
theorem not_continuousWithinAt_cyclicWitnessMap_neg_one :
    ¬ ContinuousWithinAt cyclicWitnessMap (cyclicUnion cyclicWitnessSets) (-1) := by
  intro hcw
  have hseq_mem : ∀ n : ℕ, (-1 : ℝ) + 1 / ((n : ℝ) + 1) ∈ cyclicUnion cyclicWitnessSets :=
    fun n ↦ by
      rw [cyclicUnion_cyclicWitnessSets, mem_Icc]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      constructor <;> linarith
  have hnhds : Tendsto (fun n : ℕ ↦ (-1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (nhds (-1)) := by
    simpa using (tendsto_const_nhds (x := (-1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hseq_tend := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hnhds
    (Eventually.of_forall hseq_mem)
  have ht1 : Tendsto (fun n : ℕ ↦ cyclicWitnessMap ((-1 : ℝ) + 1 / ((n : ℝ) + 1)))
      atTop (nhds (1 / 3)) := by
    have hc : Tendsto (fun n : ℕ ↦ cyclicWitnessMap ((-1 : ℝ) + 1 / ((n : ℝ) + 1)))
        atTop (nhds (cyclicWitnessMap (-1))) := hcw.tendsto.comp hseq_tend
    have hval : cyclicWitnessMap (-1) = 1 / 3 := by simp [cyclicWitnessMap]
    rwa [hval] at hc
  have ht2 : Tendsto (fun n : ℕ ↦ cyclicWitnessMap ((-1 : ℝ) + 1 / ((n : ℝ) + 1)))
      atTop (nhds (1 / 4)) := by
    have heq : (fun n : ℕ ↦ cyclicWitnessMap ((-1 : ℝ) + 1 / ((n : ℝ) + 1))) =
        fun (n : ℕ) ↦ (1 / 4 : ℝ) - (1 / 4) * (1 / ((n : ℝ) + 1)) := funext fun n ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have hnle : ¬ ((-1 : ℝ) + 1 / ((n : ℝ) + 1) ≤ -1) := by linarith
      have hle_one : (-1 : ℝ) + 1 / ((n : ℝ) + 1) ≤ 1 := by linarith
      simp only [cyclicWitnessMap, hnle, hle_one, ↓reduceIte]
      ring
    rw [heq]
    simpa using (tendsto_const_nhds (x := (1 / 4 : ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 4 : ℝ))
  linarith [tendsto_nhds_unique ht1 ht2]

/-- `cyclicWitnessMap` is not continuous on $A_0 \cup A_1 = [-1, 1]$. -/
theorem not_continuousOn_cyclicWitnessMap_cyclicUnion :
    ¬ ContinuousOn cyclicWitnessMap (cyclicUnion cyclicWitnessSets) := fun h ↦
  not_continuousWithinAt_cyclicWitnessMap_neg_one
    (h (-1) (by rw [cyclicUnion_cyclicWitnessSets, mem_Icc]; norm_num))

private lemma dist_cyclicWitnessMap_le {x y : ℝ} (hx : x ∈ Icc (-1) 0) (hy : y ∈ Icc 0 1) :
    dist (cyclicWitnessMap x) (cyclicWitnessMap y) ≤
      piecewiseLinearComparison (1 / 2) (1 / 3) (dist x y) := by
  rcases hx with ⟨hx_lo, hx_hi⟩
  rcases hy with ⟨hy_lo, hy_hi⟩
  have hxy_dist : dist x y = y - x := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
  have hy_nle : ¬ y ≤ -1 := by linarith
  have hTy : cyclicWitnessMap y = -y / 4 := by simp [cyclicWitnessMap, hy_nle, hy_hi]
  rw [hxy_dist, hTy]
  by_cases hx1 : x ≤ -1
  · have hxeq : x = -1 := le_antisymm hx1 hx_lo
    subst hxeq
    simp only [cyclicWitnessMap, le_refl, ↓reduceIte]
    have hdist_val : dist (1 / 3 : ℝ) (-y / 4) = 1 / 3 + y / 4 := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      ring
    rw [hdist_val]
    by_cases hd1 : y - -1 ≤ 1
    · rw [piecewiseLinearComparison_of_le_one hd1]
      linarith
    · rw [piecewiseLinearComparison_of_gt_one (not_le.mp hd1)]
      linarith
  · have hx_le1 : x ≤ 1 := by linarith
    simp only [cyclicWitnessMap, hx1, hx_le1, ↓reduceIte]
    have hsub : -x / 4 - -y / 4 = (y - x) / 4 := by ring
    have hdist_val : dist (-x / 4) (-y / 4) = (y - x) / 4 := by
      rw [Real.dist_eq, hsub, abs_of_nonneg (by linarith)]
    rw [hdist_val]
    by_cases hd1 : y - x ≤ 1
    · rw [piecewiseLinearComparison_of_le_one hd1]
      linarith
    · rw [piecewiseLinearComparison_of_gt_one (not_le.mp hd1)]
      linarith

/-- Discontinuous $m = 2$ cyclic $(c)$-comparison contraction witness on $\mathbb{R}$: both
`cyclicWitnessMap` (on $A_0 \cup A_1 = [-1, 1]$) and $\varphi_{1/2, 1/3}$ (at $1$) are
discontinuous, yet `IsCyclicPhiContraction` holds on closed sets. -/
theorem isCyclicPhiContraction_cyclicWitness :
    IsCyclicPhiContraction (piecewiseLinearComparison (1 / 2) (1 / 3))
      cyclicWitnessSets cyclicWitnessMap := by
  have hφ : IsCComparisonFunction (piecewiseLinearComparison (1 / 2) (1 / 3)) :=
    isCComparisonFunction_piecewiseLinearComparison (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  refine isCyclicPhiContraction_iff.mpr
    ⟨isCyclicRepresentation_cyclicWitness, hφ.isComparisonFunction,
    Fin.forall_fin_two.mpr ⟨fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩⟩
  · rw [cyclicWitnessSets_zero] at hx
    rw [fin_two_shift_zero, cyclicWitnessSets_one] at hy
    exact dist_cyclicWitnessMap_le hx hy
  · rw [cyclicWitnessSets_one] at hx
    rw [fin_two_shift_one, cyclicWitnessSets_zero] at hy
    rw [dist_comm (cyclicWitnessMap x), dist_comm x y]
    exact dist_cyclicWitnessMap_le hy hx

/-- The Păcurar–Rus cyclic fixed-point theorem yields a unique fixed point in $[-1, 1]$ for
`cyclicWitnessMap`. -/
theorem existsUnique_fixedPt_cyclicWitness :
    ∃! p, p ∈ cyclicUnion cyclicWitnessSets ∧ IsFixedPt cyclicWitnessMap p :=
  isCyclicPhiContraction_cyclicWitness.existsUnique_fixedPt isClosed_cyclicWitnessSets <|
    isCComparisonFunction_piecewiseLinearComparison (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)

/-- Non-tautology witness for `IsCyclicRepresentation`: two nonempty singletons $\{0\}$ and $\{1\}$
in $\mathbb{R}$ do not form a Rus cyclic representation for the identity map. -/
theorem not_isCyclicRepresentation_id_singleton_pair :
    ¬ IsCyclicRepresentation (fun i : Fin 2 ↦ if i = 0 then ({0} : Set ℝ) else {1}) id := by
  intro h
  have hmem := h.2 0 (mem_singleton (0 : ℝ))
  rw [fin_two_shift_zero] at hmem
  simp at hmem

/-- Reflection $x \mapsto -x$ forms a Rus cyclic representation on $A_0 = [-1, 0]$,
$A_1 = [0, 1]$. -/
theorem isCyclicRepresentation_neg_cyclicWitnessSets :
    IsCyclicRepresentation cyclicWitnessSets (fun x : ℝ ↦ -x) := by
  rw [isCyclicRepresentation_iff]
  refine ⟨Fin.forall_fin_two.mpr ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · intro x hx
    rw [cyclicWitnessSets_zero, mem_Icc] at hx
    rw [fin_two_shift_zero, cyclicWitnessSets_one, mem_Icc]
    constructor <;> linarith
  · intro x hx
    rw [cyclicWitnessSets_one, mem_Icc] at hx
    rw [fin_two_shift_one, cyclicWitnessSets_zero, mem_Icc]
    constructor <;> linarith

/-- Reflection $x \mapsto -x$ on $A_0 = [-1, 0]$, $A_1 = [0, 1]$ is not a cyclic
$\varphi$-contraction for any comparison function $\varphi$. -/
theorem not_exists_isCyclicPhiContraction_neg :
    ¬ ∃ φ, IsCyclicPhiContraction φ cyclicWitnessSets (fun x : ℝ ↦ -x) := by
  rintro ⟨φ, _, hφ, hT⟩
  have hle := hT 0 (-1) (by simp) 1 (by simp)
  have hd : dist (-(-1 : ℝ)) (-1) = 2 ∧ dist (-1 : ℝ) 1 = 2 := by norm_num [Real.dist_eq]
  rw [hd.1, hd.2] at hle
  exact lt_irrefl (2 : ℝ) (lt_of_le_of_lt hle (hφ.apply_lt_self two_pos))

end CyclicWitnesses
