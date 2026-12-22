module

public import Mathlib.Topology.MetricSpace.Holder

/-!
# Breakpoint Subintervals, Open Monotonicity Cylinders, and Summable Cylinder Variation

This module develops the geometric and regularity notions associated with finite breakpoint
partitions of the half-open unit interval $[0, 1)$ for real maps $T: \mathbb{R} \to \mathbb{R}$:

1. **Breakpoint branch subintervals and open monotonicity cylinders**: open monotonicity branches
   $(b_i, b_{i+1})$ (`Dynamics.openBranch`), half-open branch atoms $[b_i, b_{i+1})$
   (`Dynamics.branchAtom`), open branch images $T((b_i, b_{i+1}))$ (`Dynamics.openBranchImage`),
   and rank-$n$ open monotonicity cylinders (`Dynamics.openCylinder`).
2. **Rank-$n$ cylinder variation and $p$-summability**: `Dynamics.cylinderVariation`,
   `Dynamics.HasSummableCylinderVariation`, `Dynamics.HasPSummableCylinderVariation`, and the
   sufficiency theorems `HolderOnWith.hasPSummableCylinderVariation_of_diam_le` and
   `HolderOnWith.hasSummableCylinderVariation_of_diam_le` under geometric cylinder diameter decay.
3. **Single-branch unit breakpoint and non-vacuity / non-tautology witnesses**:
   `Dynamics.unitBreakpoint`, failure of $p$-summable and summable cylinder variation for the
   identity map and identity observable
   (`Dynamics.not_hasPSummableCylinderVariation_id_unitBreakpoint`,
   `Dynamics.not_hasSummableCylinderVariation_id_unitBreakpoint`), and positive witnesses on the
   dyadic doubling map.

## Main declarations

- `Dynamics.openBranch`, `Dynamics.branchAtom`, `Dynamics.openBranchImage`, `Dynamics.openCylinder`
- `Dynamics.cylinderVariation`, `Dynamics.HasSummableCylinderVariation`,
  `Dynamics.HasPSummableCylinderVariation`
- `HolderOnWith.hasPSummableCylinderVariation_of_diam_le`,
  `HolderOnWith.hasSummableCylinderVariation_of_diam_le`
- `Dynamics.unitBreakpoint`,
  `Dynamics.not_hasPSummableCylinderVariation_id_unitBreakpoint`,
  `Dynamics.not_hasSummableCylinderVariation_id_unitBreakpoint`

## Source correspondence

- Section: module overview.
- Definition:
  `Dynamics.openBranch`, `Dynamics.openBranch_def`, `Dynamics.branchAtom`,
  `Dynamics.branchAtom_def`, `Dynamics.openBranchImage`, `Dynamics.openBranchImage_def`.
- Theorem:
  `Dynamics.openCylinder`, `Dynamics.openCylinder_def`, `Dynamics.openCylinder_zero`,
  `Dynamics.openCylinder_one_of_subset`, `Dynamics.openCylinder_succ`,
  `Dynamics.openCylinder_subset_Ico`.
- Definition:
  `Dynamics.cylinderVariation`, `Dynamics.cylinderVariation_def`,
  `Dynamics.HasSummableCylinderVariation`, `Dynamics.hasSummableCylinderVariation_iff`,
  `Dynamics.HasPSummableCylinderVariation`, `Dynamics.hasPSummableCylinderVariation_iff`,
  `Dynamics.hasPSummableCylinderVariation_one_iff`.
- Proposition:
  `HolderOnWith.hasPSummableCylinderVariation_of_diam_le`,
  `HolderOnWith.hasSummableCylinderVariation_of_diam_le`.
- Theorem (part (4) & witnesses):
  `Dynamics.unitBreakpoint`, `Dynamics.strictMono_unitBreakpoint`,
  `Dynamics.not_hasPSummableCylinderVariation_id_unitBreakpoint`,
  `Dynamics.not_hasSummableCylinderVariation_id_unitBreakpoint`,
  `Dynamics.exists_hasPSummableCylinderVariation`,
  `Dynamics.exists_hasSummableCylinderVariation`,
  `Dynamics.exists_not_hasPSummableCylinderVariation`,
  `Dynamics.exists_not_hasSummableCylinderVariation`.
-/

@[expose] public section

namespace Dynamics

section BranchSubintervalsAndCylinders

open Function Set

/-- The $i$-th open monotonicity subinterval $(b_i, b_{i+1}) \subseteq \mathbb{R}$ associated with
a breakpoint tuple `b : Fin (N + 1) → ℝ`. -/
def openBranch {N : ℕ} (b : Fin (N + 1) → ℝ) (i : Fin N) : Set ℝ := Ioo (b i.castSucc) (b i.succ)

lemma openBranch_def {N : ℕ} (b : Fin (N + 1) → ℝ) (i : Fin N) :
    openBranch b i = Set.Ioo (b i.castSucc) (b i.succ) := rfl

@[simp, grind =]
lemma mem_openBranch_iff {N : ℕ} {b : Fin (N + 1) → ℝ} {i : Fin N} {x : ℝ} :
    x ∈ openBranch b i ↔ b i.castSucc < x ∧ x < b i.succ := Iff.rfl

/-- The $i$-th half-open branch atom $[b_i, b_{i+1}) \subseteq \mathbb{R}$ associated with a
breakpoint tuple `b : Fin (N + 1) → ℝ`. -/
def branchAtom {N : ℕ} (b : Fin (N + 1) → ℝ) (i : Fin N) : Set ℝ := Ico (b i.castSucc) (b i.succ)

lemma branchAtom_def {N : ℕ} (b : Fin (N + 1) → ℝ) (i : Fin N) :
    branchAtom b i = Set.Ico (b i.castSucc) (b i.succ) := rfl

@[simp, grind =]
lemma mem_branchAtom_iff {N : ℕ} {b : Fin (N + 1) → ℝ} {i : Fin N} {x : ℝ} :
    x ∈ branchAtom b i ↔ b i.castSucc ≤ x ∧ x < b i.succ := Iff.rfl

/-- Every open monotonicity branch $(b_i, b_{i+1})$ is contained in its half-open branch atom
$[b_i, b_{i+1})$. -/
lemma openBranch_subset_branchAtom {N : ℕ} (b : Fin (N + 1) → ℝ) (i : Fin N) :
    openBranch b i ⊆ branchAtom b i := Ioo_subset_Ico_self

/-- Forward image $T((b_i, b_{i+1})) \subseteq \mathbb{R}$ of the $i$-th open monotonicity branch
under $T : \mathbb{R} \to \mathbb{R}$. -/
def openBranchImage (T : ℝ → ℝ) {N : ℕ} (b : Fin (N + 1) → ℝ) (i : Fin N) : Set ℝ :=
  T '' openBranch b i

lemma openBranchImage_def (T : ℝ → ℝ) {N : ℕ} (b : Fin (N + 1) → ℝ) (i : Fin N) :
    openBranchImage T b i = T '' openBranch b i := rfl

@[simp, grind =]
lemma mem_openBranchImage_iff {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ} {i : Fin N} {y : ℝ} :
    y ∈ openBranchImage T b i ↔ ∃ x ∈ openBranch b i, T x = y := Iff.rfl

/-- Rank-$n$ open monotonicity cylinder $\{x \in [0, 1) : \forall k < n,\, T^k(x) \in (b_{w_k},
b_{w_k + 1})\} \subseteq \mathbb{R}$ associated with `T : ℝ → ℝ` and `b : Fin (N + 1) → ℝ`. -/
def openCylinder (T : ℝ → ℝ) {N : ℕ} (b : Fin (N + 1) → ℝ) (n : ℕ) (w : Fin n → Fin N) : Set ℝ :=
  {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ k : Fin n, (T^[k.val]) x ∈ openBranch b (w k)}

lemma openCylinder_def (T : ℝ → ℝ) {N : ℕ} (b : Fin (N + 1) → ℝ) (n : ℕ) (w : Fin n → Fin N) :
    openCylinder T b n w =
      {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ k : Fin n, (T^[k.val]) x ∈ openBranch b (w k)} := rfl

@[simp, grind =]
lemma mem_openCylinder_iff {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ} {n : ℕ}
    {w : Fin n → Fin N} {x : ℝ} :
    x ∈ openCylinder T b n w ↔
      x ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ k : Fin n, (T^[k.val]) x ∈ openBranch b (w k) := Iff.rfl

@[simp, grind =]
lemma openCylinder_zero (T : ℝ → ℝ) {N : ℕ} (b : Fin (N + 1) → ℝ) (w : Fin 0 → Fin N) :
    openCylinder T b 0 w = Set.Ico (0 : ℝ) 1 := by ext x; simp

/-- When the initial open branch `openBranch b (w 0)` is contained in $[0, 1)$, the rank-$1$ open
cylinder `openCylinder T b 1 w` coincides with `openBranch b (w 0)`. -/
lemma openCylinder_one_of_subset (T : ℝ → ℝ) {N : ℕ} {b : Fin (N + 1) → ℝ} {w : Fin 1 → Fin N}
    (hsub : openBranch b (w 0) ⊆ Set.Ico (0 : ℝ) 1) :
    openCylinder T b 1 w = openBranch b (w 0) := by
  ext x
  simp only [mem_openCylinder_iff, Fin.forall_fin_one, Fin.val_zero, iterate_zero, id_eq]
  exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨hsub hx, hx⟩⟩

/-- Recursive decomposition of a rank-$(n + 1)$ open monotonicity cylinder into the rank-$n$ prefix
cylinder intersected with the $n$-th iterate preimage of the final open branch. -/
lemma openCylinder_succ (T : ℝ → ℝ) {N : ℕ} (b : Fin (N + 1) → ℝ) (n : ℕ)
    (w : Fin (n + 1) → Fin N) :
    openCylinder T b (n + 1) w =
      openCylinder T b n (fun k ↦ w k.castSucc) ∩ (T^[n]) ⁻¹' openBranch b (w (Fin.last n)) := by
  ext x
  simp only [mem_openCylinder_iff, Fin.forall_fin_succ', Fin.val_castSucc, Fin.val_last,
    mem_inter_iff, mem_preimage, and_assoc]

/-- Every rank-$n$ open monotonicity cylinder is contained in $[0, 1)$. -/
lemma openCylinder_subset_Ico (T : ℝ → ℝ) {N : ℕ} (b : Fin (N + 1) → ℝ) (n : ℕ)
    (w : Fin n → Fin N) : openCylinder T b n w ⊆ Set.Ico (0 : ℝ) 1 := fun _ hx ↦ hx.1

end BranchSubintervalsAndCylinders

section CylinderVariationSummability

open Filter Function Set
open scoped NNReal

/-- The $n$-th cylinder variation $\mathrm{var}_n(T, b, \varphi) = \sup \{|\varphi(x) - \varphi(y)|
: w \in \{0, \dots, N - 1\}^n,\, x, y \in C_n(T, b, w)\}$ of an observable $\varphi : \mathbb{R} \to
\mathbb{R}$ across all rank-$n$ open monotonicity cylinders. -/
noncomputable def cylinderVariation (T : ℝ → ℝ) {N : ℕ} (b : Fin (N + 1) → ℝ) (φ : ℝ → ℝ)
    (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (w : Fin n → Fin N) (x y : ℝ),
    x ∈ openCylinder T b n w ∧ y ∈ openCylinder T b n w ∧ r = |φ x - φ y|}

lemma cylinderVariation_def (T : ℝ → ℝ) {N : ℕ} (b : Fin (N + 1) → ℝ) (φ : ℝ → ℝ) (n : ℕ) :
    cylinderVariation T b φ n =
      sSup {r : ℝ | ∃ (w : Fin n → Fin N) (x y : ℝ),
        x ∈ openCylinder T b n w ∧ y ∈ openCylinder T b n w ∧ r = |φ x - φ y|} := rfl

/-- Cylinder variation is always nonnegative. -/
lemma cylinderVariation_nonneg (T : ℝ → ℝ) {N : ℕ} (b : Fin (N + 1) → ℝ) (φ : ℝ → ℝ) (n : ℕ) :
    0 ≤ cylinderVariation T b φ n :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, hr⟩ ↦ hr ▸ abs_nonneg _

@[simp]
lemma cylinderVariation_const (T : ℝ → ℝ) {N : ℕ} (b : Fin (N + 1) → ℝ) (c : ℝ) (n : ℕ) :
    cylinderVariation T b (fun _ ↦ c) n = 0 := by
  refine le_antisymm (Real.sSup_le (fun _ ⟨_, _, _, _, _, hr⟩ ↦ ?_) le_rfl)
    (cylinderVariation_nonneg T b _ n)
  rw [hr, sub_self, abs_zero]

/-- Whenever $|\varphi|$ is bounded above on $[0, 1)$, the oscillation $|\varphi(x) - \varphi(y)|$
on any rank-$n$ open cylinder is bounded by `cylinderVariation T b φ n`. -/
lemma abs_sub_le_cylinderVariation {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ} {φ : ℝ → ℝ}
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.Ico 0 1)) {n : ℕ} {w : Fin n → Fin N} {x y : ℝ}
    (hx : x ∈ openCylinder T b n w) (hy : y ∈ openCylinder T b n w) :
    |φ x - φ y| ≤ cylinderVariation T b φ n := by
  obtain ⟨M, hM⟩ := hbdd
  refine le_csSup ⟨M + M, ?_⟩ ⟨w, x, y, hx, hy, rfl⟩
  rintro _ ⟨w', x', y', hx', hy', rfl⟩
  have hxM : |φ x'| ≤ M := hM ⟨x', openCylinder_subset_Ico T b n w' hx', rfl⟩
  have hyM : |φ y'| ≤ M := hM ⟨y', openCylinder_subset_Ico T b n w' hy', rfl⟩
  exact (abs_sub (φ x') (φ y')).trans (add_le_add hxM hyM)

/-- Any nonnegative upper bound `B` for $|\varphi(x) - \varphi(y)|$ across all rank-$n$ open
cylinders bounds `cylinderVariation T b φ n`. -/
lemma cylinderVariation_le_of_forall_le {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ} {φ : ℝ → ℝ}
    {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ (w : Fin n → Fin N) (x y : ℝ),
      x ∈ openCylinder T b n w → y ∈ openCylinder T b n w → |φ x - φ y| ≤ B) :
    cylinderVariation T b φ n ≤ B :=
  Real.sSup_le (fun _ ⟨w, x, y, hx, hy, hr⟩ ↦ hr ▸ hle w x y hx hy) hB

/-- Summable cylinder variation predicate $\sum_{n=1}^\infty \mathrm{var}_n(T, b, \varphi) <
\infty$, guarded by boundedness of $|\varphi|$ on $[0, 1)$ to prevent unbounded `sSup` defaults. -/
def HasSummableCylinderVariation (T : ℝ → ℝ) {N : ℕ} (b : Fin (N + 1) → ℝ) (φ : ℝ → ℝ) : Prop :=
  BddAbove ((fun x ↦ |φ x|) '' Set.Ico 0 1) ∧
    Summable (fun k : ℕ ↦ cylinderVariation T b φ (k + 1))

lemma hasSummableCylinderVariation_def (T : ℝ → ℝ) {N : ℕ} (b : Fin (N + 1) → ℝ) (φ : ℝ → ℝ) :
    HasSummableCylinderVariation T b φ =
      (BddAbove ((fun x ↦ |φ x|) '' Set.Ico 0 1) ∧
        Summable (fun k : ℕ ↦ cylinderVariation T b φ (k + 1))) := rfl

@[simp, grind =]
lemma hasSummableCylinderVariation_iff {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ} {φ : ℝ → ℝ} :
    HasSummableCylinderVariation T b φ ↔
      BddAbove ((fun x ↦ |φ x|) '' Set.Ico 0 1) ∧
        Summable (fun k : ℕ ↦ cylinderVariation T b φ (k + 1)) := Iff.rfl

namespace HasSummableCylinderVariation

lemma bddAbove {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ} {φ : ℝ → ℝ}
    (h : HasSummableCylinderVariation T b φ) : BddAbove ((fun x ↦ |φ x|) '' Set.Ico 0 1) := h.1

lemma summable {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ} {φ : ℝ → ℝ}
    (h : HasSummableCylinderVariation T b φ) :
    Summable (fun k : ℕ ↦ cylinderVariation T b φ (k + 1)) := h.2

end HasSummableCylinderVariation

/-- $p$-summable cylinder variation predicate $\sum_{n=1}^\infty \mathrm{var}_n(T, b, \varphi)^p <
\infty$ ($p > 0$), guarded by boundedness of $|\varphi|$ on $[0, 1)$. -/
def HasPSummableCylinderVariation (p : ℝ) (T : ℝ → ℝ) {N : ℕ} (b : Fin (N + 1) → ℝ)
    (φ : ℝ → ℝ) : Prop :=
  0 < p ∧ BddAbove ((fun x ↦ |φ x|) '' Set.Ico 0 1) ∧
    Summable (fun k : ℕ ↦ (cylinderVariation T b φ (k + 1)) ^ p)

lemma hasPSummableCylinderVariation_def (p : ℝ) (T : ℝ → ℝ) {N : ℕ} (b : Fin (N + 1) → ℝ)
    (φ : ℝ → ℝ) :
    HasPSummableCylinderVariation p T b φ =
      (0 < p ∧ BddAbove ((fun x ↦ |φ x|) '' Set.Ico 0 1) ∧
        Summable (fun k : ℕ ↦ (cylinderVariation T b φ (k + 1)) ^ p)) := rfl

@[simp, grind =]
lemma hasPSummableCylinderVariation_iff {p : ℝ} {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}
    {φ : ℝ → ℝ} :
    HasPSummableCylinderVariation p T b φ ↔
      0 < p ∧ BddAbove ((fun x ↦ |φ x|) '' Set.Ico 0 1) ∧
        Summable (fun k : ℕ ↦ (cylinderVariation T b φ (k + 1)) ^ p) := Iff.rfl

namespace HasPSummableCylinderVariation

lemma pos {p : ℝ} {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ} {φ : ℝ → ℝ}
    (h : HasPSummableCylinderVariation p T b φ) : 0 < p := h.1

lemma bddAbove {p : ℝ} {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ} {φ : ℝ → ℝ}
    (h : HasPSummableCylinderVariation p T b φ) : BddAbove ((fun x ↦ |φ x|) '' Set.Ico 0 1) := h.2.1

lemma summable {p : ℝ} {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ} {φ : ℝ → ℝ}
    (h : HasPSummableCylinderVariation p T b φ) :
    Summable (fun k : ℕ ↦ (cylinderVariation T b φ (k + 1)) ^ p) := h.2.2

end HasPSummableCylinderVariation

/-- At exponent $p = 1$, $p$-summable cylinder variation is equivalent to summable cylinder
variation. -/
@[grind =]
lemma hasPSummableCylinderVariation_one_iff {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}
    {φ : ℝ → ℝ} :
    HasPSummableCylinderVariation 1 T b φ ↔ HasSummableCylinderVariation T b φ :=
  ⟨fun h ↦ ⟨h.bddAbove, by simpa using h.summable⟩,
    fun h ↦ ⟨zero_lt_one, h.bddAbove, by simpa using h.summable⟩⟩

/-- If $\varphi$ is $\alpha$-Hölder continuous on $[0, 1)$ ($\alpha > 0$) and rank-$n$ open
cylinder diameters decay geometrically ($\mathrm{diam}(C_n(T, b, w)) \le K \theta^n$ with $K \ge 0$
and $0 \le \theta < 1$), then $\varphi$ has $p$-summable cylinder variation for every $p > 0$. -/
theorem _root_.HolderOnWith.hasPSummableCylinderVariation_of_diam_le {C α : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : HolderOnWith C α φ (Set.Ico 0 1)) (hα : 0 < α)
    {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}
    {K θ : ℝ} (hK : 0 ≤ K) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hdiam : ∀ (n : ℕ) (w : Fin n → Fin N), Metric.diam (openCylinder T b n w) ≤ K * θ ^ n)
    {p : ℝ} (hp : 0 < p) :
    HasPSummableCylinderVariation p T b φ := by
  have hαp : 0 < (α : ℝ) * p := mul_pos hα hp
  have hr_lt1 : θ ^ ((α : ℝ) * p) < 1 := Real.rpow_lt_one hθ0 hθ1 hαp
  have hr_nn : 0 ≤ θ ^ ((α : ℝ) * p) := Real.rpow_nonneg hθ0 _
  have hbdd_φ : BddAbove ((fun x ↦ |φ x|) '' Set.Ico 0 1) := by
    refine ⟨|φ 0| + (C : ℝ) * 1 ^ (α : ℝ), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hd0 := hφ.dist_le hx ⟨le_rfl, zero_lt_one⟩
    rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hx.1] at hd0
    have hx_pow : x ^ (α : ℝ) ≤ 1 ^ (α : ℝ) :=
      Real.rpow_le_rpow hx.1 hx.2.le (NNReal.coe_nonneg α)
    linarith [abs_sub_abs_le_abs_sub (φ x) (φ 0),
      mul_le_mul_of_nonneg_left hx_pow C.coe_nonneg]
  refine ⟨hp, hbdd_φ, Summable.of_nonneg_of_le
    (fun k ↦ Real.rpow_nonneg (cylinderVariation_nonneg T b φ (k + 1)) p) (fun k ↦ ?_)
    (((summable_geometric_of_lt_one hr_nn hr_lt1).comp_injective
      (add_left_injective 1)).mul_left (((C : ℝ) * K ^ (α : ℝ)) ^ p))⟩
  have hvar_le : cylinderVariation T b φ (k + 1) ≤ (C : ℝ) * (K * θ ^ (k + 1)) ^ (α : ℝ) := by
    refine cylinderVariation_le_of_forall_le (by positivity) fun w x y hx hy ↦ ?_
    have hbdd : Bornology.IsBounded (openCylinder T b (k + 1) w) :=
      (Metric.isBounded_Ico 0 1).subset (openCylinder_subset_Ico T b (k + 1) w)
    have hdist : dist x y ≤ K * θ ^ (k + 1) :=
      (Metric.dist_le_diam_of_mem hbdd hx hy).trans (hdiam (k + 1) w)
    have hhol := hφ.dist_le (openCylinder_subset_Ico T b (k + 1) w hx)
      (openCylinder_subset_Ico T b (k + 1) w hy)
    rw [Real.dist_eq] at hhol
    exact hhol.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hdist (NNReal.coe_nonneg α)) C.coe_nonneg)
  calc (cylinderVariation T b φ (k + 1)) ^ p
      ≤ ((C : ℝ) * (K * θ ^ (k + 1)) ^ (α : ℝ)) ^ p :=
        Real.rpow_le_rpow (cylinderVariation_nonneg T b φ (k + 1)) hvar_le hp.le
    _ = ((C : ℝ) * K ^ (α : ℝ)) ^ p * (θ ^ ((α : ℝ) * p)) ^ (k + 1) := by
        rw [Real.mul_rpow hK (pow_nonneg hθ0 _), ← mul_assoc,
          Real.mul_rpow (mul_nonneg C.coe_nonneg (Real.rpow_nonneg hK _))
            (Real.rpow_nonneg (pow_nonneg hθ0 _) _),
          ← Real.rpow_natCast θ (k + 1), ← Real.rpow_mul hθ0, ← Real.rpow_mul hθ0,
          ← Real.rpow_natCast (θ ^ ((α : ℝ) * p)) (k + 1), ← Real.rpow_mul hθ0]
        congr 2; ring

/-- If $\varphi$ is $\alpha$-Hölder continuous on $[0, 1)$ ($\alpha > 0$) and rank-$n$ open
cylinder diameters decay geometrically, then $\varphi$ has summable cylinder variation. -/
theorem _root_.HolderOnWith.hasSummableCylinderVariation_of_diam_le {C α : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : HolderOnWith C α φ (Set.Ico 0 1)) (hα : 0 < α)
    {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}
    {K θ : ℝ} (hK : 0 ≤ K) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hdiam : ∀ (n : ℕ) (w : Fin n → Fin N), Metric.diam (openCylinder T b n w) ≤ K * θ ^ n) :
    HasSummableCylinderVariation T b φ :=
  hasPSummableCylinderVariation_one_iff.mp
    (hφ.hasPSummableCylinderVariation_of_diam_le hα hK hθ0 hθ1 hdiam zero_lt_one)

end CylinderVariationSummability

section UnitBreakpointAndWitnesses

open Filter Function Set
open scoped NNReal

/-- Single-branch unit breakpoint tuple $(0, 1) \in \mathbb{R}^2$. -/
def unitBreakpoint : Fin 2 → ℝ := fun j ↦ if j.val = 0 then 0 else 1

lemma unitBreakpoint_def : unitBreakpoint = fun j : Fin 2 ↦ if j.val = 0 then (0 : ℝ) else 1 := rfl

@[simp]
lemma unitBreakpoint_zero : unitBreakpoint 0 = 0 := rfl

@[simp]
lemma unitBreakpoint_one : unitBreakpoint 1 = 1 := rfl

/-- The single-branch unit breakpoint tuple `(0, 1)` is strictly increasing. -/
lemma strictMono_unitBreakpoint : StrictMono unitBreakpoint := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [unitBreakpoint]

/-- Under the identity map and single-branch unit breakpoint `(0, 1)`, the identity observable fails
`HasPSummableCylinderVariation` for every exponent `p : ℝ`. -/
theorem not_hasPSummableCylinderVariation_id_unitBreakpoint (p : ℝ) :
    ¬ HasPSummableCylinderVariation p id unitBreakpoint id := by
  intro h
  have hge : ∀ k : ℕ,
      (1 / 2 : ℝ) ^ p ≤ (cylinderVariation id unitBreakpoint id (k + 1)) ^ p := fun k ↦ by
    have hmem : ∀ {x : ℝ}, 0 < x → x < 1 →
        x ∈ openCylinder id unitBreakpoint (k + 1) (fun _ ↦ 0) := fun hx0 hx1 ↦ by
      exact ⟨⟨hx0.le, hx1⟩, fun _ ↦ by simp [openBranch_def, hx0, hx1]⟩
    have hle := abs_sub_le_cylinderVariation (φ := id) h.bddAbove
      (hmem (x := 1 / 4) (by norm_num) (by norm_num))
      (hmem (x := 3 / 4) (by norm_num) (by norm_num))
    norm_num at hle
    exact Real.rpow_le_rpow (by norm_num) hle h.pos.le
  obtain ⟨K, hK⟩ := (h.summable.tendsto_atTop_zero.eventually
    (Iio_mem_nhds (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) p))).exists
  linarith [hge K, hK]

/-- Under the identity map and single-branch unit breakpoint `(0, 1)`, the identity observable fails
`HasSummableCylinderVariation`. -/
theorem not_hasSummableCylinderVariation_id_unitBreakpoint :
    ¬ HasSummableCylinderVariation id unitBreakpoint id :=
  fun h ↦ not_hasPSummableCylinderVariation_id_unitBreakpoint 1
    (hasPSummableCylinderVariation_one_iff.mpr h)

private noncomputable def dyadicDoublingMap (x : ℝ) : ℝ := if x < 1 / 2 then 2 * x else 2 * x - 1

private noncomputable def dyadicBreakpoint : Fin 3 → ℝ := fun j ↦ (j.val : ℝ) / 2

private lemma mapsTo_dyadicDoublingMap_Ico :
    MapsTo dyadicDoublingMap (Set.Ico (0 : ℝ) 1) (Set.Ico 0 1) := by
  intro x hx; simp only [dyadicDoublingMap]
  split_ifs with hlt <;> exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma expansion_dyadicDoublingMap_openBranch (i : Fin 2) {x y : ℝ}
    (hx : x ∈ openBranch dyadicBreakpoint i) (hy : y ∈ openBranch dyadicBreakpoint i) :
    2 * |x - y| ≤ |dyadicDoublingMap x - dyadicDoublingMap y| := by
  fin_cases i
  · simp only [mem_openBranch_iff, dyadicBreakpoint, Fin.zero_eta, Fin.val_castSucc, Fin.val_zero,
      CharP.cast_eq_zero, zero_div, Fin.succ_zero_eq_one, Fin.val_one, Nat.cast_one] at hx hy
    simp only [dyadicDoublingMap, hx.2, hy.2, ↓reduceIte,
      show 2 * x - 2 * y = 2 * (x - y) by ring, abs_mul, abs_of_pos (zero_lt_two' ℝ), le_rfl]
  · simp only [mem_openBranch_iff, dyadicBreakpoint, Fin.mk_one, Fin.val_castSucc, Fin.val_one,
      Nat.cast_one, Fin.succ_one_eq_two, Fin.val_two, Nat.cast_ofNat] at hx hy
    have hx' : ¬ x < 1 / 2 := not_lt.mpr hx.1.le
    have hy' : ¬ y < 1 / 2 := not_lt.mpr hy.1.le
    simp only [dyadicDoublingMap, hx', hy', ↓reduceIte,
      show 2 * x - 1 - (2 * y - 1) = 2 * (x - y) by ring, abs_mul, abs_of_pos (zero_lt_two' ℝ),
      le_rfl]

private lemma pow_mul_abs_sub_le_iterate_dyadicDoublingMap (n : ℕ) (w : Fin n → Fin 2)
    {x y : ℝ} (hx : x ∈ openCylinder dyadicDoublingMap dyadicBreakpoint n w)
    (hy : y ∈ openCylinder dyadicDoublingMap dyadicBreakpoint n w) :
    (2 : ℝ) ^ n * |x - y| ≤ |(dyadicDoublingMap^[n]) x - (dyadicDoublingMap^[n]) y| := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [openCylinder_succ] at hx hy
    have h1 := ih (fun k ↦ w k.castSucc) hx.1 hy.1
    have h2 := expansion_dyadicDoublingMap_openBranch (w (Fin.last m)) hx.2 hy.2
    rw [iterate_succ_apply', iterate_succ_apply', pow_succ']
    linarith [mul_le_mul_of_nonneg_left h1 (zero_le_two (α := ℝ))]

private lemma diam_openCylinder_dyadicDoublingMap_le (n : ℕ) (w : Fin n → Fin 2) :
    Metric.diam (openCylinder dyadicDoublingMap dyadicBreakpoint n w) ≤ 1 * (1 / 2 : ℝ) ^ n := by
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
  have hx_it : (dyadicDoublingMap^[n]) x ∈ Set.Ico (0 : ℝ) 1 :=
    (mapsTo_dyadicDoublingMap_Ico.iterate n) hx.1
  have hy_it : (dyadicDoublingMap^[n]) y ∈ Set.Ico (0 : ℝ) 1 :=
    (mapsTo_dyadicDoublingMap_Ico.iterate n) hy.1
  have hle1 : |(dyadicDoublingMap^[n]) x - (dyadicDoublingMap^[n]) y| ≤ 1 :=
    abs_sub_lt_iff.mpr ⟨by linarith [hx_it.2, hy_it.1], by linarith [hy_it.2, hx_it.1]⟩ |>.le
  have hexp := (pow_mul_abs_sub_le_iterate_dyadicDoublingMap n w hx hy).trans hle1
  rw [Real.dist_eq, one_mul, one_div, inv_pow]
  exact (le_inv_mul_iff₀ (pow_pos (zero_lt_two' ℝ) n)).mpr hexp |>.trans_eq (mul_one _)

/-- Non-vacuity witness for `HasPSummableCylinderVariation` on $[0, 1)$ with a strictly monotone
multi-branch partition and non-constant observable. -/
lemma exists_hasPSummableCylinderVariation :
    ∃ (N : ℕ) (T : ℝ → ℝ) (b : Fin (N + 1) → ℝ) (φ : ℝ → ℝ),
      0 < N ∧ StrictMono b ∧ b 0 = 0 ∧ b (Fin.last N) = 1 ∧
      MapsTo T (Set.Ico (0 : ℝ) 1) (Set.Ico 0 1) ∧
      (∃ x y : Set.Ico (0 : ℝ) 1, φ x.val ≠ φ y.val) ∧
      ∀ p : ℝ, 0 < p → HasPSummableCylinderVariation p T b φ := by
  refine ⟨2, dyadicDoublingMap, dyadicBreakpoint, id, zero_lt_two,
    fun i j hij ↦ div_lt_div_of_pos_right (by exact_mod_cast hij) zero_lt_two,
    by simp [dyadicBreakpoint], by simp [dyadicBreakpoint, Fin.last],
    mapsTo_dyadicDoublingMap_Ico, ⟨⟨0, by norm_num⟩, ⟨1 / 2, by norm_num⟩, by norm_num⟩,
    fun p hp ↦ ?_⟩
  exact ((LipschitzWith.id.lipschitzOnWith
    (s := Set.Ico (0 : ℝ) 1)).holderOnWith).hasPSummableCylinderVariation_of_diam_le
    zero_lt_one zero_le_one (by norm_num) (by norm_num)
    diam_openCylinder_dyadicDoublingMap_le hp

/-- Non-vacuity witness for `HasSummableCylinderVariation` on $[0, 1)$ with a strictly monotone
multi-branch partition and non-constant observable. -/
lemma exists_hasSummableCylinderVariation :
    ∃ (N : ℕ) (T : ℝ → ℝ) (b : Fin (N + 1) → ℝ) (φ : ℝ → ℝ),
      0 < N ∧ StrictMono b ∧ b 0 = 0 ∧ b (Fin.last N) = 1 ∧
      MapsTo T (Set.Ico (0 : ℝ) 1) (Set.Ico 0 1) ∧
      (∃ x y : Set.Ico (0 : ℝ) 1, φ x.val ≠ φ y.val) ∧
      HasSummableCylinderVariation T b φ := by
  obtain ⟨N, T, b, φ, hN, hb, hb0, hb1, hT, hφ, hp⟩ := exists_hasPSummableCylinderVariation
  exact ⟨N, T, b, φ, hN, hb, hb0, hb1, hT, hφ,
    hasPSummableCylinderVariation_one_iff.mp (hp 1 zero_lt_one)⟩

/-- Non-tautology witness for `HasPSummableCylinderVariation` on $[0, 1)$ with a non-constant
observable failing $p$-summable cylinder variation for every $p \in \mathbb{R}$. -/
lemma exists_not_hasPSummableCylinderVariation :
    ∃ (N : ℕ) (T : ℝ → ℝ) (b : Fin (N + 1) → ℝ) (φ : ℝ → ℝ),
      0 < N ∧ StrictMono b ∧ b 0 = 0 ∧ b (Fin.last N) = 1 ∧
      MapsTo T (Set.Ico (0 : ℝ) 1) (Set.Ico 0 1) ∧
      (∃ x y : Set.Ico (0 : ℝ) 1, φ x.val ≠ φ y.val) ∧
      ∀ p : ℝ, ¬ HasPSummableCylinderVariation p T b φ :=
  ⟨1, id, unitBreakpoint, id, zero_lt_one, strictMono_unitBreakpoint, rfl, rfl, mapsTo_id _,
    ⟨⟨0, by norm_num⟩, ⟨1 / 2, by norm_num⟩, by norm_num⟩,
    not_hasPSummableCylinderVariation_id_unitBreakpoint⟩

/-- Non-tautology witness for `HasSummableCylinderVariation` on $[0, 1)$ with a non-constant
observable. -/
lemma exists_not_hasSummableCylinderVariation :
    ∃ (N : ℕ) (T : ℝ → ℝ) (b : Fin (N + 1) → ℝ) (φ : ℝ → ℝ),
      0 < N ∧ StrictMono b ∧ b 0 = 0 ∧ b (Fin.last N) = 1 ∧
      MapsTo T (Set.Ico (0 : ℝ) 1) (Set.Ico 0 1) ∧
      (∃ x y : Set.Ico (0 : ℝ) 1, φ x.val ≠ φ y.val) ∧
      ¬ HasSummableCylinderVariation T b φ :=
  ⟨1, id, unitBreakpoint, id, zero_lt_one, strictMono_unitBreakpoint, rfl, rfl, mapsTo_id _,
    ⟨⟨0, by norm_num⟩, ⟨1 / 2, by norm_num⟩, by norm_num⟩,
    not_hasSummableCylinderVariation_id_unitBreakpoint⟩

end UnitBreakpointAndWitnesses

end Dynamics
