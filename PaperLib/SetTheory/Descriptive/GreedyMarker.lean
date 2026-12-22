module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer Lattice $\ell^\infty$ Distance and the Local Greedy Marker Algorithm

This module formalizes the $\ell^\infty$ norm and distance on the integer lattice $\mathbb{Z}^d$,
$m$-separated finite colorings, and the local greedy marker algorithm on subsets
$D \subseteq \mathbb{Z}^d$, together with its $m$-separation, $m$-covering, finiteness of closed
$\ell^\infty$ balls, and radius-$Mm$ locality and translation-invariance theorems.

## Main declarations

- `Descriptive.intVecSupNorm`, `Descriptive.intVecSupDist`, `Descriptive.IsSupSeparatedColoring`:
  $\ell^\infty$ norm and distance on $\mathbb{Z}^d$ and $m$-separated colorings
  $\kappa : (\mathrm{Fin}\,d \to \mathbb{Z}) \to \mathrm{Fin}\,M$ on subsets
  $D \subseteq \mathbb{Z}^d$.
- `Descriptive.greedyMarkerStage`, `Descriptive.greedyMarkerSet`, `Descriptive.supBall`,
  `Descriptive.extendLocalColoring`, `Descriptive.localGreedyMarkerRule`: stages $C^i$ and final
  marker set $C^M$ of the local greedy marker algorithm on $D \subseteq \mathbb{Z}^d$, closed
  $\ell^\infty$ balls $B_\infty(d, L)$, and the finite local decision rule of radius $L = Mm$.
- `Descriptive.greedyMarkerSet_sep`, `Descriptive.exists_mem_greedyMarkerSet_dist_le`,
  `Descriptive.finite_supBall`, `Descriptive.mem_greedyMarkerStage_iff_of_ball_eq`,
  `Descriptive.mem_greedyMarkerSet_iff_localGreedyMarkerRule`: $m$-separation, $m$-covering in
  $D$, finiteness of $\ell^\infty$ balls, and radius-$Mm$ locality and translation invariance of
  the local greedy marker algorithm.
- `Descriptive.isSupSeparatedColoring_two_point_intVec`,
  `Descriptive.not_isSupSeparatedColoring_const_zero_intVec`: non-vacuity and non-tautology
  witnesses on $\mathbb{Z}^2$.
-/

@[expose] public section

namespace Descriptive

section LocalGreedyMarker

open Set

/-- The $\ell^\infty$ norm on $\mathbb{Z}^d$, defined by
$\|u\|_\infty = \sup_{i \in \mathrm{Fin}\,d} |u_i| \in \mathbb{N}$ (taking value $0$ when
$d = 0$). -/
def intVecSupNorm {d : ℕ} (u : Fin d → ℤ) : ℕ :=
  Finset.univ.sup fun i : Fin d ↦ (u i).natAbs

/-- Definitional equality unfolding `intVecSupNorm`. -/
lemma intVecSupNorm_def {d : ℕ} (u : Fin d → ℤ) :
    intVecSupNorm u = Finset.univ.sup fun i : Fin d ↦ (u i).natAbs := rfl

/-- The $\ell^\infty$ distance on $\mathbb{Z}^d$, defined by
$\mathrm{dist}_\infty(u, v) = \|u - v\|_\infty \in \mathbb{N}$. -/
def intVecSupDist {d : ℕ} (u v : Fin d → ℤ) : ℕ :=
  intVecSupNorm (u - v)

/-- Definitional equality unfolding `intVecSupDist`. -/
lemma intVecSupDist_def {d : ℕ} (u v : Fin d → ℤ) :
    intVecSupDist u v = intVecSupNorm (u - v) := rfl

/-- The components of a vector in $\mathbb{Z}^d$ are bounded in magnitude by its
$\ell^\infty$ norm. -/
lemma natAbs_le_intVecSupNorm {d : ℕ} (u : Fin d → ℤ) (i : Fin d) :
    (u i).natAbs ≤ intVecSupNorm u :=
  Finset.le_sup (f := fun j : Fin d ↦ (u j).natAbs) (Finset.mem_univ i)

/-- The $\ell^\infty$ norm is bounded by $B$ if and only if all components are bounded by $B$. -/
lemma intVecSupNorm_le_iff {d : ℕ} (u : Fin d → ℤ) (B : ℕ) :
    intVecSupNorm u ≤ B ↔ ∀ i : Fin d, (u i).natAbs ≤ B := by
  simp [intVecSupNorm, Finset.sup_le_iff]

/-- The $\ell^\infty$ norm of the origin in $\mathbb{Z}^d$ is $0$. -/
@[simp, grind =] lemma intVecSupNorm_zero {d : ℕ} : intVecSupNorm (0 : Fin d → ℤ) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [intVecSupNorm_le_iff]
  intro i
  simp

/-- The $\ell^\infty$ norm on $\mathbb{Z}^d$ is symmetric. -/
@[simp, grind =] lemma intVecSupNorm_neg {d : ℕ} (u : Fin d → ℤ) :
    intVecSupNorm (-u) = intVecSupNorm u := by
  rw [intVecSupNorm_def, intVecSupNorm_def]
  congr 1
  ext i
  simp

/-- The triangle inequality for the $\ell^\infty$ norm on $\mathbb{Z}^d$. -/
lemma intVecSupNorm_add_le {d : ℕ} (u v : Fin d → ℤ) :
    intVecSupNorm (u + v) ≤ intVecSupNorm u + intVecSupNorm v := by
  rw [intVecSupNorm_le_iff]
  intro i
  exact (Int.natAbs_add_le (u i) (v i)).trans
    (Nat.add_le_add (natAbs_le_intVecSupNorm u i) (natAbs_le_intVecSupNorm v i))

/-- The $\ell^\infty$ distance from a point to itself is $0$. -/
@[simp, grind =] lemma intVecSupDist_self {d : ℕ} (u : Fin d → ℤ) : intVecSupDist u u = 0 := by
  simp [intVecSupDist]

/-- The $\ell^\infty$ distance on $\mathbb{Z}^d$ is symmetric. -/
lemma intVecSupDist_comm {d : ℕ} (u v : Fin d → ℤ) : intVecSupDist u v = intVecSupDist v u := by
  rw [intVecSupDist, intVecSupDist, ← neg_sub v u, intVecSupNorm_neg]

/-- The $\ell^\infty$ distance on $\mathbb{Z}^d$ is translation-invariant. -/
@[simp, grind =] lemma intVecSupDist_add_left {d : ℕ} (u v w : Fin d → ℤ) :
    intVecSupDist (u + v) (u + w) = intVecSupDist v w := by
  simp [intVecSupDist, add_sub_add_left_eq_sub]

/-- The $\ell^\infty$ distance from $u$ to $u + v$ is the norm of $v$. -/
@[simp, grind =] lemma intVecSupDist_add_self_right {d : ℕ} (u v : Fin d → ℤ) :
    intVecSupDist u (u + v) = intVecSupNorm v := by
  simp [intVecSupDist, intVecSupNorm_neg]

/-- A coloring $\kappa : (\mathrm{Fin}\,d \to \mathbb{Z}) \to \mathrm{Fin}\,M$ is *$m$-separated
on $D \subseteq \mathbb{Z}^d$* if for all $u, v \in D$ with $u \ne v$ and
$\mathrm{dist}_\infty(u, v) \le m$, we have $\kappa(u) \ne \kappa(v)$. -/
def IsSupSeparatedColoring {d M : ℕ} (m : ℕ) (D : Set (Fin d → ℤ))
    (κ : (Fin d → ℤ) → Fin M) : Prop :=
  ∀ ⦃u v : Fin d → ℤ⦄, u ∈ D → v ∈ D → u ≠ v → intVecSupDist u v ≤ m → κ u ≠ κ v

/-- Definitional equality unfolding `isSupSeparatedColoring`. -/
lemma isSupSeparatedColoring_def {d M : ℕ} (m : ℕ) (D : Set (Fin d → ℤ))
    (κ : (Fin d → ℤ) → Fin M) :
    IsSupSeparatedColoring m D κ =
      (∀ ⦃u v : Fin d → ℤ⦄, u ∈ D → v ∈ D → u ≠ v → intVecSupDist u v ≤ m → κ u ≠ κ v) := rfl

/-- A coloring is $m$-separated if and only if any two distinct points within distance $m$
have distinct colors. -/
@[simp, grind =] lemma isSupSeparatedColoring_iff {d M : ℕ} {m : ℕ} {D : Set (Fin d → ℤ)}
    {κ : (Fin d → ℤ) → Fin M} :
    IsSupSeparatedColoring m D κ ↔
      ∀ ⦃u v : Fin d → ℤ⦄, u ∈ D → v ∈ D → u ≠ v → intVecSupDist u v ≤ m → κ u ≠ κ v := Iff.rfl

/-- Stage $i$ ($C^i$) of the local greedy marker algorithm on $D \subseteq \mathbb{Z}^d$ with
separation parameter $m$ and $M$-coloring $\kappa$: starting with $C^0 = \emptyset$, stage
$C^{i+1}$ adds all $u \in D$ of color $(\kappa(u)).\mathrm{val} = i$ whose $\ell^\infty$ distance
to every point of $C^i$ is strictly greater than $m$. -/
def greedyMarkerStage {d M : ℕ} (m : ℕ) (D : Set (Fin d → ℤ))
    (κ : (Fin d → ℤ) → Fin M) : ℕ → Set (Fin d → ℤ)
  | 0 => ∅
  | i + 1 =>
    greedyMarkerStage m D κ i ∪
      {u : Fin d → ℤ | u ∈ D ∧ (κ u).val = i ∧
        ∀ w ∈ greedyMarkerStage m D κ i, m < intVecSupDist u w}

/-- The $0$-th stage of the local greedy marker algorithm is empty. -/
@[simp, grind =] lemma greedyMarkerStage_zero {d M : ℕ} (m : ℕ) (D : Set (Fin d → ℤ))
    (κ : (Fin d → ℤ) → Fin M) : greedyMarkerStage m D κ 0 = ∅ := rfl

/-- The $(i+1)$-th stage of the local greedy marker algorithm adds valid points of color $i$. -/
lemma greedyMarkerStage_succ {d M : ℕ} (m : ℕ) (D : Set (Fin d → ℤ))
    (κ : (Fin d → ℤ) → Fin M) (i : ℕ) :
    greedyMarkerStage m D κ (i + 1) =
      greedyMarkerStage m D κ i ∪
        {u : Fin d → ℤ | u ∈ D ∧ (κ u).val = i ∧
          ∀ w ∈ greedyMarkerStage m D κ i, m < intVecSupDist u w} := rfl

/-- Membership characterization for stage `i + 1` of the local greedy marker algorithm. -/
@[simp, grind =] lemma mem_greedyMarkerStage_succ_iff {d M : ℕ} {m : ℕ} {D : Set (Fin d → ℤ)}
    {κ : (Fin d → ℤ) → Fin M} {i : ℕ} {u : Fin d → ℤ} :
    u ∈ greedyMarkerStage m D κ (i + 1) ↔
      u ∈ greedyMarkerStage m D κ i ∨
        (u ∈ D ∧ (κ u).val = i ∧ ∀ w ∈ greedyMarkerStage m D κ i, m < intVecSupDist u w) := Iff.rfl

/-- The stages of the local greedy marker algorithm are monotonically increasing. -/
lemma greedyMarkerStage_mono {d M : ℕ} {m : ℕ} {D : Set (Fin d → ℤ)}
    {κ : (Fin d → ℤ) → Fin M} {i j : ℕ} (hij : i ≤ j) :
    greedyMarkerStage m D κ i ⊆ greedyMarkerStage m D κ j := by
  induction hij with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans subset_union_left

/-- Every stage $C^i$ of the local greedy marker algorithm on $D \subseteq \mathbb{Z}^d$ is a
subset of $D$. -/
lemma greedyMarkerStage_subset {d M : ℕ} (m : ℕ) (D : Set (Fin d → ℤ))
    (κ : (Fin d → ℤ) → Fin M) (i : ℕ) :
    greedyMarkerStage m D κ i ⊆ D := by
  induction i with
  | zero => simp
  | succ i ih =>
    rintro u (hu | ⟨huD, _, _⟩)
    · exact ih hu
    · exact huD

/-- The final marker set $C^M = \mathrm{greedyMarkerStage}(m, D, \kappa, M)$ produced after $M$
stages of the local greedy marker algorithm on $D \subseteq \mathbb{Z}^d$. -/
def greedyMarkerSet {d M : ℕ} (m : ℕ) (D : Set (Fin d → ℤ))
    (κ : (Fin d → ℤ) → Fin M) : Set (Fin d → ℤ) :=
  greedyMarkerStage m D κ M

/-- Definitional equality unfolding `greedyMarkerSet`. -/
lemma greedyMarkerSet_def {d M : ℕ} (m : ℕ) (D : Set (Fin d → ℤ))
    (κ : (Fin d → ℤ) → Fin M) :
    greedyMarkerSet m D κ = greedyMarkerStage m D κ M := rfl

/-- The final marker set $C^M$ of the local greedy marker algorithm on $D \subseteq \mathbb{Z}^d$
is a subset of $D$. -/
lemma greedyMarkerSet_subset {d M : ℕ} (m : ℕ) (D : Set (Fin d → ℤ))
    (κ : (Fin d → ℤ) → Fin M) :
    greedyMarkerSet m D κ ⊆ D :=
  greedyMarkerStage_subset m D κ M

/-- If $\kappa$ is $m$-separated on $D$, then distinct points in any stage $C^i$ of the local
greedy marker algorithm lie at $\ell^\infty$ distance strictly greater than $m$. -/
lemma greedyMarkerStage_sep {d M : ℕ} {m : ℕ} {D : Set (Fin d → ℤ)}
    {κ : (Fin d → ℤ) → Fin M} (hsep : IsSupSeparatedColoring m D κ) (i : ℕ)
    ⦃u v : Fin d → ℤ⦄ (hu : u ∈ greedyMarkerStage m D κ i)
    (hv : v ∈ greedyMarkerStage m D κ i) (huv : u ≠ v) :
    m < intVecSupDist u v := by
  induction i with
  | zero => simp at hu
  | succ i ih =>
    rcases hu with hu | ⟨huD, hκu, hdu⟩ <;> rcases hv with hv | ⟨hvD, hκv, hdv⟩
    · exact ih hu hv
    · rw [intVecSupDist_comm]
      exact hdv u hu
    · exact hdu v hv
    · by_contra! hle
      have hne : κ u ≠ κ v := hsep huD hvD huv hle
      exact hne (Fin.ext (hκu.trans hκv.symm))

/-- If the coloring $\kappa$ is $m$-separated on $D$, then the greedy marker set $C^M$ is
$m$-separated: for all distinct $u, v \in C^M$, we have $m < \mathrm{dist}_\infty(u, v)$. -/
theorem greedyMarkerSet_sep {d M : ℕ} {m : ℕ} {D : Set (Fin d → ℤ)}
    {κ : (Fin d → ℤ) → Fin M} (hsep : IsSupSeparatedColoring m D κ)
    ⦃u v : Fin d → ℤ⦄ (hu : u ∈ greedyMarkerSet m D κ)
    (hv : v ∈ greedyMarkerSet m D κ) (huv : u ≠ v) :
    m < intVecSupDist u v :=
  greedyMarkerStage_sep hsep M hu hv huv

/-- The greedy marker set $C^M$ is $m$-covering in $D$: for every $u \in D$, there exists
$w \in C^M$ such that $\mathrm{dist}_\infty(u, w) \le m$. -/
theorem exists_mem_greedyMarkerSet_dist_le {d M : ℕ} (m : ℕ) (D : Set (Fin d → ℤ))
    (κ : (Fin d → ℤ) → Fin M) {u : Fin d → ℤ} (hu : u ∈ D) :
    ∃ w ∈ greedyMarkerSet m D κ, intVecSupDist u w ≤ m := by
  let i : ℕ := (κ u).val
  have hiM : i + 1 ≤ M := (κ u).isLt
  by_cases hu_succ : u ∈ greedyMarkerStage m D κ (i + 1)
  · exact ⟨u, greedyMarkerStage_mono hiM hu_succ, by simp⟩
  · rw [mem_greedyMarkerStage_succ_iff] at hu_succ
    push Not at hu_succ
    obtain ⟨w, hw, hle⟩ := hu_succ.2 hu rfl
    exact ⟨w, greedyMarkerStage_mono (Nat.le_of_succ_le hiM) hw, hle⟩

/-- The closed $\ell^\infty$ ball $[-L, L]^d \cap \mathbb{Z}^d =
\{v \in \mathrm{Fin}\,d \to \mathbb{Z} \mid \|v\|_\infty \le L\}$. -/
def supBall (d L : ℕ) : Set (Fin d → ℤ) :=
  {v : Fin d → ℤ | intVecSupNorm v ≤ L}

/-- Definitional equality unfolding `supBall`. -/
lemma supBall_def (d L : ℕ) :
    supBall d L = {v : Fin d → ℤ | intVecSupNorm v ≤ L} := rfl

/-- A vector belongs to the closed $\ell^\infty$ ball of radius $L$ if and only if
its norm is at most $L$. -/
@[simp, grind =] lemma mem_supBall_iff {d L : ℕ} {v : Fin d → ℤ} :
    v ∈ supBall d L ↔ intVecSupNorm v ≤ L := Iff.rfl

/-- The origin $0 \in \mathbb{Z}^d$ belongs to every closed $\ell^\infty$ ball `supBall d L`. -/
lemma zero_mem_supBall (d L : ℕ) : (0 : Fin d → ℤ) ∈ supBall d L := by
  simp

/-- The $\ell^\infty$ ball `supBall d L` in $\mathbb{Z}^d$ is finite. -/
lemma finite_supBall (d L : ℕ) : (supBall d L).Finite := by
  have hsub : supBall d L ⊆ Set.pi univ fun _ : Fin d ↦ Icc (-(L : ℤ)) (L : ℤ) := by
    intro v hv i _
    have h_abs : ((v i).natAbs : ℤ) ≤ (L : ℤ) :=
      Nat.cast_le.mpr ((intVecSupNorm_le_iff v L).mp hv i)
    have h_nonneg : (0 : ℤ) ≤ ((v i).natAbs : ℤ) := Nat.cast_nonneg _
    rw [mem_Icc]
    rcases Int.natAbs_eq (v i) with h | h <;> constructor <;> linarith
  exact (Finite.pi fun _ ↦ finite_Icc (-(L : ℤ)) (L : ℤ)).subset hsub

private lemma greedyMarkerStage_new_imp {d M : ℕ} {m i : ℕ}
    {D₁ D₂ : Set (Fin d → ℤ)} {κ₁ κ₂ : (Fin d → ℤ) → Fin M} {u₁ u₂ : Fin d → ℤ}
    (hu₂D : u₂ ∈ D₂) (hκ : (κ₁ u₁).val = (κ₂ u₂).val)
    (hback : ∀ v : Fin d → ℤ, intVecSupNorm v ≤ m →
      u₂ + v ∈ greedyMarkerStage m D₂ κ₂ i → u₁ + v ∈ greedyMarkerStage m D₁ κ₁ i)
    (hnew : u₁ ∈ D₁ ∧ (κ₁ u₁).val = i ∧ ∀ w ∈ greedyMarkerStage m D₁ κ₁ i, m < intVecSupDist u₁ w) :
    u₂ ∈ D₂ ∧ (κ₂ u₂).val = i ∧ ∀ w ∈ greedyMarkerStage m D₂ κ₂ i, m < intVecSupDist u₂ w := by
  rcases hnew with ⟨_, hκ₁, hdist₁⟩
  refine ⟨hu₂D, hκ.symm.trans hκ₁, fun w₂ hw₂ ↦ ?_⟩
  by_contra! hle
  let v : Fin d → ℤ := w₂ - u₂
  have hv_norm : intVecSupNorm v ≤ m := by
    rw [intVecSupDist_comm] at hle
    exact hle
  have hw₂_eq : u₂ + v = w₂ := add_sub_cancel u₂ w₂
  have hw₁ : u₁ + v ∈ greedyMarkerStage m D₁ κ₁ i := hback v hv_norm (hw₂_eq.symm ▸ hw₂)
  have hgt := hdist₁ (u₁ + v) hw₁
  rw [intVecSupDist_add_self_right] at hgt
  omega

/-- Locality and translation invariance of stage $i$ of the local greedy marker algorithm:
whether $u_1 \in C^i(D_1, \kappa_1)$ agrees with $u_2 \in C^i(D_2, \kappa_2)$ whenever $(D_1,
\kappa_1)$ around $u_1$ and $(D_2, \kappa_2)$ around $u_2$ agree on the $\ell^\infty$ ball of
radius $im$. -/
theorem mem_greedyMarkerStage_iff_of_ball_eq {d M : ℕ} (m : ℕ)
    {D₁ D₂ : Set (Fin d → ℤ)} {κ₁ κ₂ : (Fin d → ℤ) → Fin M}
    (i : ℕ) {u₁ u₂ : Fin d → ℤ}
    (hball : ∀ v : Fin d → ℤ, intVecSupNorm v ≤ i * m →
      (u₁ + v ∈ D₁ ↔ u₂ + v ∈ D₂) ∧ (u₁ + v ∈ D₁ → κ₁ (u₁ + v) = κ₂ (u₂ + v))) :
    u₁ ∈ greedyMarkerStage m D₁ κ₁ i ↔ u₂ ∈ greedyMarkerStage m D₂ κ₂ i := by
  induction i generalizing u₁ u₂ with
  | zero => simp
  | succ i ih =>
    have h_prev : u₁ ∈ greedyMarkerStage m D₁ κ₁ i ↔ u₂ ∈ greedyMarkerStage m D₂ κ₂ i := by
      refine ih fun v hv ↦ hball v (hv.trans ?_)
      rw [Nat.succ_mul]
      exact Nat.le_add_right (i * m) m
    have h0 : intVecSupNorm (0 : Fin d → ℤ) ≤ (i + 1) * m := by simp
    have h_u := hball 0 h0
    simp only [add_zero] at h_u
    have h_shift : ∀ v : Fin d → ℤ, intVecSupNorm v ≤ m →
        (u₁ + v ∈ greedyMarkerStage m D₁ κ₁ i ↔ u₂ + v ∈ greedyMarkerStage m D₂ κ₂ i) := by
      intro v hv_norm
      refine ih (u₁ := u₁ + v) (u₂ := u₂ + v) fun v' hv' ↦ ?_
      rw [add_assoc, add_assoc]
      refine hball (v + v') ?_
      calc intVecSupNorm (v + v')
          ≤ intVecSupNorm v + intVecSupNorm v' := intVecSupNorm_add_le v v'
        _ ≤ m + i * m := Nat.add_le_add hv_norm hv'
        _ = (i + 1) * m := by ring
    rw [mem_greedyMarkerStage_succ_iff, mem_greedyMarkerStage_succ_iff]
    refine or_congr h_prev ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact greedyMarkerStage_new_imp (h_u.1.mp h.1) (congrArg Fin.val (h_u.2 h.1))
        (fun v hv ↦ (h_shift v hv).mpr) h
    · have hu₁D : u₁ ∈ D₁ := h_u.1.mpr h.1
      exact greedyMarkerStage_new_imp hu₁D (congrArg Fin.val (h_u.2 hu₁D).symm)
        (fun v hv ↦ (h_shift v hv).mp) h

/-- Extension of a local coloring defined on the box `supBall d L` to all of $\mathbb{Z}^d$, taking
the value at $0$ outside the box. -/
def extendLocalColoring (d L M : ℕ) (loc : supBall d L → Fin M)
    (v : Fin d → ℤ) : Fin M :=
  if hv : intVecSupNorm v ≤ L then loc ⟨v, hv⟩ else loc ⟨0, zero_mem_supBall d L⟩

/-- Definitional equality unfolding `extendLocalColoring`. -/
lemma extendLocalColoring_def (d L M : ℕ) (loc : supBall d L → Fin M) (v : Fin d → ℤ) :
    extendLocalColoring d L M loc v =
      if hv : intVecSupNorm v ≤ L then loc ⟨v, hv⟩ else loc ⟨0, zero_mem_supBall d L⟩ := rfl

/-- An extended local coloring agrees with the original coloring on the local ball. -/
@[simp, grind =] lemma extendLocalColoring_apply_of_mem {d L M : ℕ} (loc : supBall d L → Fin M)
    {v : Fin d → ℤ} (hv : v ∈ supBall d L) :
    extendLocalColoring d L M loc v = loc ⟨v, hv⟩ := by
  have hv' : intVecSupNorm v ≤ L := hv
  simp [extendLocalColoring_def, hv']

/-- Outside the local ball `supBall d L`, `extendLocalColoring` evaluates to the color at $0$. -/
@[simp, grind =] lemma extendLocalColoring_apply_of_notMem {d L M : ℕ} (loc : supBall d L → Fin M)
    {v : Fin d → ℤ} (hv : v ∉ supBall d L) :
    extendLocalColoring d L M loc v = loc ⟨0, zero_mem_supBall d L⟩ := by
  have hv' : ¬ intVecSupNorm v ≤ L := hv
  simp [extendLocalColoring_def, hv']

/-- The finite local rule $\mathcal{G} : (\mathrm{supBall}(d, Mm) \to \mathrm{Fin}\,M) \to
\mathrm{Bool}$ that decides whether the origin $0 \in \mathbb{Z}^d$ belongs to the greedy marker
set $C^M$ from a coloring of the radius-$Mm$ box $[-Mm, Mm]^d \cap \mathbb{Z}^d$. -/
noncomputable def localGreedyMarkerRule (d m M : ℕ)
    (loc : supBall d (M * m) → Fin M) : Bool := by
  classical
  exact decide ((0 : Fin d → ℤ) ∈
    greedyMarkerSet m univ (extendLocalColoring d (M * m) M loc))

/-- Definitional equality unfolding `localGreedyMarkerRule`. -/
lemma localGreedyMarkerRule_def (d m M : ℕ)
    (loc : supBall d (M * m) → Fin M) :
    localGreedyMarkerRule d m M loc = by
      classical
      exact decide ((0 : Fin d → ℤ) ∈
        greedyMarkerSet m univ (extendLocalColoring d (M * m) M loc)) := rfl

/-- The local greedy marker rule evaluates to `true` if and only if $0$ belongs to the greedy
marker set of the extended coloring on $\mathbb{Z}^d$. -/
@[simp, grind =] lemma localGreedyMarkerRule_eq_true_iff {d m M : ℕ}
    (loc : supBall d (M * m) → Fin M) :
    localGreedyMarkerRule d m M loc = true ↔
      (0 : Fin d → ℤ) ∈ greedyMarkerSet m univ (extendLocalColoring d (M * m) M loc) := by
  rw [localGreedyMarkerRule_def]
  classical
  exact decide_eq_true_iff

/-- The local greedy marker rule evaluates to `false` if and only if $0$ does not belong to the
greedy marker set of the extended coloring on $\mathbb{Z}^d$. -/
@[simp, grind =] lemma localGreedyMarkerRule_eq_false_iff {d m M : ℕ}
    (loc : supBall d (M * m) → Fin M) :
    localGreedyMarkerRule d m M loc = false ↔
      (0 : Fin d → ℤ) ∉ greedyMarkerSet m univ (extendLocalColoring d (M * m) M loc) := by
  rw [localGreedyMarkerRule_def]
  classical
  exact decide_eq_false_iff_not

/-- Whenever the radius-$Mm$ box $u + [-Mm, Mm]^d$ is contained in $D$, membership $u \in C^M$ is
decided by evaluating `localGreedyMarkerRule d m M` on the restricted shifted coloring
$v \mapsto \kappa(u + v)$. -/
theorem mem_greedyMarkerSet_iff_localGreedyMarkerRule {d M : ℕ} (m : ℕ)
    (D : Set (Fin d → ℤ)) (κ : (Fin d → ℤ) → Fin M) {u : Fin d → ℤ}
    (hsub : ∀ v : supBall d (M * m), u + v.val ∈ D) :
    u ∈ greedyMarkerSet m D κ ↔
      localGreedyMarkerRule d m M (fun v ↦ κ (u + v.val)) = true := by
  rw [localGreedyMarkerRule_eq_true_iff, greedyMarkerSet_def, greedyMarkerSet_def]
  refine mem_greedyMarkerStage_iff_of_ball_eq m M fun v hv ↦ ?_
  have hv_mem : v ∈ supBall d (M * m) := hv
  have hu_mem : u + v ∈ D := hsub ⟨v, hv_mem⟩
  simp [hu_mem, hv_mem]

end LocalGreedyMarker

section GreedyMarkerWitnesses

open Set

/-- Non-vacuity witness: on $\mathbb{Z}^2$, the $2$-coloring $\kappa(u) = \text{if } u_0 = 0
\text{ then } 0 \text{ else } 1$ is $1$-separated on $\{0, (1, 1)\}$. -/
lemma isSupSeparatedColoring_two_point_intVec :
    IsSupSeparatedColoring 1 ({0, fun _ : Fin 2 ↦ (1 : ℤ)} : Set (Fin 2 → ℤ))
      (fun u : Fin 2 → ℤ ↦ if u 0 = 0 then (0 : Fin 2) else (1 : Fin 2)) := by
  rintro u v (rfl | rfl) (rfl | rfl) huv _
  · exact (huv rfl).elim
  · decide
  · decide
  · exact (huv rfl).elim

/-- Non-tautology witness: the constant coloring $u \mapsto 0$ on $\mathbb{Z}^2$ is not
$1$-separated on $\{0, (1, 1)\}$. -/
lemma not_isSupSeparatedColoring_const_zero_intVec :
    ¬ IsSupSeparatedColoring 1 ({0, fun _ : Fin 2 ↦ (1 : ℤ)} : Set (Fin 2 → ℤ))
      (fun _ : Fin 2 → ℤ ↦ (0 : Fin 2)) := by
  intro h
  have hne : (0 : Fin 2 → ℤ) ≠ (fun _ : Fin 2 ↦ (1 : ℤ)) := by
    intro heq
    have h0 := congr_fun heq 0
    simp at h0
  have hdist : intVecSupDist (0 : Fin 2 → ℤ) (fun _ : Fin 2 ↦ (1 : ℤ)) ≤ 1 := by
    rw [intVecSupDist_def, intVecSupNorm_le_iff]
    intro i
    simp
  exact h (by simp) (by simp) hne hdist rfl

end GreedyMarkerWitnesses

end Descriptive
