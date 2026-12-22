module

public import PaperLib.Combinatorics.Grid.IntLattice
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Periodic Functions, Fundamental Cubes, and Asymptotics at Infinity on Integer Lattices

This module develops coordinatewise $T$-periodicity, fundamental cubes $[0, T)^d \cap \mathbb{Z}^d$,
Euclidean lattice reduction, finite-range and positive-extrema theorems for periodic functions, and
equivalences between the cofinite filter `Filter.cofinite` and norm-at-infinity filters along
`Combinatorics.Grid.intL1Norm` and `Combinatorics.Grid.intLInfNorm` on the $d$-dimensional integer
lattice $\mathbb{Z}^d$ (`Fin d → ℤ`).

## Main declarations

- `Combinatorics.Grid.IsLatticePeriodic`, `Combinatorics.Grid.IsLatticePeriodic.add_smul`,
  `Combinatorics.Grid.IsLatticePeriodic.sub_smul`,
  `Combinatorics.Grid.IsLatticePeriodic.intLatticeTranslateIso_smul`: coordinatewise $T$-periodicity
  on $\mathbb{Z}^d$, invariance under full period-lattice shifts $x \mapsto x \pm T k$, and
  compatibility with `SimpleGraph.intLatticeTranslateIso`.
- `Combinatorics.Grid.latticeFundamentalCube`, `Combinatorics.Grid.latticePeriodQuot`,
  `Combinatorics.Grid.latticePeriodMod`,
  `Combinatorics.Grid.eq_latticePeriodMod_and_quot_of_mem_latticeFundamentalCube`: the fundamental
  cube $\Omega_{d,T} = [0, T)^d \cap \mathbb{Z}^d$ of cardinality $T^d$ and unique Euclidean
  lattice decomposition $x = r + T k$ with $r \in \Omega_{d,T}$.
- `Combinatorics.Grid.IsLatticePeriodic.range_eq_image_latticeFundamentalCube`,
  `Combinatorics.Grid.IsLatticePeriodic.finite_range`,
  `Combinatorics.Grid.IsLatticePeriodic.exists_min_and_max`,
  `Combinatorics.Grid.IsLatticePeriodic.exists_pos_lower_and_upper_of_pos`: finite range,
  attained extrema in any linear order, and uniform positive bounds for strictly positive
  $T$-periodic functions ($T > 0$).
- `Combinatorics.Grid.cofinite_eq_comap_intL1Norm`,
  `Combinatorics.Grid.cofinite_eq_comap_intLInfNorm`,
  `Combinatorics.Grid.tendsto_cofinite_iff_intL1Norm`,
  `Combinatorics.Grid.tendsto_cofinite_iff_intLInfNorm`: unconditional identity between
  `Filter.cofinite` on $\mathbb{Z}^d$ and the pullback of `Filter.atTop` under
  `Combinatorics.Grid.intL1Norm` and `Combinatorics.Grid.intLInfNorm`, together with metric
  $\varepsilon$-$R$ limit characterizations as $\|x\|_1 \to \infty$ or $\|x\|_\infty \to \infty$.
- `Combinatorics.Grid.isLatticePeriodic_two_mod_zero`,
  `Combinatorics.Grid.not_isLatticePeriodic_one_mod_zero`,
  `Combinatorics.Grid.tendsto_inv_intL1Norm_add_one_cofinite`,
  `Combinatorics.Grid.not_isLatticePeriodic_inv_intL1Norm_add_one`: concrete examples of
  periodic, non-periodic, and decaying functions on $\mathbb{Z}^d$.

## References

* Bobo Hua, Wendi Xu, *Existence of ground state solutions to some Nonlinear Schr\"{o}dinger
  equations on lattice graphs*, arXiv:2108.00711 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics.Grid

open Filter Topology

/-! ### Coordinatewise $T$-periodicity on $\mathbb{Z}^d$ -/

section Periodicity

/-- A function $f : \mathbb{Z}^d \to \alpha$ (`(Fin d → ℤ) → α`) is $T$-periodic along the integer
lattice if shifting any point $x \in \mathbb{Z}^d$ by $T e_i$ along any coordinate axis
$i : \mathrm{Fin}\,d$ leaves $f$ invariant. -/
@[expose]
def IsLatticePeriodic {α : Type*} {d : ℕ} (T : ℕ) (f : (Fin d → ℤ) → α) : Prop :=
  ∀ (x : Fin d → ℤ) (i : Fin d), f (x + intAxisPoint d i (T : ℤ)) = f x

/-- Definitional equality for `Combinatorics.Grid.IsLatticePeriodic`. -/
lemma isLatticePeriodic_def {α : Type*} {d : ℕ} (T : ℕ) (f : (Fin d → ℤ) → α) :
    IsLatticePeriodic T f =
      ∀ (x : Fin d → ℤ) (i : Fin d), f (x + intAxisPoint d i (T : ℤ)) = f x :=
  rfl

/-- Unfolding characterization of `Combinatorics.Grid.IsLatticePeriodic`. -/
lemma isLatticePeriodic_iff {α : Type*} {d : ℕ} {T : ℕ} {f : (Fin d → ℤ) → α} :
    IsLatticePeriodic T f ↔
      ∀ (x : Fin d → ℤ) (i : Fin d), f (x + intAxisPoint d i (T : ℤ)) = f x :=
  Iff.rfl

/-- Every function on $\mathbb{Z}^d$ is $0$-periodic. -/
lemma isLatticePeriodic_zero {α : Type*} {d : ℕ} (f : (Fin d → ℤ) → α) :
    IsLatticePeriodic 0 f := by
  simp [isLatticePeriodic_iff]

/-- Every constant function on $\mathbb{Z}^d$ is $T$-periodic for every $T \in \mathbb{N}$. -/
lemma IsLatticePeriodic.const {α : Type*} {d : ℕ} (T : ℕ) (c : α) :
    IsLatticePeriodic T (fun _ : Fin d → ℤ ↦ c) :=
  fun _ _ ↦ rfl

/-- Post-composition preserves $T$-periodicity on $\mathbb{Z}^d$. -/
lemma IsLatticePeriodic.comp {α β : Type*} {d T : ℕ} {f : (Fin d → ℤ) → α}
    (hf : IsLatticePeriodic T f) (g : α → β) :
    IsLatticePeriodic T (g ∘ f) :=
  fun x i ↦ congrArg g (hf x i)

/-- Pointwise sum of $T$-periodic functions on $\mathbb{Z}^d$ is $T$-periodic. -/
lemma IsLatticePeriodic.add {α : Type*} [Add α] {d T : ℕ} {f g : (Fin d → ℤ) → α}
    (hf : IsLatticePeriodic T f) (hg : IsLatticePeriodic T g) :
    IsLatticePeriodic T (fun x ↦ f x + g x) :=
  fun x i ↦ by dsimp only; rw [hf x i, hg x i]

/-- Pointwise difference of $T$-periodic functions on $\mathbb{Z}^d$ is $T$-periodic. -/
lemma IsLatticePeriodic.sub {α : Type*} [Sub α] {d T : ℕ} {f g : (Fin d → ℤ) → α}
    (hf : IsLatticePeriodic T f) (hg : IsLatticePeriodic T g) :
    IsLatticePeriodic T (fun x ↦ f x - g x) :=
  fun x i ↦ by dsimp only; rw [hf x i, hg x i]

/-- Pointwise product of $T$-periodic functions on $\mathbb{Z}^d$ is $T$-periodic. -/
lemma IsLatticePeriodic.mul {α : Type*} [Mul α] {d T : ℕ} {f g : (Fin d → ℤ) → α}
    (hf : IsLatticePeriodic T f) (hg : IsLatticePeriodic T g) :
    IsLatticePeriodic T (fun x ↦ f x * g x) :=
  fun x i ↦ by dsimp only; rw [hf x i, hg x i]

/-- Pointwise negation of a $T$-periodic function on $\mathbb{Z}^d$ is $T$-periodic. -/
lemma IsLatticePeriodic.neg {α : Type*} [Neg α] {d T : ℕ} {f : (Fin d → ℤ) → α}
    (hf : IsLatticePeriodic T f) :
    IsLatticePeriodic T (fun x ↦ -f x) :=
  fun x i ↦ by dsimp only; rw [hf x i]

/-- Subtracting $T e_i$ preserves any $T$-periodic function on $\mathbb{Z}^d$. -/
lemma IsLatticePeriodic.sub_intAxisPoint {α : Type*} {d T : ℕ} {f : (Fin d → ℤ) → α}
    (hf : IsLatticePeriodic T f) (x : Fin d → ℤ) (i : Fin d) :
    f (x - intAxisPoint d i (T : ℤ)) = f x := by
  have h := (hf (x - intAxisPoint d i (T : ℤ)) i).symm
  rwa [sub_add_cancel] at h

private lemma IsLatticePeriodic.add_natCast_mul_intAxisPoint {α : Type*} {d T : ℕ}
    {f : (Fin d → ℤ) → α} (hf : IsLatticePeriodic T f) (x : Fin d → ℤ) (i : Fin d) (n : ℕ) :
    f (x + intAxisPoint d i ((T : ℤ) * (n : ℤ))) = f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep :
        x + intAxisPoint d i ((T : ℤ) * ((n + 1 : ℕ) : ℤ)) =
          (x + intAxisPoint d i ((T : ℤ) * (n : ℤ))) + intAxisPoint d i (T : ℤ) := by
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, intAxisPoint_add, add_assoc]
    rw [hstep, hf, ih]

/-- Shifting along coordinate $i$ by any integer multiple $(T m) e_i$ preserves a $T$-periodic
function on $\mathbb{Z}^d$. -/
theorem IsLatticePeriodic.add_zsmul_intAxisPoint {α : Type*} {d T : ℕ} {f : (Fin d → ℤ) → α}
    (hf : IsLatticePeriodic T f) (x : Fin d → ℤ) (i : Fin d) (m : ℤ) :
    f (x + intAxisPoint d i ((T : ℤ) * m)) = f x := by
  cases m with
  | ofNat n =>
    exact hf.add_natCast_mul_intAxisPoint x i n
  | negSucc n =>
    have hneg :
        x + intAxisPoint d i ((T : ℤ) * Int.negSucc n) =
          x - intAxisPoint d i ((T : ℤ) * ((n + 1 : ℕ) : ℤ)) := by
      ext j
      simp only [Pi.add_apply, Pi.sub_apply, intAxisPoint_apply, Nat.cast_add, Nat.cast_one]
      split_ifs
      · rw [Int.negSucc_eq, mul_neg]
        omega
      · omega
    rw [hneg]
    have hback :=
      (hf.add_natCast_mul_intAxisPoint
        (x - intAxisPoint d i ((T : ℤ) * ((n + 1 : ℕ) : ℤ))) i (n + 1)).symm
    rwa [sub_add_cancel] at hback

/-- Any $T$-periodic function on $\mathbb{Z}^d$ is also $(T \cdot m)$-periodic for every
$m \in \mathbb{N}$. -/
theorem IsLatticePeriodic.mul_period {α : Type*} {d T : ℕ} {f : (Fin d → ℤ) → α}
    (hf : IsLatticePeriodic T f) (m : ℕ) :
    IsLatticePeriodic (T * m) f := by
  intro x i
  simpa only [Nat.cast_mul] using hf.add_zsmul_intAxisPoint x i (m : ℤ)

private lemma sum_intAxisPoint_smul {d : ℕ} (T : ℕ) (k : Fin d → ℤ) :
    (∑ i : Fin d, intAxisPoint d i ((T : ℤ) * k i)) = (T : ℤ) • k := by
  ext j
  simp [intAxisPoint_apply]

/-- Full period-lattice translation invariance: if $f : \mathbb{Z}^d \to \alpha$ is $T$-periodic,
then $f(x + T k) = f(x)$ for every $x, k \in \mathbb{Z}^d$. -/
theorem IsLatticePeriodic.add_smul {α : Type*} {d T : ℕ} {f : (Fin d → ℤ) → α}
    (hf : IsLatticePeriodic T f) (x k : Fin d → ℤ) :
    f (x + (T : ℤ) • k) = f x := by
  rw [← sum_intAxisPoint_smul T k]
  suffices ∀ s : Finset (Fin d),
      f (x + ∑ i ∈ s, intAxisPoint d i ((T : ℤ) * k i)) = f x from
    this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, add_comm (intAxisPoint d a ((T : ℤ) * k a)), ← add_assoc,
      hf.add_zsmul_intAxisPoint, ih]

/-- Full period-lattice subtraction invariance: if $f : \mathbb{Z}^d \to \alpha$ is $T$-periodic,
then $f(x - T k) = f(x)$ for every $x, k \in \mathbb{Z}^d$. -/
theorem IsLatticePeriodic.sub_smul {α : Type*} {d T : ℕ} {f : (Fin d → ℤ) → α}
    (hf : IsLatticePeriodic T f) (x k : Fin d → ℤ) :
    f (x - (T : ℤ) • k) = f x := by
  have h := hf.add_smul x (-k)
  rwa [smul_neg, ← sub_eq_add_neg] at h

/-- Bridge with `SimpleGraph.intLatticeTranslateIso`: any $T$-periodic function on $\mathbb{Z}^d$ is
invariant under the graph automorphism `SimpleGraph.intLatticeTranslateIso ((T : ℤ) • k)`. -/
theorem IsLatticePeriodic.intLatticeTranslateIso_smul {α : Type*} {d T : ℕ} {f : (Fin d → ℤ) → α}
    (hf : IsLatticePeriodic T f) (k x : Fin d → ℤ) :
    f (SimpleGraph.intLatticeTranslateIso ((T : ℤ) • k) x) = f x := by
  rw [SimpleGraph.intLatticeTranslateIso_apply]
  exact hf.add_smul x k

/-- Bridge with `(SimpleGraph.intLatticeTranslateIso ((T : ℤ) • k)).symm` for $T$-periodic
functions on $\mathbb{Z}^d$. -/
theorem IsLatticePeriodic.intLatticeTranslateIso_symm_smul {α : Type*} {d T : ℕ}
    {f : (Fin d → ℤ) → α} (hf : IsLatticePeriodic T f) (k x : Fin d → ℤ) :
    f ((SimpleGraph.intLatticeTranslateIso ((T : ℤ) • k)).symm x) = f x := by
  rw [SimpleGraph.intLatticeTranslateIso_symm_apply]
  exact hf.sub_smul x k

end Periodicity

/-! ### Fundamental cube $[0, T)^d \cap \mathbb{Z}^d$ and Euclidean lattice reduction -/

section FundamentalCube

/-- The discrete fundamental cube $\Omega_{d,T} = [0, T)^d \cap \mathbb{Z}^d$ of side length
$T \in \mathbb{N}$ in $\mathbb{Z}^d$ (`Fin d → ℤ`). -/
@[expose]
def latticeFundamentalCube (d T : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (0 : ℤ) (T : ℤ)

/-- Definitional unfolding of `Combinatorics.Grid.latticeFundamentalCube`. -/
lemma latticeFundamentalCube_def (d T : ℕ) :
    latticeFundamentalCube d T =
      Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (0 : ℤ) (T : ℤ) :=
  rfl

/-- Coordinatewise membership characterization for `Combinatorics.Grid.latticeFundamentalCube`:
$x \in \Omega_{d,T}$ if and only if $0 \le x_i < T$ for every coordinate $i : \mathrm{Fin}\,d$. -/
@[simp, grind =]
lemma mem_latticeFundamentalCube {d T : ℕ} {x : Fin d → ℤ} :
    x ∈ latticeFundamentalCube d T ↔ ∀ i : Fin d, 0 ≤ x i ∧ x i < (T : ℤ) := by
  simp [latticeFundamentalCube_def]

/-- The fundamental cube $\Omega_{d,T} = [0, T)^d \cap \mathbb{Z}^d$ has cardinality $T^d$. -/
@[simp, grind =]
lemma card_latticeFundamentalCube (d T : ℕ) :
    (latticeFundamentalCube d T).card = T ^ d := by
  simp [latticeFundamentalCube_def]

/-- For $T > 0$, the origin $0 \in \mathbb{Z}^d$ belongs to `latticeFundamentalCube d T`. -/
lemma zero_mem_latticeFundamentalCube {d T : ℕ} (hT : 0 < T) :
    (0 : Fin d → ℤ) ∈ latticeFundamentalCube d T := by
  rw [mem_latticeFundamentalCube]
  exact fun _ ↦ ⟨le_rfl, Nat.cast_pos.mpr hT⟩

/-- For $T > 0$, the fundamental cube `latticeFundamentalCube d T` is nonempty. -/
lemma latticeFundamentalCube_nonempty {d T : ℕ} (hT : 0 < T) :
    (latticeFundamentalCube d T).Nonempty :=
  ⟨0, zero_mem_latticeFundamentalCube hT⟩

/-- When $d > 0$ and $T = 0$, the fundamental cube `latticeFundamentalCube d 0` is empty. -/
lemma latticeFundamentalCube_eq_empty_of_zero {d T : ℕ} (hd : 0 < d) (hT : T = 0) :
    latticeFundamentalCube d T = ∅ := by
  subst hT
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have h0 := (mem_latticeFundamentalCube.mp hx) ⟨0, hd⟩
  omega

/-- Coordinatewise Euclidean period quotient $\lfloor x_i / T \rfloor$ of $x \in \mathbb{Z}^d$ with
respect to period $T \in \mathbb{N}$ (using Lean's Euclidean integer division `/`). -/
@[expose]
def latticePeriodQuot {d : ℕ} (T : ℕ) (x : Fin d → ℤ) : Fin d → ℤ :=
  fun i ↦ x i / (T : ℤ)

/-- Definitional unfolding of `Combinatorics.Grid.latticePeriodQuot`. -/
lemma latticePeriodQuot_def {d : ℕ} (T : ℕ) (x : Fin d → ℤ) :
    latticePeriodQuot T x = fun i ↦ x i / (T : ℤ) :=
  rfl

/-- Coordinate evaluation of `Combinatorics.Grid.latticePeriodQuot`. -/
@[simp, grind =]
lemma latticePeriodQuot_apply {d : ℕ} (T : ℕ) (x : Fin d → ℤ) (i : Fin d) :
    latticePeriodQuot T x i = x i / (T : ℤ) :=
  rfl

/-- Coordinatewise Euclidean period remainder $x_i \bmod T$ of $x \in \mathbb{Z}^d$ with respect to
period $T \in \mathbb{N}$ (using Lean's Euclidean integer remainder `%`). -/
@[expose]
def latticePeriodMod {d : ℕ} (T : ℕ) (x : Fin d → ℤ) : Fin d → ℤ :=
  fun i ↦ x i % (T : ℤ)

/-- Definitional unfolding of `Combinatorics.Grid.latticePeriodMod`. -/
lemma latticePeriodMod_def {d : ℕ} (T : ℕ) (x : Fin d → ℤ) :
    latticePeriodMod T x = fun i ↦ x i % (T : ℤ) :=
  rfl

/-- Coordinate evaluation of `Combinatorics.Grid.latticePeriodMod`. -/
@[simp, grind =]
lemma latticePeriodMod_apply {d : ℕ} (T : ℕ) (x : Fin d → ℤ) (i : Fin d) :
    latticePeriodMod T x i = x i % (T : ℤ) :=
  rfl

/-- For $T > 0$, the Euclidean remainder `latticePeriodMod T x` lies in the fundamental cube
$\Omega_{d,T} = [0, T)^d \cap \mathbb{Z}^d$ for every $x \in \mathbb{Z}^d$. -/
theorem latticePeriodMod_mem_latticeFundamentalCube {d T : ℕ} (hT : 0 < T) (x : Fin d → ℤ) :
    latticePeriodMod T x ∈ latticeFundamentalCube d T := by
  rw [mem_latticeFundamentalCube]
  intro i
  have hT' : (0 : ℤ) < (T : ℤ) := Nat.cast_pos.mpr hT
  exact ⟨Int.emod_nonneg (x i) hT'.ne', Int.emod_lt_of_pos (x i) hT'⟩

/-- Euclidean lattice division identity:
`latticePeriodMod T x + (T : ℤ) • latticePeriodQuot T x = x` for all $T \in \mathbb{N}$ and
$x \in \mathbb{Z}^d$. -/
theorem latticePeriodMod_add_smul_latticePeriodQuot {d : ℕ} (T : ℕ) (x : Fin d → ℤ) :
    latticePeriodMod T x + (T : ℤ) • latticePeriodQuot T x = x := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, latticePeriodMod_apply,
    latticePeriodQuot_apply]
  rw [add_comm]
  exact Int.mul_ediv_add_emod (x i) (T : ℤ)

/-- Subtracting `(T : ℤ) • latticePeriodQuot T x` from $x \in \mathbb{Z}^d$ yields the fundamental
cube representative `latticePeriodMod T x`. -/
theorem sub_smul_latticePeriodQuot_eq_latticePeriodMod {d : ℕ} (T : ℕ) (x : Fin d → ℤ) :
    x - (T : ℤ) • latticePeriodQuot T x = latticePeriodMod T x := by
  rw [sub_eq_iff_eq_add, latticePeriodMod_add_smul_latticePeriodQuot]

/-- Uniqueness of Euclidean lattice reduction: for $T > 0$, if $r \in \Omega_{d,T}$ and
$r + T k = x$, then $r = \mathrm{latticePeriodMod}\,T\,x$ and
$k = \mathrm{latticePeriodQuot}\,T\,x$. -/
theorem eq_latticePeriodMod_and_quot_of_mem_latticeFundamentalCube {d T : ℕ} (hT : 0 < T)
    {x r k : Fin d → ℤ} (hr : r ∈ latticeFundamentalCube d T) (hx : r + (T : ℤ) • k = x) :
    r = latticePeriodMod T x ∧ k = latticePeriodQuot T x := by
  have hT0 : (T : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hrmod : ∀ i : Fin d, r i = x i % (T : ℤ) := fun i ↦ by
    obtain ⟨hr0, hrT⟩ := (mem_latticeFundamentalCube.mp hr) i
    have hxi : x i = r i + (T : ℤ) * k i := by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using (congr_fun hx i).symm
    rw [hxi, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr0 hrT]
  refine ⟨funext hrmod, funext fun i ↦ ?_⟩
  obtain ⟨hr0, hrT⟩ := (mem_latticeFundamentalCube.mp hr) i
  have hxi : x i = r i + (T : ℤ) * k i := by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using (congr_fun hx i).symm
  rw [latticePeriodQuot_apply, hxi, Int.add_mul_ediv_left _ _ hT0,
    Int.ediv_eq_zero_of_lt hr0 hrT, zero_add]

/-- Every $T$-periodic function agrees at $x \in \mathbb{Z}^d$ with its value at the reduced point
`latticePeriodMod T x`. -/
theorem IsLatticePeriodic.apply_latticePeriodMod {α : Type*} {d T : ℕ} {f : (Fin d → ℤ) → α}
    (hf : IsLatticePeriodic T f) (x : Fin d → ℤ) :
    f (latticePeriodMod T x) = f x := by
  rw [← sub_smul_latticePeriodQuot_eq_latticePeriodMod]
  exact hf.sub_smul x (latticePeriodQuot T x)

/-- For $T > 0$, the range of any $T$-periodic function $f : \mathbb{Z}^d \to \alpha$ equals its
image on the finite fundamental cube $\Omega_{d,T} = [0, T)^d \cap \mathbb{Z}^d$. -/
theorem IsLatticePeriodic.range_eq_image_latticeFundamentalCube {α : Type*} {d T : ℕ}
    (hT : 0 < T) {f : (Fin d → ℤ) → α} (hf : IsLatticePeriodic T f) :
    Set.range f = f '' (latticeFundamentalCube d T : Set (Fin d → ℤ)) := by
  ext y
  simp only [Set.mem_range, Set.mem_image, Finset.mem_coe]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨latticePeriodMod T x, latticePeriodMod_mem_latticeFundamentalCube hT x,
    (hf.apply_latticePeriodMod x).trans hx⟩, fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩⟩

/-- For $T > 0$, any $T$-periodic function on $\mathbb{Z}^d$ has finite range. -/
theorem IsLatticePeriodic.finite_range {α : Type*} {d T : ℕ} (hT : 0 < T)
    {f : (Fin d → ℤ) → α} (hf : IsLatticePeriodic T f) :
    (Set.range f).Finite := by
  rw [hf.range_eq_image_latticeFundamentalCube hT]
  exact (latticeFundamentalCube d T).finite_toSet.image f

/-- For $T > 0$, any $T$-periodic function $f : \mathbb{Z}^d \to \alpha$ into a linear order
attains a global minimum and a global maximum on $\mathbb{Z}^d$. -/
theorem IsLatticePeriodic.exists_min_and_max {α : Type*} [LinearOrder α] {d T : ℕ} (hT : 0 < T)
    {f : (Fin d → ℤ) → α} (hf : IsLatticePeriodic T f) :
    (∃ x₁ : Fin d → ℤ, ∀ x, f x₁ ≤ f x) ∧ (∃ x₂ : Fin d → ℤ, ∀ x, f x ≤ f x₂) := by
  have hne : (latticeFundamentalCube d T).Nonempty := latticeFundamentalCube_nonempty hT
  obtain ⟨x₁, _, hmin⟩ := (latticeFundamentalCube d T).exists_min_image f hne
  obtain ⟨x₂, _, hmax⟩ := (latticeFundamentalCube d T).exists_max_image f hne
  refine ⟨⟨x₁, fun x ↦ ?_⟩, ⟨x₂, fun x ↦ ?_⟩⟩
  · rw [← hf.apply_latticePeriodMod x]
    exact hmin (latticePeriodMod T x) (latticePeriodMod_mem_latticeFundamentalCube hT x)
  · rw [← hf.apply_latticePeriodMod x]
    exact hmax (latticePeriodMod T x) (latticePeriodMod_mem_latticeFundamentalCube hT x)

/-- For $T > 0$, any strictly positive $T$-periodic potential $V : \mathbb{Z}^d \to \mathbb{R}$ is
uniformly bounded below away from zero and uniformly bounded above on $\mathbb{Z}^d$. -/
theorem IsLatticePeriodic.exists_pos_lower_and_upper_of_pos {d T : ℕ} (hT : 0 < T)
    {V : (Fin d → ℤ) → ℝ} (hV : IsLatticePeriodic T V) (hpos : ∀ x, 0 < V x) :
    (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ x, c₁ ≤ V x) ∧ (∃ c₂ : ℝ, ∀ x, V x ≤ c₂) := by
  obtain ⟨⟨x₁, hmin⟩, ⟨x₂, hmax⟩⟩ := hV.exists_min_and_max hT
  exact ⟨⟨V x₁, hpos x₁, hmin⟩, ⟨V x₂, hmax⟩⟩

end FundamentalCube

/-! ### Cofinite filter and norm limits as $|x| \to \infty$ on $\mathbb{Z}^d$ -/

section CofiniteAsymptotics

private lemma cofinite_eq_comap_of_ball {d : ℕ} (ν : (Fin d → ℤ) → ℕ)
    (ball : ℕ → Finset (Fin d → ℤ)) (hball : ∀ r x, ν x ≤ r → x ∈ ball r) :
    (Filter.cofinite : Filter (Fin d → ℤ)) = Filter.atTop.comap ν := by
  ext s
  rw [Filter.mem_cofinite, Filter.mem_comap]
  constructor
  · intro hs
    refine ⟨Set.Ici ((hs.toFinset.sup ν) + 1), Filter.Ici_mem_atTop _, fun x hx ↦ ?_⟩
    by_contra hxs
    have hle := Finset.le_sup (f := ν) (hs.mem_toFinset.mpr hxs)
    have hge : hs.toFinset.sup ν + 1 ≤ ν x := hx
    omega
  · rintro ⟨t, ht, hts⟩
    obtain ⟨R, hR⟩ := Filter.mem_atTop_sets.mp ht
    cases R with
    | zero =>
      have hsub : (Set.univ : Set (Fin d → ℤ)) ⊆ s := fun x _ ↦ hts (hR (ν x) (Nat.zero_le _))
      rw [Set.univ_subset_iff.mp hsub, Set.compl_univ]
      exact Set.finite_empty
    | succ r =>
      refine (ball r).finite_toSet.subset fun x hx ↦ hball r x ?_
      by_contra hgt
      have hge : r + 1 ≤ ν x := by omega
      exact hx (hts (hR (ν x) hge))

/-- Unconditional filter identity for every dimension $d \in \mathbb{N}$ (including $d = 0$):
the cofinite filter on $\mathbb{Z}^d$ (`Fin d → ℤ`) equals the pullback of `Filter.atTop` along
`Combinatorics.Grid.intLInfNorm`. -/
theorem cofinite_eq_comap_intLInfNorm (d : ℕ) :
    (Filter.cofinite : Filter (Fin d → ℤ)) = Filter.atTop.comap intLInfNorm :=
  cofinite_eq_comap_of_ball intLInfNorm (intLInfBall (0 : Fin d → ℤ)) fun r x hx ↦ by
    simpa [mem_intLInfBall, intLInfDist_zero_left] using hx

/-- Unconditional filter identity for every dimension $d \in \mathbb{N}$ (including $d = 0$):
the cofinite filter on $\mathbb{Z}^d$ (`Fin d → ℤ`) equals the pullback of `Filter.atTop` along
`Combinatorics.Grid.intL1Norm`. -/
theorem cofinite_eq_comap_intL1Norm (d : ℕ) :
    (Filter.cofinite : Filter (Fin d → ℤ)) = Filter.atTop.comap intL1Norm :=
  cofinite_eq_comap_of_ball intL1Norm (intL1Ball (0 : Fin d → ℤ)) fun r x hx ↦ by
    simpa [mem_intL1Ball, intL1Dist_zero_left] using hx

/-- Metric $\varepsilon$-$R$ characterization of limits along `Filter.cofinite` on $\mathbb{Z}^d$ in
terms of `Combinatorics.Grid.intL1Norm` ($\|x\|_1 \to \infty$). -/
theorem tendsto_cofinite_iff_intL1Norm {α : Type*} [PseudoMetricSpace α] {d : ℕ}
    {f : (Fin d → ℤ) → α} {l : α} :
    Tendsto f Filter.cofinite (𝓝 l) ↔
      ∀ ε > 0, ∃ R : ℕ, ∀ x : Fin d → ℤ, R ≤ intL1Norm x → dist (f x) l < ε := by
  rw [cofinite_eq_comap_intL1Norm, Metric.tendsto_nhds]
  refine forall₂_congr fun ε _ ↦ ?_
  rw [Filter.eventually_comap, Filter.eventually_atTop]
  exact ⟨fun ⟨R, hR⟩ ↦ ⟨R, fun x hx ↦ hR (intL1Norm x) hx x rfl⟩,
    fun ⟨R, hR⟩ ↦ ⟨R, fun b hb x hxb ↦ hR x (hxb ▸ hb)⟩⟩

/-- Metric $\varepsilon$-$R$ characterization of limits along `Filter.cofinite` on $\mathbb{Z}^d$ in
terms of `Combinatorics.Grid.intLInfNorm` ($\|x\|_\infty \to \infty$). -/
theorem tendsto_cofinite_iff_intLInfNorm {α : Type*} [PseudoMetricSpace α] {d : ℕ}
    {f : (Fin d → ℤ) → α} {l : α} :
    Tendsto f Filter.cofinite (𝓝 l) ↔
      ∀ ε > 0, ∃ R : ℕ, ∀ x : Fin d → ℤ, R ≤ intLInfNorm x → dist (f x) l < ε := by
  rw [cofinite_eq_comap_intLInfNorm, Metric.tendsto_nhds]
  refine forall₂_congr fun ε _ ↦ ?_
  rw [Filter.eventually_comap, Filter.eventually_atTop]
  exact ⟨fun ⟨R, hR⟩ ↦ ⟨R, fun x hx ↦ hR (intLInfNorm x) hx x rfl⟩,
    fun ⟨R, hR⟩ ↦ ⟨R, fun b hb x hxb ↦ hR x (hxb ▸ hb)⟩⟩

end CofiniteAsymptotics

/-! ### Concrete examples -/

section Examples

/-- On $\mathbb{Z}^2$, the function $x \mapsto (x_0 \bmod 2 : \mathbb{R})$ is $2$-periodic. -/
theorem isLatticePeriodic_two_mod_zero :
    IsLatticePeriodic 2 (fun x : Fin 2 → ℤ ↦ ((x 0 % 2 : ℤ) : ℝ)) := by
  intro x i
  dsimp only
  by_cases hi : (0 : Fin 2) = i
  · subst hi
    simp
  · simp [hi]

/-- On $\mathbb{Z}^2$, the function $x \mapsto (x_0 \bmod 2 : \mathbb{R})$ is not $1$-periodic. -/
theorem not_isLatticePeriodic_one_mod_zero :
    ¬ IsLatticePeriodic 1 (fun x : Fin 2 → ℤ ↦ ((x 0 % 2 : ℤ) : ℝ)) := by
  intro h
  have h0 := h 0 0
  norm_num at h0

/-- On $\mathbb{Z}^1$, the positive function $x \mapsto 1 / (\|x\|_1 + 1)$ tends to $0$ along
`Filter.cofinite`. -/
theorem tendsto_inv_intL1Norm_add_one_cofinite :
    Tendsto (fun x : Fin 1 → ℤ ↦ (1 : ℝ) / ((intL1Norm x : ℝ) + 1))
      Filter.cofinite (𝓝 (0 : ℝ)) := by
  rw [tendsto_cofinite_iff_intL1Norm]
  intro ε hε
  obtain ⟨R, hR⟩ := exists_nat_gt (1 / ε)
  refine ⟨R, fun x hx ↦ ?_⟩
  have hpos : (0 : ℝ) < (intL1Norm x : ℝ) + 1 := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos one_pos hpos), div_lt_iff₀ hpos]
  have h1 : 1 / ε < (R : ℝ) := hR
  have h2 : (R : ℝ) ≤ (intL1Norm x : ℝ) := Nat.cast_le.mpr hx
  have h3 : 1 / ε < (intL1Norm x : ℝ) + 1 := by linarith
  have h4 := (div_lt_iff₀ hε).mp h3
  linarith

/-- On $\mathbb{Z}^1$, the decaying function $x \mapsto 1 / (\|x\|_1 + 1)$ is not $T$-periodic for
any positive period $T > 0$. -/
theorem not_isLatticePeriodic_inv_intL1Norm_add_one {T : ℕ} (hT : 0 < T) :
    ¬ IsLatticePeriodic T (fun x : Fin 1 → ℤ ↦ (1 : ℝ) / ((intL1Norm x : ℝ) + 1)) := by
  intro hper
  have h0 := hper 0 0
  dsimp only at h0
  rw [zero_add, intL1Norm_intAxisPoint, intL1Norm_zero, Int.natAbs_natCast, Nat.cast_zero,
    zero_add, div_one] at h0
  have hpos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have h1 : (T : ℝ) + 1 = 1 := by
    have := (div_eq_iff hpos.ne').mp h0
    linarith
  have hTcast : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  linarith

end Examples

end Combinatorics.Grid
