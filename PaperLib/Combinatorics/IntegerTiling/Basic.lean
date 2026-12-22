module

public import PaperLib.Combinatorics.IntegerTiling.Defs

import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.Ring

/-!
# Periodic Integer Tilings: Grids, Planes, Fibers, Prime-Power Equidistribution, and Divisor Sets

This module develops the geometric and combinatorial structure of periodic integer tilings in
$\mathbb{Z}/M\mathbb{Z}$: $D$-grids $\Lambda(x, D)$, lines $\ell_p(x)$, planes $\Pi(x, p^\alpha)$,
standard top-scale fibers $F_p$, the prime-power cyclotomic uniform distribution criterion on
adjacent planes, the Coven–Meyerowitz plane bound, and scale-$N$ and full-period divisor sets
$\mathrm{Div}_N(A)$ and $\mathrm{Div}(A)$.

## Main declarations

* `ZMod.grid`, `ZMod.mem_grid_iff_dvd_val_sub`, `ZMod.mem_grid_iff_mod_eq`, `ZMod.card_grid`:
  $D$-grids $\Lambda(x, D) \subseteq \mathbb{Z}/M\mathbb{Z}$, congruence characterizations, and
  cardinality $M / D$ when $D \mid M$.
* `ZMod.topGridStep`, `ZMod.line`, `ZMod.plane`, `ZMod.stdFiber`, `ZMod.IsTopFibered`:
  top-level grid step $D(N) = N / \prod_{p \mid N} p$, $p$-lines, $p^\alpha$-planes, standard
  $p$-fibers, and top-scale fibered sets (`ZMod.vadd_stdFiber_eq_grid`,
  `ZMod.isTopFibered_iff_exists_biUnion_vadd_stdFiber`).
* `ZMod.cyclotomic_prime_pow_dvd_maskPoly_iff`, `ZMod.cyclotomic_prime_pow_dvd_setMaskPoly_iff`:
  prime-power cyclotomic divisibility $\Phi_{p^\alpha}(X) \mid W(X)$ as equidistribution between
  $\Pi(x, p^\alpha)$ and $\Pi(x, p^{\alpha - 1})$.
* `ZMod.IsTiling.card_inter_plane_le`: plane bound
  $|A \cap \Pi(x, p^{v_p(M) - \alpha})| \le p^\alpha (|A| / p^{v_p(|A|)})$ for cyclic tilings.
* `ZMod.divSetAt`, `ZMod.divSet`, `ZMod.gcd_val_sub_comm`, `ZMod.divSetAt_vadd`,
  `ZMod.divSet_subset_divisors`: scale-$N$ and full-period divisor sets and their symmetry,
  divisibility, and translation-invariance properties.

## References

* Weiqi Zhou, *On Tiling and Spectral Sets in $\mathbb Z_{p^2}\times\mathbb Z_{p^2}$*,
  arXiv:2412.18132 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial
open scoped Pointwise

namespace ZMod

section GridsAndPlanes

variable {M : ℕ}

/-- The $D$-grid $\Lambda(x, D) = \{x + D y : y \in \mathbb{Z}/M\mathbb{Z}\}$ through
$x \in \mathbb{Z}/M\mathbb{Z}$ of step $D \in \mathbb{N}$. -/
def grid [NeZero M] (x : ZMod M) (D : ℕ) : Finset (ZMod M) :=
  Finset.univ.filter fun x' : ZMod M ↦ ∃ y : ZMod M, x' = x + (D : ZMod M) * y

theorem grid_def [NeZero M] (x : ZMod M) (D : ℕ) :
    grid x D = Finset.univ.filter fun x' : ZMod M ↦ ∃ y : ZMod M, x' = x + (D : ZMod M) * y :=
  rfl

@[simp, grind =]
theorem mem_grid_iff [NeZero M] {x x' : ZMod M} {D : ℕ} :
    x' ∈ grid x D ↔ ∃ y : ZMod M, x' = x + (D : ZMod M) * y := by
  simp [grid_def]

/-- Every point $x \in \mathbb{Z}/M\mathbb{Z}$ belongs to its own $D$-grid $\Lambda(x, D)$. -/
theorem self_mem_grid [NeZero M] (x : ZMod M) (D : ℕ) : x ∈ grid x D :=
  mem_grid_iff.mpr ⟨0, by simp⟩

/-- When $D \mid M$, membership in `grid x D` is equivalent to $D \mid \mathrm{val}(x - x')$. -/
theorem mem_grid_iff_dvd_val_sub [NeZero M] {x x' : ZMod M} {D : ℕ} (hD : D ∣ M) :
    x' ∈ grid x D ↔ D ∣ (x - x').val := by
  rw [mem_grid_iff]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · have hsub : x - x' = (D : ZMod M) * (-y) := by rw [hy]; ring
    have hcast : ((x - x').val : ZMod D) = 0 := by
      have hc := congrArg (ZMod.castHom hD (ZMod D)) hsub
      rwa [← natCast_val_eq_castHom hD, map_mul, map_natCast, natCast_self, zero_mul] at hc
    exact (ZMod.natCast_eq_zero_iff (x - x').val D).mp hcast
  · refine ⟨-(k : ZMod M), ?_⟩
    have hval : x - x' = (D : ZMod M) * (k : ZMod M) := by
      rw [← natCast_zmod_val (x - x'), hk, Nat.cast_mul]
    calc x' = x - (x - x') := (sub_sub_cancel x x').symm
      _ = x - (D : ZMod M) * (k : ZMod M) := by rw [hval]
      _ = x + (D : ZMod M) * (-(k : ZMod M)) := by ring

/-- When $D \mid M$, $x' \in \Lambda(x, D)$ if and only if $\mathrm{val}(x') \equiv \mathrm{val}(x)
\pmod D$. -/
theorem mem_grid_iff_mod_eq [NeZero M] {x x' : ZMod M} {D : ℕ} (hD : D ∣ M) :
    x' ∈ grid x D ↔ x'.val % D = x.val % D := by
  have : NeZero D := ⟨(Nat.pos_of_dvd_of_pos hD (NeZero.pos M)).ne'⟩
  rw [mem_grid_iff_dvd_val_sub hD, ← ZMod.natCast_eq_zero_iff, natCast_val_eq_castHom hD,
    map_sub, sub_eq_zero, eq_comm, ← natCast_val_eq_castHom hD, ← natCast_val_eq_castHom hD,
    ZMod.natCast_eq_natCast_iff, Nat.ModEq]

/-- When $D \mid M$, `grid x D` is the fiber of `ZMod.castHom hD (ZMod D)` containing `x`. -/
theorem grid_eq_filter_castHom [NeZero M] (x : ZMod M) {D : ℕ} (hD : D ∣ M) :
    grid x D = Finset.univ.filter fun x' : ZMod M ↦
      ZMod.castHom hD (ZMod D) x' = ZMod.castHom hD (ZMod D) x := by
  have : NeZero D := ⟨(Nat.pos_of_dvd_of_pos hD (NeZero.pos M)).ne'⟩
  ext x'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_grid_iff_mod_eq hD,
    ← natCast_val_eq_castHom hD, ZMod.natCast_eq_natCast_iff, Nat.ModEq]

/-- Two elements lying in the same $D$-grid ($D \mid M$) determine the same $D$-grid. -/
theorem grid_eq_of_mem [NeZero M] {x x' : ZMod M} {D : ℕ} (hD : D ∣ M) (hx' : x' ∈ grid x D) :
    grid x' D = grid x D := by
  rw [mem_grid_iff_mod_eq hD] at hx'
  ext z
  simp only [mem_grid_iff_mod_eq hD, hx']

/-- When $D \mid M$, the $D$-grid $\Lambda(x, D)$ in $\mathbb{Z}/M\mathbb{Z}$ has cardinality
$M / D$. -/
@[simp, grind =]
theorem card_grid [NeZero M] (x : ZMod M) {D : ℕ} (hD : D ∣ M) :
    (grid x D).card = M / D := by
  have hDpos : 0 < D := Nat.pos_of_dvd_of_pos hD (NeZero.pos M)
  set r := x.val % D
  have hr : r < D := Nat.mod_lt _ hDpos
  have hbij : (grid x D).card = (Finset.range (M / D)).card := by
    refine Finset.card_bij (fun x' _ ↦ x'.val / D) ?_ ?_ ?_
    · exact fun x' _ ↦ Finset.mem_range.mpr
        (Nat.div_lt_of_lt_mul (by rw [Nat.mul_div_cancel' hD]; exact val_lt x'))
    · intro x₁ hx₁ x₂ hx₂ hdiv
      rw [mem_grid_iff_mod_eq hD] at hx₁ hx₂
      apply val_injective
      rw [← Nat.div_add_mod x₁.val D, ← Nat.div_add_mod x₂.val D, hdiv, hx₁, hx₂]
    · intro q hq
      rw [Finset.mem_range] at hq
      have hlt : D * q + r < M := by
        calc D * q + r < D * q + D := Nat.add_lt_add_left hr (D * q)
          _ = D * (q + 1) := by ring
          _ ≤ D * (M / D) := Nat.mul_le_mul_left D (Nat.succ_le_of_lt hq)
          _ = M := Nat.mul_div_cancel' hD
      refine ⟨((D * q + r : ℕ) : ZMod M), ?_, ?_⟩
      · rw [mem_grid_iff_mod_eq hD, val_natCast_of_lt hlt, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      · rw [val_natCast_of_lt hlt, add_comm, Nat.add_mul_div_left r q hDpos,
          Nat.div_eq_zero_iff.mpr (Or.inr hr), zero_add]
  simpa using hbij

/-- The top-level grid step $D(N) = N / \prod_{p \in \mathrm{primeFactors}(N)} p$. -/
def topGridStep (N : ℕ) : ℕ :=
  N / ∏ p ∈ N.primeFactors, p

theorem topGridStep_def (N : ℕ) :
    topGridStep N = N / ∏ p ∈ N.primeFactors, p :=
  rfl

@[simp, grind =]
theorem topGridStep_zero : topGridStep 0 = 0 := by
  simp [topGridStep_def]

@[simp, grind =]
theorem topGridStep_one : topGridStep 1 = 1 := by
  simp [topGridStep_def]

/-- The top-level grid step `topGridStep N` divides $N$. -/
theorem topGridStep_dvd (N : ℕ) : topGridStep N ∣ N := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · rw [topGridStep_def]
    exact Nat.div_dvd_of_dvd (prod_dvd_of_pairwise_coprime
      (fun p hp q hq hpq ↦ (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq)
      fun p hp ↦ Nat.dvd_of_mem_primeFactors hp)

/-- The line $\ell_p(x) = \Lambda(x, M / p^{v_p(M)})$ through $x \in \mathbb{Z}/M\mathbb{Z}$ in
the $p$-direction. -/
def line [NeZero M] (p : ℕ) (x : ZMod M) : Finset (ZMod M) :=
  grid x (M / p ^ M.factorization p)

theorem line_def [NeZero M] (p : ℕ) (x : ZMod M) :
    line p x = grid x (M / p ^ M.factorization p) :=
  rfl

@[simp, grind =]
theorem mem_line_iff [NeZero M] {p : ℕ} {x x' : ZMod M} :
    x' ∈ line p x ↔ x' ∈ grid x (M / p ^ M.factorization p) :=
  Iff.rfl

@[simp, grind =]
theorem card_line [NeZero M] (p : ℕ) (x : ZMod M) :
    (line p x).card = p ^ M.factorization p := by
  have hdvd : p ^ M.factorization p ∣ M := Nat.ordProj_dvd M p
  rw [line_def, card_grid x (Nat.div_dvd_of_dvd hdvd), Nat.div_div_self hdvd (NeZero.ne M)]

/-- The plane $\Pi(x, p^\alpha) = \Lambda(x, p^\alpha)$ through $x \in \mathbb{Z}/M\mathbb{Z}$
perpendicular to the $p$-direction on scale $p^\alpha$. -/
def plane [NeZero M] (p α : ℕ) (x : ZMod M) : Finset (ZMod M) :=
  grid x (p ^ α)

theorem plane_def [NeZero M] (p α : ℕ) (x : ZMod M) :
    plane p α x = grid x (p ^ α) :=
  rfl

@[simp, grind =]
theorem mem_plane_iff [NeZero M] {p α : ℕ} {x x' : ZMod M} :
    x' ∈ plane p α x ↔ ∃ y : ZMod M, x' = x + ((p ^ α : ℕ) : ZMod M) * y :=
  mem_grid_iff

@[simp, grind =]
theorem plane_zero [NeZero M] (p : ℕ) (x : ZMod M) :
    plane p 0 x = Finset.univ := by
  ext x'
  simp only [mem_plane_iff, pow_zero, Nat.cast_one, one_mul, Finset.mem_univ, iff_true]
  exact ⟨x' - x, by ring⟩

@[simp, grind =]
theorem card_plane [NeZero M] {p α : ℕ} (h : p ^ α ∣ M) (x : ZMod M) :
    (plane p α x).card = M / p ^ α :=
  card_grid x h

/-- The standard top-scale fiber $F_p = \{0, M/p, 2M/p, \dots, (p-1)M/p\} \subseteq
\mathbb{Z}/M\mathbb{Z}$ in the $p$-direction. -/
def stdFiber (p : ℕ) : Finset (ZMod M) :=
  (Finset.range p).image fun k ↦ ((k * (M / p) : ℕ) : ZMod M)

theorem stdFiber_def (p : ℕ) :
    stdFiber (M := M) p = (Finset.range p).image fun k ↦ ((k * (M / p) : ℕ) : ZMod M) :=
  rfl

@[simp, grind =]
theorem mem_stdFiber_iff {p : ℕ} {z : ZMod M} :
    z ∈ stdFiber p ↔ ∃ k < p, ((k * (M / p) : ℕ) : ZMod M) = z := by
  simp [stdFiber_def]

@[simp, grind =]
theorem card_stdFiber [NeZero M] {p : ℕ} (hp : p.Prime) (hpM : p ∣ M) :
    (stdFiber (M := M) p).card = p := by
  rw [stdFiber_def, Finset.card_image_of_injOn, Finset.card_range]
  intro k₁ hk₁ k₂ hk₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
  have hq_pos : 0 < M / p := Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hpM) hp.pos
  have hlt : ∀ k < p, k * (M / p) < M := fun k hk ↦ by
    calc k * (M / p) < p * (M / p) := Nat.mul_lt_mul_of_pos_right hk hq_pos
      _ = M := Nat.mul_div_cancel' hpM
  have hval := congrArg ZMod.val heq
  rw [val_natCast_of_lt (hlt k₁ hk₁), val_natCast_of_lt (hlt k₂ hk₂)] at hval
  exact Nat.eq_of_mul_eq_mul_right hq_pos hval

/-- Translating `stdFiber p` by $x \in \mathbb{Z}/M\mathbb{Z}$ yields the $(M/p)$-grid through
$x$. -/
theorem vadd_stdFiber_eq_grid [NeZero M] {p : ℕ} (hp : p.Prime) (hpM : p ∣ M) (x : ZMod M) :
    x +ᵥ stdFiber p = grid x (M / p) := by
  refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
  · rcases Finset.mem_vadd_finset.mp hz with ⟨f, hf, rfl⟩
    rcases mem_stdFiber_iff.mp hf with ⟨k, _, rfl⟩
    exact mem_grid_iff.mpr ⟨(k : ZMod M), by simp [vadd_eq_add, Nat.cast_mul, mul_comm]⟩
  · rw [card_grid x (Nat.div_dvd_of_dvd hpM), Finset.card_vadd_finset, card_stdFiber hp hpM,
      Nat.div_div_self hpM (NeZero.ne M)]

/-- A subset $A \subseteq \mathbb{Z}/M\mathbb{Z}$ is $M$-fibered in the $p$-direction if it is a
union of $(M/p)$-grids. -/
def IsTopFibered [NeZero M] (p : ℕ) (A : Finset (ZMod M)) : Prop :=
  ∀ x ∈ A, grid x (M / p) ⊆ A

theorem isTopFibered_def [NeZero M] (p : ℕ) (A : Finset (ZMod M)) :
    IsTopFibered p A = (∀ x ∈ A, grid x (M / p) ⊆ A) :=
  rfl

@[simp, grind =]
theorem isTopFibered_iff [NeZero M] {p : ℕ} {A : Finset (ZMod M)} :
    IsTopFibered p A ↔ ∀ x ∈ A, grid x (M / p) ⊆ A :=
  Iff.rfl

/-- When $p$ is prime and $p \mid M$, `IsTopFibered p A` is equivalent to $A = A' * F_p$ for some
subset $A' \subseteq A$. -/
theorem isTopFibered_iff_exists_biUnion_vadd_stdFiber [NeZero M] {p : ℕ} (hp : p.Prime)
    (hpM : p ∣ M) (A : Finset (ZMod M)) :
    IsTopFibered p A ↔ ∃ A' ⊆ A, A = A'.biUnion fun x ↦ x +ᵥ stdFiber p := by
  have hdiv_dvd : M / p ∣ M := Nat.div_dvd_of_dvd hpM
  rw [isTopFibered_iff]
  refine ⟨fun h ↦ ⟨A, Finset.Subset.rfl, ?_⟩, fun ⟨A', _, hA⟩ x hx ↦ ?_⟩
  · refine Finset.Subset.antisymm (fun x hx ↦ Finset.mem_biUnion.mpr ⟨x, hx, ?_⟩) ?_
    · rw [vadd_stdFiber_eq_grid hp hpM]; exact self_mem_grid x (M / p)
    · refine Finset.biUnion_subset.mpr fun x hx ↦ ?_
      rw [vadd_stdFiber_eq_grid hp hpM]; exact h x hx
  · rw [hA] at hx ⊢
    rcases Finset.mem_biUnion.mp hx with ⟨a', ha', hxa'⟩
    rw [vadd_stdFiber_eq_grid hp hpM] at hxa'
    rw [grid_eq_of_mem hdiv_dvd hxa']
    intro z hz
    refine Finset.mem_biUnion.mpr ⟨a', ha', ?_⟩
    rwa [vadd_stdFiber_eq_grid hp hpM]

private lemma cyclotomic_prime_pow_dvd_maskPoly_self_iff {p m : ℕ} (hp : p.Prime)
    [NeZero (p ^ (m + 1))] (u : ZMod (p ^ (m + 1)) → ℤ) :
    Polynomial.cyclotomic (p ^ (m + 1)) ℤ ∣ maskPoly u ↔
      ∀ r < p ^ m, ∀ k < p,
        u ((r + k * p ^ m : ℕ) : ZMod (p ^ (m + 1))) = u (r : ZMod (p ^ (m + 1))) := by
  have hp_pos : 0 < p := hp.pos
  have hqm_pos : 0 < p ^ m := pow_pos hp_pos m
  have hdeg_cyc : (Polynomial.cyclotomic (p ^ (m + 1)) ℤ).natDegree = (p - 1) * p ^ m := by
    rw [natDegree_cyclotomic, Nat.totient_prime_pow hp (Nat.succ_pos m)]
    simp [mul_comm]
  refine ⟨fun ⟨Q, hQ⟩ r hr k hk ↦ ?_, fun hunif ↦ ?_⟩
  · by_cases hQ0 : Q = 0
    · rw [hQ0, mul_zero, maskPoly_eq_zero_iff] at hQ; simp [hQ]
    have hu_ne : maskPoly u ≠ 0 := hQ ▸ mul_ne_zero (cyclotomic_ne_zero _ ℤ) hQ0
    have hdeg_u : (maskPoly u).natDegree < p ^ (m + 1) := natDegree_maskPoly_lt hu_ne
    have hdeg_mul : (maskPoly u).natDegree = (p - 1) * p ^ m + Q.natDegree := by
      rw [hQ, natDegree_mul (cyclotomic_ne_zero _ ℤ) hQ0, hdeg_cyc]
    have deg_Q_helper : (p - 1) * p ^ m + p ^ m = p ^ (m + 1) := by
      calc (p - 1) * p ^ m + p ^ m = (p - 1 + 1) * p ^ m := by ring
        _ = p ^ (m + 1) := by rw [Nat.sub_add_cancel hp.one_le, pow_succ']
    have hdeg_Q : Q.natDegree < p ^ m := by lia
    have hcoeff_prod : ∀ j < p,
        (Polynomial.cyclotomic (p ^ (m + 1)) ℤ * Q).coeff (r + j * p ^ m) = Q.coeff r := by
      intro j hj
      rw [cyclotomic_prime_pow_eq_geom_sum hp, Finset.sum_mul, finsetSum_coeff]
      simp_rw [← pow_mul]
      rw [Finset.sum_eq_single j]
      · rw [mul_comm (p ^ m) j, coeff_X_pow_mul' Q (j * p ^ m) (r + j * p ^ m),
          ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.le_add_left _ _) h), Nat.add_sub_cancel]
      · intro i _ hij
        rw [mul_comm (p ^ m) i]
        rcases lt_trichotomy i j with hij_lt | rfl | hij_gt
        · have hle_ij : i * p ^ m ≤ r + j * p ^ m :=
            (Nat.mul_le_mul_right _ hij_lt.le).trans (Nat.le_add_left _ _)
          have hsub_ge : p ^ m ≤ r + j * p ^ m - i * p ^ m := by
            calc p ^ m = 1 * p ^ m := (one_mul _).symm
              _ ≤ (j - i) * p ^ m := Nat.mul_le_mul_right _ (Nat.sub_pos_of_lt hij_lt)
              _ = j * p ^ m - i * p ^ m := Nat.sub_mul j i (p ^ m)
              _ ≤ r + j * p ^ m - i * p ^ m := by lia
          rw [coeff_X_pow_mul' Q (i * p ^ m) (r + j * p ^ m),
            ite_eq_left_iff.mpr (fun h ↦ absurd hle_ij h)]
          exact coeff_eq_zero_of_natDegree_lt (hdeg_Q.trans_le hsub_ge)
        · exact absurd rfl hij
        · have hlt_ij : r + j * p ^ m < i * p ^ m := by
            calc r + j * p ^ m < p ^ m + j * p ^ m := Nat.add_lt_add_right hr _
              _ = (j + 1) * p ^ m := by ring
              _ ≤ i * p ^ m := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hij_gt)
          rw [coeff_X_pow_mul' Q (i * p ^ m) (r + j * p ^ m),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hlt_ij))]
      · exact fun hj_mem ↦ absurd (Finset.mem_range.mpr hj) hj_mem
    have hlt_rk : ∀ j < p, r + j * p ^ m < p ^ (m + 1) := fun j hj ↦ by
      calc r + j * p ^ m < p ^ m + j * p ^ m := Nat.add_lt_add_right hr _
        _ = (j + 1) * p ^ m := by ring
        _ ≤ p * p ^ m := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)
        _ = p ^ (m + 1) := (pow_succ' p m).symm
    have hc_k := hcoeff_prod k hk
    have hc_0 := hcoeff_prod 0 hp_pos
    simp only [zero_mul, add_zero] at hc_0
    rw [← hQ, coeff_maskPoly_of_lt u (hlt_rk k hk)] at hc_k
    rw [← hQ, coeff_maskPoly_of_lt u (by simpa using hlt_rk 0 hp_pos)] at hc_0
    exact hc_k.trans hc_0.symm
  · refine ⟨∑ r ∈ Finset.range (p ^ m), Polynomial.monomial r (u (r : ZMod (p ^ (m + 1)))), ?_⟩
    ext n
    rw [coeff_maskPoly, cyclotomic_prime_pow_eq_geom_sum hp, Finset.sum_mul, finsetSum_coeff]
    split_ifs with hn
    · set r := n % p ^ m
      set k := n / p ^ m
      have hr : r < p ^ m := Nat.mod_lt n hqm_pos
      have hk : k < p := Nat.div_lt_of_lt_mul (by rwa [← pow_succ p m])
      have hn_eq : r + k * p ^ m = n := by
        calc r + k * p ^ m = p ^ m * k + r := by ring
          _ = n := Nat.div_add_mod n (p ^ m)
      rw [← hn_eq, hunif r hr k hk, Finset.sum_eq_single k]
      · rw [← pow_mul, mul_comm (p ^ m) k, coeff_X_pow_mul' _ (k * p ^ m) (r + k * p ^ m),
          ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.le_add_left _ _) h), Nat.add_sub_cancel,
          finsetSum_coeff]
        simp_rw [coeff_monomial_apply]
        rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mpr hr) h)]
      · intro i _ hik
        rw [← pow_mul, coeff_X_pow_mul']
        split_ifs with hle
        · rw [finsetSum_coeff]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          rw [coeff_monomial_apply, ite_eq_right_iff]
          intro hjeq
          have hdiv_eq : (j + i * p ^ m) / p ^ m = (r + k * p ^ m) / p ^ m :=
            congrArg (· / p ^ m) (by lia)
          rw [Nat.add_mul_div_right j i hqm_pos, Nat.div_eq_zero_iff.mpr (Or.inr hj), zero_add,
            Nat.add_mul_div_right r k hqm_pos, Nat.div_eq_zero_iff.mpr (Or.inr hr), zero_add]
            at hdiv_eq
          exact absurd hdiv_eq hik
        · rfl
      · exact fun hk_mem ↦ absurd (Finset.mem_range.mpr hk) hk_mem
    · symm
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [← pow_mul, coeff_X_pow_mul']
      split_ifs with hle
      · rw [finsetSum_coeff]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [coeff_monomial_apply, ite_eq_right_iff]
        intro hjeq
        have hn_lt : n < p ^ (m + 1) := by
          calc n = p ^ m * i + j := by lia
            _ < p ^ m * i + p ^ m := Nat.add_lt_add_left hj _
            _ = p ^ m * (i + 1) := by ring
            _ ≤ p ^ m * p := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hi)
            _ = p ^ (m + 1) := (pow_succ p m).symm
        exact absurd hn_lt hn
      · rfl

/-- Prime-power cyclotomic divisibility characterization for weighted multisets: for prime $p$,
$\alpha \ge 1$, and $p^\alpha \mid M$, $\Phi_{p^\alpha}(X) \mid W(X)$ in $\mathbb{Z}[X]$ if and
only if for every $x \in \mathbb{Z}/M\mathbb{Z}$,
$p \sum_{a \in \Pi(x, p^\alpha)} w(a) = \sum_{a \in \Pi(x, p^{\alpha - 1})} w(a)$. -/
theorem cyclotomic_prime_pow_dvd_maskPoly_iff [NeZero M] {p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α)
    (hdiv : p ^ α ∣ M) (w : ZMod M → ℤ) :
    Polynomial.cyclotomic (p ^ α) ℤ ∣ maskPoly w ↔
      ∀ x : ZMod M,
        (p : ℤ) * ∑ a ∈ plane p α x, w a = ∑ a ∈ plane p (α - 1) x, w a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_of_ne_zero (by lia : α ≠ 0)).ne'
  change Polynomial.cyclotomic (p ^ (m + 1)) ℤ ∣ maskPoly w ↔
    ∀ x : ZMod M, (p : ℤ) * ∑ a ∈ plane p (m + 1) x, w a = ∑ a ∈ plane p m x, w a
  have hq_pos : 0 < p ^ (m + 1) := pow_pos hp.pos (m + 1)
  have hqm_pos : 0 < p ^ m := pow_pos hp.pos m
  have : NeZero (p ^ (m + 1)) := ⟨hq_pos.ne'⟩
  have hdiv_prev : p ^ m ∣ M := (pow_dvd_pow p (Nat.le_succ m)).trans hdiv
  rw [← cyclotomic_dvd_maskPoly_inducedWeight_iff hdiv dvd_rfl w,
    cyclotomic_prime_pow_dvd_maskPoly_self_iff hp]
  have hind_eq_plane : ∀ x : ZMod M,
      inducedWeight (p ^ (m + 1)) w (ZMod.castHom hdiv (ZMod (p ^ (m + 1))) x) =
        ∑ a ∈ plane p (m + 1) x, w a := fun x ↦ by
    rw [inducedWeight_eq_sum_castHom hdiv, plane_def, grid_eq_filter_castHom x hdiv]
  have hlt_pow : ∀ r < p ^ m, ∀ j < p, r + j * p ^ m < p ^ (m + 1) := fun r hr j hj ↦ by
    calc r + j * p ^ m < p ^ m + j * p ^ m := Nat.add_lt_add_right hr _
      _ = (j + 1) * p ^ m := by ring
      _ ≤ p * p ^ m := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)
      _ = p ^ (m + 1) := (pow_succ' p m).symm
  have hplane_decomp : ∀ (r : ℕ) (hr : r < p ^ m) (x : ZMod M),
      x.val % p ^ m = r →
        ∑ a ∈ plane p m x, w a =
          ∑ k ∈ Finset.range p,
            inducedWeight (p ^ (m + 1)) w ((r + k * p ^ m : ℕ) : ZMod (p ^ (m + 1))) := by
    intro r hr x hxr
    rw [plane_def]
    have hsub_fibers : ∀ k ∈ Finset.range p,
        inducedWeight (p ^ (m + 1)) w ((r + k * p ^ m : ℕ) : ZMod (p ^ (m + 1))) =
          ∑ a ∈ (grid x (p ^ m)).filter
            (fun a ↦ ZMod.castHom hdiv (ZMod (p ^ (m + 1))) a =
              ((r + k * p ^ m : ℕ) : ZMod (p ^ (m + 1)))), w a := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [inducedWeight_eq_sum_castHom hdiv]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_grid_iff_mod_eq hdiv_prev, hxr]
      refine ⟨fun ha ↦ ⟨?_, ha⟩, fun ⟨_, ha⟩ ↦ ha⟩
      rw [← natCast_val_eq_castHom hdiv] at ha
      have hmod := (ZMod.natCast_eq_natCast_iff a.val (r + k * p ^ m) (p ^ (m + 1))).mp ha
      rw [Nat.ModEq, Nat.mod_eq_of_lt (hlt_pow r hr k hk)] at hmod
      rw [← Nat.mod_mod_of_dvd a.val (pow_dvd_pow p (Nat.le_succ m)), hmod,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    rw [Finset.sum_congr rfl hsub_fibers, ← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      refine ⟨fun ha ↦ ⟨(a.val % p ^ (m + 1)) / p ^ m,
        Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact Nat.mod_lt a.val hq_pos), ha, ?_⟩,
        fun ⟨_, _, ha, _⟩ ↦ ha⟩
      have ha_mod : a.val % p ^ m = r := by rwa [mem_grid_iff_mod_eq hdiv_prev, hxr] at ha
      have hmod_prev : (a.val % p ^ (m + 1)) % p ^ m = r := by
        rw [Nat.mod_mod_of_dvd a.val (pow_dvd_pow p (Nat.le_succ m)), ha_mod]
      have hdecomp : r + (a.val % p ^ (m + 1)) / p ^ m * p ^ m = a.val % p ^ (m + 1) := by
        conv_rhs => rw [← Nat.div_add_mod (a.val % p ^ (m + 1)) (p ^ m), hmod_prev]
        ring
      rw [hdecomp, ← natCast_val_eq_castHom hdiv]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq a.val (p ^ (m + 1))).symm
    · intro k₁ hk₁ k₂ hk₂ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
      have hval := congrArg ZMod.val ((Finset.mem_filter.mp ha₁).2.symm.trans
        (Finset.mem_filter.mp ha₂).2)
      rw [val_natCast_of_lt (hlt_pow r hr k₁ hk₁),
        val_natCast_of_lt (hlt_pow r hr k₂ hk₂)] at hval
      exact hne (Nat.eq_of_mul_eq_mul_right hqm_pos (Nat.add_left_cancel hval))
  refine ⟨fun hunif x ↦ ?_, fun hplane r hr k hk ↦ ?_⟩
  · set r := x.val % p ^ m
    have hr : r < p ^ m := Nat.mod_lt x.val hqm_pos
    set k := (x.val % p ^ (m + 1)) / p ^ m
    have hk : k < p := Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact Nat.mod_lt x.val hq_pos)
    have hx_cast : ZMod.castHom hdiv (ZMod (p ^ (m + 1))) x =
        ((r + k * p ^ m : ℕ) : ZMod (p ^ (m + 1))) := by
      have hmod_prev : (x.val % p ^ (m + 1)) % p ^ m = r :=
        Nat.mod_mod_of_dvd x.val (pow_dvd_pow p (Nat.le_succ m))
      have hdecomp : r + k * p ^ m = x.val % p ^ (m + 1) := by
        conv_rhs => rw [← Nat.div_add_mod (x.val % p ^ (m + 1)) (p ^ m), hmod_prev]
        ring
      rw [hdecomp, ← natCast_val_eq_castHom hdiv]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq x.val (p ^ (m + 1))).symm
    rw [← hind_eq_plane x, hx_cast, hunif r hr k hk, hplane_decomp r hr x rfl]
    have hsum_const : (∑ j ∈ Finset.range p,
          inducedWeight (p ^ (m + 1)) w ((r + j * p ^ m : ℕ) : ZMod (p ^ (m + 1)))) =
        ∑ _j ∈ Finset.range p, inducedWeight (p ^ (m + 1)) w (r : ZMod (p ^ (m + 1))) :=
      Finset.sum_congr rfl fun j hj ↦ hunif r hr j (Finset.mem_range.mp hj)
    rw [hsum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · have hlt_M : ∀ j < p, r + j * p ^ m < M := fun j hj ↦
      (hlt_pow r hr j hj).trans_le (Nat.le_of_dvd (NeZero.pos M) hdiv)
    let xk : ZMod M := ((r + k * p ^ m : ℕ) : ZMod M)
    let x0 : ZMod M := (r : ZMod M)
    have hsame_plane : plane p m xk = plane p m x0 := by
      refine grid_eq_of_mem hdiv_prev ?_
      rw [mem_grid_iff_mod_eq hdiv_prev, val_natCast_of_lt (hlt_M k hk),
        val_natCast_of_lt (by simpa using hlt_M 0 hp.pos), Nat.add_mul_mod_self_right]
    have heq_k := hplane xk
    have heq_0 := hplane x0
    rw [← hind_eq_plane xk, hsame_plane] at heq_k
    rw [← hind_eq_plane x0] at heq_0
    simp only [xk, x0, map_natCast] at heq_k heq_0
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) (heq_k.trans heq_0.symm)

/-- Prime-power cyclotomic uniform distribution for finite sets: for prime $p$, $\alpha \ge 1$, and
$p^\alpha \mid M$, $\Phi_{p^\alpha}(X) \mid A(X)$ if and only if
$p |A \cap \Pi(x, p^\alpha)| = |A \cap \Pi(x, p^{\alpha - 1})|$ for all
$x \in \mathbb{Z}/M\mathbb{Z}$. -/
theorem cyclotomic_prime_pow_dvd_setMaskPoly_iff [NeZero M] {p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α)
    (hdiv : p ^ α ∣ M) (A : Finset (ZMod M)) :
    Polynomial.cyclotomic (p ^ α) ℤ ∣ setMaskPoly A ↔
      ∀ x : ZMod M,
        p * (A ∩ plane p α x).card = (A ∩ plane p (α - 1) x).card := by
  have hsum_inter : ∀ (β : ℕ) (x : ZMod M),
      ∑ a ∈ plane p β x, setWeight A a = ((A ∩ plane p β x).card : ℤ) := fun β x ↦ by
    simp_rw [setWeight_apply, Finset.sum_ite_mem, Finset.inter_comm, Finset.card_eq_sum_ones,
      Nat.cast_sum, Nat.cast_one]
  rw [setMaskPoly_eq_maskPoly, cyclotomic_prime_pow_dvd_maskPoly_iff hp hα hdiv]
  refine forall_congr' fun x ↦ ?_
  rw [hsum_inter, hsum_inter, ← Nat.cast_mul, Nat.cast_inj]

/-- Plane bound: if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$), $p$ is prime, and
$\alpha \le v_p(M)$, then for every $x \in \mathbb{Z}/M\mathbb{Z}$,
$|A \cap \Pi(x, p^{v_p(M) - \alpha})| \le p^\alpha (|A| / p^{v_p(|A|)})$. -/
theorem IsTiling.card_inter_plane_le [NeZero M] {A B : Finset (ZMod M)} (h : IsTiling A B)
    {p α : ℕ} (hp : p.Prime) (hα : α ≤ M.factorization p) (x : ZMod M) :
    (A ∩ plane p (M.factorization p - α) x).card ≤
      p ^ α * (A.card / p ^ A.card.factorization p) := by
  classical
  set n := M.factorization p
  let c : ℕ → ℕ := fun k ↦ ((Finset.Icc 1 k).filter fun j ↦
    Polynomial.cyclotomic (p ^ j) ℤ ∣ setMaskPoly A).card
  have hT1 := satisfiesT1_iff_nat.mp h.satisfiesT1_left
  have hbeta_eq : A.card.factorization p = c n := by
    have hprod_ne : ∀ s ∈ primePowCyclotomicDivisors A, s.minFac ≠ 0 := fun s _ ↦
      (Nat.minFac_pos s).ne'
    rw [hT1, Nat.factorization_prod_apply hprod_ne]
    have hterm : ∀ s ∈ primePowCyclotomicDivisors A,
        s.minFac.factorization p = if s.minFac = p then 1 else 0 := fun s hs ↦ by
      have hq : s.minFac.Prime :=
        Nat.minFac_prime (mem_primePowCyclotomicDivisors_iff.mp hs).2.1.ne_one
      rw [hq.factorization, Finsupp.single_apply]
      exact if_congr eq_comm rfl rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Nat.cast_id]
    refine Finset.card_bij (fun s _ ↦ s.factorization p) ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_filter] at hs
      rcases mem_primePowCyclotomicDivisors_iff.mp hs.1 with ⟨hsM, hsP, hdvd⟩
      obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff s).mp hsP
      have hqp : q = p := by rw [hq.pow_minFac hk.ne'] at hs; exact hs.2
      subst hqp
      have hkn : k ≤ n := (hp.pow_dvd_iff_le_factorization (NeZero.ne M)).mp hsM
      rw [hp.factorization_pow, Finsupp.single_eq_same]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk, hkn⟩, hdvd⟩
    · intro s₁ hs₁ s₂ hs₂ hfeq
      rw [Finset.mem_filter] at hs₁ hs₂
      rcases mem_primePowCyclotomicDivisors_iff.mp hs₁.1 with ⟨_, hsP₁, _⟩
      rcases mem_primePowCyclotomicDivisors_iff.mp hs₂.1 with ⟨_, hsP₂, _⟩
      calc s₁ = s₁.minFac ^ s₁.factorization s₁.minFac := hsP₁.minFac_pow_factorization_eq.symm
        _ = p ^ s₂.factorization p := by rw [hs₁.2, hfeq]
        _ = s₂ := by rw [← hs₂.2, hsP₂.minFac_pow_factorization_eq]
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      rcases hj with ⟨⟨hj1, hjn⟩, hdvd⟩
      have hj_ne : j ≠ 0 := by lia
      refine ⟨p ^ j, Finset.mem_filter.mpr ⟨mem_primePowCyclotomicDivisors_iff.mpr
        ⟨(pow_dvd_pow p hjn).trans (Nat.ordProj_dvd M p), hp.isPrimePow.pow hj_ne, hdvd⟩,
        hp.pow_minFac hj_ne⟩, ?_⟩
      rw [hp.factorization_pow, Finsupp.single_eq_same]
  have hstep : ∀ k ≤ n, p ^ c k * (A ∩ plane p k x).card ≤ A.card := by
    intro k hk
    induction k with
    | zero =>
      have hc0 : c 0 = 0 := by simp [c]
      simp [hc0, plane_zero]
    | succ k ih =>
      have hk_le : k ≤ n := Nat.le_of_succ_le hk
      have hsub_plane : plane p (k + 1) x ⊆ plane p k x := fun z hz ↦ by
        rcases mem_plane_iff.mp hz with ⟨y, rfl⟩
        exact mem_plane_iff.mpr ⟨(p : ZMod M) * y, by simp [pow_succ, mul_assoc]⟩
      have hc_split : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
      by_cases hdvd : Polynomial.cyclotomic (p ^ (k + 1)) ℤ ∣ setMaskPoly A
      · have hc_succ : c (k + 1) = c k + 1 := by
          dsimp [c]
          rw [hc_split, Finset.filter_insert, ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h),
            Finset.card_insert_of_notMem (by simp)]
        have hp_dvd : p ^ (k + 1) ∣ M := (pow_dvd_pow p hk).trans (Nat.ordProj_dvd M p)
        have hunif : p * (A ∩ plane p (k + 1) x).card = (A ∩ plane p k x).card :=
          (cyclotomic_prime_pow_dvd_setMaskPoly_iff hp (Nat.succ_pos k) hp_dvd A).mp hdvd x
        calc p ^ c (k + 1) * (A ∩ plane p (k + 1) x).card
            = p ^ c k * (p * (A ∩ plane p (k + 1) x).card) := by rw [hc_succ, pow_succ, mul_assoc]
          _ = p ^ c k * (A ∩ plane p k x).card := by rw [hunif]
          _ ≤ A.card := ih hk_le
      · have hc_succ : c (k + 1) = c k := by
          dsimp [c]
          rw [hc_split, Finset.filter_insert, ite_eq_right_iff.mpr (fun h ↦ absurd h hdvd)]
        have hinter_le : (A ∩ plane p (k + 1) x).card ≤ (A ∩ plane p k x).card :=
          Finset.card_le_card (Finset.inter_subset_inter_left hsub_plane)
        calc p ^ c (k + 1) * (A ∩ plane p (k + 1) x).card
            = p ^ c k * (A ∩ plane p (k + 1) x).card := by rw [hc_succ]
          _ ≤ p ^ c k * (A ∩ plane p k x).card := Nat.mul_le_mul_left _ hinter_le
          _ ≤ A.card := ih hk_le
  have hcn_le : c n ≤ c (n - α) + α := by
    have hsub : ((Finset.Icc 1 n).filter fun j ↦
          Polynomial.cyclotomic (p ^ j) ℤ ∣ setMaskPoly A) ⊆
        ((Finset.Icc 1 (n - α)).filter fun j ↦
          Polynomial.cyclotomic (p ^ j) ℤ ∣ setMaskPoly A) ∪ Finset.Ico (n - α + 1) (n + 1) := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      by_cases hle : j ≤ n - α
      · exact Or.inl ⟨⟨hj.1.1, hle⟩, hj.2⟩
      · exact Or.inr ⟨by lia, by lia⟩
    calc c n ≤ (((Finset.Icc 1 (n - α)).filter fun j ↦
            Polynomial.cyclotomic (p ^ j) ℤ ∣ setMaskPoly A) ∪
              Finset.Ico (n - α + 1) (n + 1)).card := Finset.card_le_card hsub
      _ ≤ c (n - α) + (Finset.Ico (n - α + 1) (n + 1)).card := Finset.card_union_le _ _
      _ = c (n - α) + α := by rw [Nat.card_Ico]; lia
  have hpow_le : p ^ A.card.factorization p ≤ p ^ (c (n - α) + α) := by
    rw [hbeta_eq]; exact Nat.pow_le_pow_right hp.pos hcn_le
  have hA_split : A.card = p ^ A.card.factorization p * (A.card / p ^ A.card.factorization p) :=
    (Nat.mul_div_cancel' (Nat.ordProj_dvd A.card p)).symm
  have hmul_ineq :
      p ^ A.card.factorization p * (A ∩ plane p (n - α) x).card ≤
        p ^ A.card.factorization p * (p ^ α * (A.card / p ^ A.card.factorization p)) := by
    calc p ^ A.card.factorization p * (A ∩ plane p (n - α) x).card
        ≤ p ^ (c (n - α) + α) * (A ∩ plane p (n - α) x).card := Nat.mul_le_mul_right _ hpow_le
      _ = p ^ α * (p ^ c (n - α) * (A ∩ plane p (n - α) x).card) := by rw [pow_add]; ring
      _ ≤ p ^ α * A.card := Nat.mul_le_mul_left _ (hstep (n - α) (Nat.sub_le n α))
      _ = p ^ A.card.factorization p * (p ^ α * (A.card / p ^ A.card.factorization p)) := by
          conv_lhs => rw [hA_split]
          ring
  exact Nat.le_of_mul_le_mul_left hmul_ineq (pow_pos hp.pos _)

end GridsAndPlanes

section DivisorSet

variable {M : ℕ}

/-- The scale-$N$ divisor set $\mathrm{Div}_N(A) = \{(\mathrm{val}(a - a'), N) : a, a' \in A\}$
of a subset $A \subseteq \mathbb{Z}/M\mathbb{Z}$. -/
def divSetAt (N : ℕ) (A : Finset (ZMod M)) : Finset ℕ :=
  (A ×ˢ A).image fun p ↦ Nat.gcd (p.1 - p.2).val N

theorem divSetAt_def (N : ℕ) (A : Finset (ZMod M)) :
    divSetAt N A = (A ×ˢ A).image fun p ↦ Nat.gcd (p.1 - p.2).val N :=
  rfl

/-- The full-period divisor set $\mathrm{Div}(A) = \mathrm{Div}_M(A)$ of
$A \subseteq \mathbb{Z}/M\mathbb{Z}$. -/
def divSet (A : Finset (ZMod M)) : Finset ℕ :=
  divSetAt M A

theorem divSet_def (A : Finset (ZMod M)) :
    divSet A = divSetAt M A :=
  rfl

@[simp, grind =]
theorem mem_divSetAt_iff {N : ℕ} {A : Finset (ZMod M)} {d : ℕ} :
    d ∈ divSetAt N A ↔ ∃ a ∈ A, ∃ a' ∈ A, Nat.gcd (a - a').val N = d := by
  simp only [divSetAt_def, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, a', ⟨ha, ha'⟩, hd⟩ ↦ ⟨a, ha, a', ha', hd⟩,
    fun ⟨a, ha, a', ha', hd⟩ ↦ ⟨a, a', ⟨ha, ha'⟩, hd⟩⟩

@[simp, grind =]
theorem mem_divSet_iff {A : Finset (ZMod M)} {d : ℕ} :
    d ∈ divSet A ↔ ∃ a ∈ A, ∃ a' ∈ A, Nat.gcd (a - a').val M = d :=
  mem_divSetAt_iff

@[simp, grind =]
theorem divSetAt_empty (N : ℕ) : divSetAt N (∅ : Finset (ZMod M)) = ∅ := by
  simp [divSetAt_def]

@[simp, grind =]
theorem divSet_empty : divSet (∅ : Finset (ZMod M)) = ∅ := by
  simp [divSet_def]

/-- When $N \mid M$, the greatest common divisor $(\mathrm{val}(a - a'), N)$ is symmetric in
$a, a' \in \mathbb{Z}/M\mathbb{Z}$. -/
theorem gcd_val_sub_comm [NeZero M] {N : ℕ} (hNM : N ∣ M) (a a' : ZMod M) :
    Nat.gcd (a - a').val N = Nat.gcd (a' - a).val N := by
  rw [show a' - a = -(a - a') from (neg_sub a a').symm]
  by_cases hz : a - a' = 0
  · simp [hz]
  · rw [ZMod.neg_val, ite_eq_right_iff.mpr (fun h ↦ absurd h hz)]
    have hle : (a - a').val ≤ M := (val_lt (a - a')).le
    refine Nat.dvd_antisymm ?_ ?_
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
      exact Nat.dvd_sub (dvd_trans (Nat.gcd_dvd_right _ _) hNM) (Nat.gcd_dvd_left _ _)
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
      have hsum : M - (a - a').val + (a - a').val = M := Nat.sub_add_cancel hle
      refine (Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp ?_
      rw [hsum]
      exact dvd_trans (Nat.gcd_dvd_right _ _) hNM

/-- If $A$ is nonempty, then $N \in \mathrm{Div}_N(A)$. -/
theorem self_mem_divSetAt_of_nonempty {N : ℕ} {A : Finset (ZMod M)} (hA : A.Nonempty) :
    N ∈ divSetAt N A := by
  obtain ⟨a, ha⟩ := hA
  exact mem_divSetAt_iff.mpr ⟨a, ha, a, ha, by simp⟩

/-- If $A$ is nonempty, then $M \in \mathrm{Div}(A)$. -/
theorem self_mem_divSet_of_nonempty {A : Finset (ZMod M)} (hA : A.Nonempty) :
    M ∈ divSet A :=
  self_mem_divSetAt_of_nonempty hA

/-- Every element of `divSetAt N A` divides $N$. -/
theorem dvd_of_mem_divSetAt {N d : ℕ} {A : Finset (ZMod M)} (hd : d ∈ divSetAt N A) :
    d ∣ N := by
  rcases mem_divSetAt_iff.mp hd with ⟨a, _, a', _, rfl⟩
  exact Nat.gcd_dvd_right _ _

@[simp, grind =]
theorem divSetAt_vadd (N : ℕ) (t : ZMod M) (A : Finset (ZMod M)) :
    divSetAt N (t +ᵥ A) = divSetAt N A := by
  ext d
  simp only [mem_divSetAt_iff, Finset.mem_vadd_finset]
  refine ⟨fun ⟨_, ⟨a, ha, rfl⟩, _, ⟨a', ha', rfl⟩, hd⟩ ↦ ⟨a, ha, a', ha', ?_⟩,
    fun ⟨a, ha, a', ha', hd⟩ ↦
      ⟨t + a, ⟨a, ha, rfl⟩, t + a', ⟨a', ha', rfl⟩, ?_⟩⟩
  · simpa [vadd_eq_add, add_sub_add_left_eq_sub] using hd
  · simpa [vadd_eq_add, add_sub_add_left_eq_sub] using hd

@[simp, grind =]
theorem divSet_vadd (t : ZMod M) (A : Finset (ZMod M)) :
    divSet (t +ᵥ A) = divSet A :=
  divSetAt_vadd M t A

/-- When $M \ne 0$, every element of `divSet A` belongs to `M.divisors`. -/
theorem divSet_subset_divisors [NeZero M] (A : Finset (ZMod M)) :
    divSet A ⊆ M.divisors :=
  fun _ hd ↦ Nat.mem_divisors.mpr ⟨dvd_of_mem_divSetAt hd, NeZero.ne M⟩

end DivisorSet

end ZMod
