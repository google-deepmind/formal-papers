module

public import PaperLib.Analysis.PotentialTheory.PairPotential.Basic
public import PaperLib.Analysis.Subadditive.PositiveFekete

import Mathlib.Analysis.PSeries

/-!
# Fisher–Ruelle Stability, Ground-State Subadditivity, and Thermodynamic Limits

This module develops Fisher–Ruelle thermodynamic stability, quadratic soft-core instability,
ground-state subadditivity, and Fekete per-particle ground-state limits for isotropic radial pair
potentials on Euclidean space $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`):

1. **Ruelle stability and cubic-lattice cell packing
   (`PaperLib.PotentialTheory.PairPotential.IsRuelleStable`)**: linear lower bounds
   $E_V(X) \ge -B |X|$ on finite point configurations, automatic stability in dimension $0$, the
   full $d$-dimensional cubic-lattice Fisher–Ruelle theorem
   `PaperLib.PotentialTheory.PairPotential.isRuelleStable_of_shortRange_power_core` for radial
   potentials with repulsive power core $c_1 r^{-p}$ and integrable attractive tail $-c_2 r^{-q}$
   ($0 < d < q < p$), and specializations to unit-normalized Mie potentials
   (`PaperLib.PotentialTheory.PairPotential.isRuelleStable_mie`) and Lennard–Jones $(12, 6)$
   (`PaperLib.PotentialTheory.PairPotential.isRuelleStable_lennardJones`,
   `PaperLib.PotentialTheory.PairPotential.isRuelleStable_lennardJones_three`).
2. **Catastrophic instability sharpness**: failure of Ruelle stability in dimensions $d \ge 1$ for
   negative constant potentials
   (`PaperLib.PotentialTheory.PairPotential.not_isRuelleStable_const_neg`) and soft-core Morse
   potentials with $0 < a < \ln 2$
   (`PaperLib.PotentialTheory.PairPotential.not_isRuelleStable_morse_of_lt_log_two`).
3. **Ground-state energy, optimal stability constant, and Fekete thermodynamic limit**: the
   $N$-particle ground-state energy `PaperLib.PotentialTheory.PairPotential.groundEnergy` and
   optimal stability constant `PaperLib.PotentialTheory.PairPotential.stabilityConst`, universal
   lower bounds, positive-index subadditivity
   `PaperLib.PotentialTheory.PairPotential.posSubadditive_groundEnergy` under distant
   nonpositivity, Fekete convergence
   `PaperLib.PotentialTheory.PairPotential.tendsto_neg_groundEnergy_div`, and three-dimensional
   Lennard–Jones specializations including the regular-octahedron bound
   `PaperLib.PotentialTheory.PairPotential.stabilityConst_lennardJones_three_ge`
   ($C_{\mathrm{stab}}(3, V_{\mathrm{LJ}}) \ge \frac{211867}{100000}$).

## Main definitions

* `PaperLib.PotentialTheory.PairPotential.IsRuelleStable`: Ruelle thermodynamic stability predicate
  $E_V(X) \ge -B|X|$ for finite configurations $X \subset \mathbb{R}^d$.
* `PaperLib.PotentialTheory.PairPotential.groundEnergy`: $N$-particle ground-state infimum energy
  $E_V^*(N)$ over configurations of cardinality $N$ in $\mathbb{R}^d$.
* `PaperLib.PotentialTheory.PairPotential.stabilityConst`: optimal Ruelle stability constant
  $C_{\mathrm{stab}}(d, V) = \sup_{N \ge 1} \frac{-E_V^*(N)}{N}$.

## Main results

* `PaperLib.PotentialTheory.PairPotential.isRuelleStable_zero_dim`,
  `PaperLib.PotentialTheory.PairPotential.isRuelleStable_of_shortRange_power_core`,
  `PaperLib.PotentialTheory.PairPotential.isRuelleStable_mie`,
  `PaperLib.PotentialTheory.PairPotential.isRuelleStable_lennardJones`,
  `PaperLib.PotentialTheory.PairPotential.isRuelleStable_lennardJones_three`: Fisher–Ruelle
  stability theorems for repulsive-core power-tail potentials, Mie potentials, and Lennard–Jones.
* `PaperLib.PotentialTheory.PairPotential.not_isRuelleStable_const_neg`,
  `PaperLib.PotentialTheory.PairPotential.not_isRuelleStable_morse_of_lt_log_two`: soft-core
  catastrophic quadratic instability theorems.
* `PaperLib.PotentialTheory.PairPotential.neg_stabilityConst_mul_card_le_clusterEnergy`,
  `PaperLib.PotentialTheory.PairPotential.posSubadditive_groundEnergy`,
  `PaperLib.PotentialTheory.PairPotential.tendsto_neg_groundEnergy_div`: universal optimal
  stability inequality, positive-index subadditivity, and Fekete thermodynamic limit.
* `PaperLib.PotentialTheory.PairPotential.groundEnergy_lennardJones_three_nonpos`,
  `PaperLib.PotentialTheory.PairPotential.tendsto_neg_groundEnergy_lennardJones_three`,
  `PaperLib.PotentialTheory.PairPotential.stabilityConst_lennardJones_three_ge`: three-dimensional
  Lennard–Jones ground-state limit and six-atom regular octahedron lower bound.

## References

* M. E. Fisher and D. Ruelle, *The Stability of Many-Particle Systems*,
  J. Math. Phys. 7 (1966), 260–270, `doi:10.1063/1.1704928`.
* M. E. Fisher, *The free energy of a macroscopic system*,
  Arch. Ration. Mech. Anal. 17 (1964), 377–410, `doi:10.1007/bf00250473`.
* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., Graduate Studies in Mathematics 14,
  American Mathematical Society, 2001, `doi:10.1090/gsm/014`.
* D. H. Armitage and S. J. Gardiner, *Classical Potential Theory*,
  Springer Monographs in Mathematics, Springer, 2001, `doi:10.1007/978-1-4471-0233-5`.
-/

public section

open Filter Set
open scoped BigOperators Topology

namespace PaperLib.PotentialTheory.PairPotential

open _root_.PotentialTheory.PairPotential

/-! ### 1. Cubic-lattice geometry and Fisher–Ruelle stability -/

section RuelleStability

/-- A radial pair potential `V : ℝ → ℝ` is *Ruelle-stable* in dimension `d` if there exists a
constant `B ≥ 0` such that `-B * |X| ≤ clusterEnergy V X` for every finite configuration
`X ⊂ ℝ^d`. -/
@[expose] def IsRuelleStable (d : ℕ) (V : ℝ → ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
    -B * (X.card : ℝ) ≤ clusterEnergy V X

/-- Unfolding equality for `PaperLib.PotentialTheory.PairPotential.IsRuelleStable`. -/
theorem isRuelleStable_def (d : ℕ) (V : ℝ → ℝ) :
    IsRuelleStable d V = (∃ B : ℝ, 0 ≤ B ∧ ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
      -B * (X.card : ℝ) ≤ clusterEnergy V X) :=
  rfl

/-- Unfolding equivalence for `PaperLib.PotentialTheory.PairPotential.IsRuelleStable`. -/
theorem isRuelleStable_iff {d : ℕ} {V : ℝ → ℝ} :
    IsRuelleStable d V ↔ ∃ B : ℝ, 0 ≤ B ∧ ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
      -B * (X.card : ℝ) ≤ clusterEnergy V X :=
  Iff.rfl

/-- Every radial pair potential is Ruelle-stable on zero-dimensional Euclidean space `ℝ^0`, where
every finite configuration has empty off-diagonal and zero cluster energy. -/
theorem isRuelleStable_zero_dim (V : ℝ → ℝ) : IsRuelleStable 0 V := by
  refine ⟨0, le_refl 0, fun X ↦ ?_⟩
  have hoff : X.offDiag = ∅ := by
    ext ⟨x, y⟩
    simp [Subsingleton.elim x y]
  have h2 := two_mul_clusterEnergy_eq_offDiag V X
  rw [hoff, Finset.sum_empty] at h2
  linarith

private lemma abs_sub_coord_le_dist {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x i - y i| ≤ dist x y := by
  rw [← sq_le_sq₀ (abs_nonneg _) dist_nonneg, EuclideanSpace.dist_sq_eq]
  simpa only [Real.dist_eq] using
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (dist (x j) (y j))) (Finset.mem_univ i)

private lemma dist_le_sqrt_mul_of_abs_sub_le {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} {a : ℝ}
    (ha : 0 ≤ a) (h : ∀ i : Fin d, |x i - y i| ≤ a) :
    dist x y ≤ Real.sqrt d * a := by
  have hrhs : 0 ≤ Real.sqrt d * a := by positivity
  rw [← sq_le_sq₀ dist_nonneg hrhs, EuclideanSpace.dist_sq_eq, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg d)]
  calc
    ∑ i : Fin d, dist (x i) (y i) ^ 2 ≤ ∑ _i : Fin d, a ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by
        rw [Real.dist_eq]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = (d : ℝ) * a ^ 2 := by simp

private def latticeInfNorm {d : ℕ} (u : Fin d → ℤ) : ℕ :=
  Finset.univ.sup fun i ↦ (u i).natAbs

private lemma latticeInfNorm_eq_zero {d : ℕ} {u : Fin d → ℤ} :
    latticeInfNorm u = 0 ↔ u = 0 := by
  rw [latticeInfNorm, ← Nat.bot_eq_zero, Finset.sup_eq_bot_iff]
  simp only [Finset.mem_univ, forall_true_left, Nat.bot_eq_zero, Int.natAbs_eq_zero,
    funext_iff, Pi.zero_apply]

private lemma latticeInfNorm_neg {d : ℕ} (u : Fin d → ℤ) :
    latticeInfNorm (-u) = latticeInfNorm u := by
  simp only [latticeInfNorm, Pi.neg_apply, Int.natAbs_neg]

private lemma latticeInfNorm_sub_comm {d : ℕ} (z w : Fin d → ℤ) :
    latticeInfNorm (z - w) = latticeInfNorm (w - z) := by
  rw [← latticeInfNorm_neg (w - z), neg_sub]

private lemma exists_natAbs_eq_latticeInfNorm {d : ℕ} {u : Fin d → ℤ}
    (hu : 1 ≤ latticeInfNorm u) : ∃ i : Fin d, (u i).natAbs = latticeInfNorm u := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.ne_empty_iff_nonempty.mp fun he ↦ by simp [latticeInfNorm, he] at hu
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun i : Fin d ↦ (u i).natAbs)
  exact ⟨i, hi.symm⟩

private noncomputable def cellMap {d : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ :=
  fun i ↦ ⌊x i / a⌋

private lemma cellMap_coord_bounds {d : ℕ} {a : ℝ} (ha : 0 < a)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (cellMap a x i : ℝ) * a ≤ x i ∧ x i < ((cellMap a x i : ℝ) + 1) * a := by
  constructor
  · exact (le_div_iff₀ ha).mp (Int.floor_le (x i / a))
  · exact (div_lt_iff₀ ha).mp (Int.lt_floor_add_one (x i / a))

private lemma dist_le_of_cellMap_eq {d : ℕ} {a : ℝ} (ha : 0 < a)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : cellMap a x = cellMap a y) :
    dist x y ≤ Real.sqrt d * a := by
  refine dist_le_sqrt_mul_of_abs_sub_le ha.le fun i ↦ ?_
  have hx := cellMap_coord_bounds ha x i
  have hy := cellMap_coord_bounds ha y i
  have hcell : (cellMap a y i : ℝ) = (cellMap a x i : ℝ) := by rw [hxy]
  rw [hcell] at hy
  rw [abs_sub_le_iff]
  constructor <;> nlinarith

private lemma mul_le_dist_of_latticeInfNorm_ge_two {d : ℕ} {a : ℝ} (ha : 0 < a)
    {x y : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (hk : k = latticeInfNorm (cellMap a x - cellMap a y)) (hk2 : 2 ≤ k) :
    ((k - 1 : ℕ) : ℝ) * a ≤ dist x y := by
  have hu1 : 1 ≤ latticeInfNorm (cellMap a x - cellMap a y) := by omega
  obtain ⟨i, hi⟩ := exists_natAbs_eq_latticeInfNorm hu1
  rw [← hk] at hi
  have hx := cellMap_coord_bounds ha x i
  have hy := cellMap_coord_bounds ha y i
  have hcast_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have habs_int : cellMap a x i - cellMap a y i = (k : ℤ) ∨
      cellMap a x i - cellMap a y i = -(k : ℤ) :=
    Int.natAbs_eq_iff.mp hi
  have hcoord : ((k - 1 : ℕ) : ℝ) * a ≤ |x i - y i| := by
    rw [hcast_sub]
    rcases habs_int with hpos | hneg
    · have hreal : (cellMap a x i : ℝ) - (cellMap a y i : ℝ) = (k : ℝ) := by
        exact_mod_cast hpos
      have hdiff : ((k : ℝ) - 1) * a ≤ x i - y i := by nlinarith
      exact hdiff.trans (le_abs_self _)
    · have hreal : (cellMap a x i : ℝ) - (cellMap a y i : ℝ) = -(k : ℝ) := by
        exact_mod_cast hneg
      have hdiff : ((k : ℝ) - 1) * a ≤ y i - x i := by nlinarith
      exact hdiff.trans ((le_abs_self (y i - x i)).trans_eq (abs_sub_comm (y i) (x i)))
  exact hcoord.trans (abs_sub_coord_le_dist x y i)

private def latticeBall (d m : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(m : ℤ)) (m : ℤ)

private lemma mem_latticeBall {d m : ℕ} {u : Fin d → ℤ} :
    u ∈ latticeBall d m ↔ latticeInfNorm u ≤ m := by
  simp only [latticeBall, Fintype.mem_piFinset, Finset.mem_Icc, latticeInfNorm,
    Finset.sup_le_iff, Finset.mem_univ, forall_true_left]
  exact forall_congr' fun _ ↦ ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩

private lemma card_latticeBall (d m : ℕ) : (latticeBall d m).card = (2 * m + 1) ^ d := by
  rw [latticeBall, Fintype.card_piFinset]
  have hcard : (Finset.Icc (-(m : ℤ)) (m : ℤ)).card = 2 * m + 1 := by
    rw [Int.card_Icc]
    omega
  simp [hcard]

private def latticeShell (d k : ℕ) : Finset (Fin d → ℤ) :=
  latticeBall d k \ latticeBall d (k - 1)

private lemma mem_latticeShell {d k : ℕ} (hk : 1 ≤ k) {u : Fin d → ℤ} :
    u ∈ latticeShell d k ↔ latticeInfNorm u = k := by
  rw [latticeShell, Finset.mem_sdiff, mem_latticeBall, mem_latticeBall]
  omega

private lemma pow_diff_two_le (d : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    (B + 2) ^ d - B ^ d ≤ 2 * (d : ℝ) * (B + 2) ^ (d - 1) := by
  induction d with
  | zero => simp
  | succ m ih =>
    rcases m with _ | n
    · simp
    · have hA_pos : 0 ≤ B + 2 := by linarith
      have hpow_le : B ^ (n + 1) ≤ (B + 2) ^ (n + 1) :=
        pow_le_pow_left₀ hB (by linarith) (n + 1)
      have hid : (B + 2) ^ (n + 2) - B ^ (n + 2) =
          2 * (B + 2) ^ (n + 1) + B * ((B + 2) ^ (n + 1) - B ^ (n + 1)) := by ring
      have hstep : B * ((B + 2) ^ (n + 1) - B ^ (n + 1)) ≤
          (B + 2) * (2 * ((n + 1 : ℕ) : ℝ) * (B + 2) ^ n) := by
        calc
          B * ((B + 2) ^ (n + 1) - B ^ (n + 1)) ≤
              (B + 2) * ((B + 2) ^ (n + 1) - B ^ (n + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hpow_le)
          _ ≤ (B + 2) * (2 * ((n + 1 : ℕ) : ℝ) * (B + 2) ^ n) :=
            mul_le_mul_of_nonneg_left ih hA_pos
      have hrhs : 2 * (B + 2) ^ (n + 1) + (B + 2) * (2 * ((n + 1 : ℕ) : ℝ) * (B + 2) ^ n) =
          2 * ((n + 2 : ℕ) : ℝ) * (B + 2) ^ (n + 1) := by
        push_cast
        ring
      simp only [Nat.add_sub_cancel]
      linarith

private lemma card_latticeShell_le (d : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ((latticeShell d (n + 1)).card : ℝ) ≤
      (2 * (d : ℝ) * (5 : ℝ) ^ (d - 1)) * (n : ℝ) ^ (d - 1) := by
  have hsub : latticeBall d n ⊆ latticeBall d (n + 1) := fun u hu ↦ by
    rw [mem_latticeBall] at hu ⊢
    omega
  have hcard_nat : (latticeShell d (n + 1)).card =
      (2 * (n + 1) + 1) ^ d - (2 * n + 1) ^ d := by
    rw [latticeShell, Nat.add_sub_cancel, Finset.card_sdiff_of_subset hsub, card_latticeBall,
      card_latticeBall]
  have hle_pow : (2 * n + 1) ^ d ≤ (2 * (n + 1) + 1) ^ d :=
    Nat.pow_le_pow_left (by omega) d
  have hcast : ((latticeShell d (n + 1)).card : ℝ) =
      ((2 * n + 1 : ℝ) + 2) ^ d - (2 * n + 1 : ℝ) ^ d := by
    rw [hcard_nat, Nat.cast_sub hle_pow]
    push_cast
    ring_nf
  have hdiff := pow_diff_two_le d (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) + 1)
  have hbase : (2 * (n : ℝ) + 1) + 2 ≤ 5 * (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have hpow5 : ((2 * (n : ℝ) + 1) + 2) ^ (d - 1) ≤ (5 : ℝ) ^ (d - 1) * (n : ℝ) ^ (d - 1) := by
    calc
      ((2 * (n : ℝ) + 1) + 2) ^ (d - 1) ≤ (5 * (n : ℝ)) ^ (d - 1) :=
        pow_le_pow_left₀ (by positivity) hbase (d - 1)
      _ = (5 : ℝ) ^ (d - 1) * (n : ℝ) ^ (d - 1) := mul_pow 5 (n : ℝ) (d - 1)
  rw [hcast]
  calc
    ((2 * (n : ℝ) + 1) + 2) ^ d - (2 * (n : ℝ) + 1) ^ d ≤
        2 * (d : ℝ) * ((2 * (n : ℝ) + 1) + 2) ^ (d - 1) := hdiff
    _ ≤ 2 * (d : ℝ) * ((5 : ℝ) ^ (d - 1) * (n : ℝ) ^ (d - 1)) :=
        mul_le_mul_of_nonneg_left hpow5 (by positivity)
    _ = (2 * (d : ℝ) * (5 : ℝ) ^ (d - 1)) * (n : ℝ) ^ (d - 1) := by ring

private lemma exists_shell_tail_bound {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hdq : (d : ℝ) < q) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ U : Finset (Fin d → ℤ),
      (∑ u ∈ U.filter (fun u ↦ 2 ≤ latticeInfNorm u),
        ((latticeInfNorm u - 1 : ℕ) : ℝ) ^ (-q)) ≤ S := by
  let α : ℝ := ((d - 1 : ℕ) : ℝ) - q
  have hα : α < -1 := by
    have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub hd, Nat.cast_one]
    dsimp only [α]
    linarith
  have hsum : Summable (fun n : ℕ ↦ (n : ℝ) ^ α) := Real.summable_nat_rpow.mpr hα
  let C_d : ℝ := 2 * (d : ℝ) * (5 : ℝ) ^ (d - 1)
  have hC_nonneg : 0 ≤ C_d := by positivity
  have htsum_nonneg : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ α :=
    tsum_nonneg fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) α
  refine ⟨C_d * ∑' n : ℕ, (n : ℝ) ^ α, mul_nonneg hC_nonneg htsum_nonneg, fun U ↦ ?_⟩
  let U₂ := U.filter fun u ↦ 2 ≤ latticeInfNorm u
  let K : ℕ := U₂.sup latticeInfNorm
  have hpart : U₂ = (Finset.Icc 1 K).biUnion
      (fun n ↦ U₂.filter fun u ↦ latticeInfNorm u = n + 1) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · intro hu
      have hu2 : 2 ≤ latticeInfNorm u := (Finset.mem_filter.mp hu).2
      have huK : latticeInfNorm u ≤ K := Finset.le_sup hu
      exact ⟨latticeInfNorm u - 1, ⟨by omega, by omega⟩, hu, by omega⟩
    · rintro ⟨_, -, hu, _⟩
      exact hu
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 K : Set ℕ)
      (fun n ↦ U₂.filter fun u ↦ latticeInfNorm u = n + 1) := by
    intro n₁ _ n₂ _ hn
    rw [Function.onFun, Finset.disjoint_left]
    intro u h₁ h₂
    have e₁ := (Finset.mem_filter.mp h₁).2
    have e₂ := (Finset.mem_filter.mp h₂).2
    omega
  rw [show U.filter (fun u ↦ 2 ≤ latticeInfNorm u) = U₂ from rfl, hpart, Finset.sum_biUnion hdisj]
  have hterm : ∀ n ∈ Finset.Icc 1 K,
      (∑ u ∈ U₂.filter (fun u ↦ latticeInfNorm u = n + 1),
        ((latticeInfNorm u - 1 : ℕ) : ℝ) ^ (-q)) ≤ C_d * (n : ℝ) ^ α := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hsub_shell : U₂.filter (fun u ↦ latticeInfNorm u = n + 1) ⊆ latticeShell d (n + 1) := by
      intro u hu
      rw [mem_latticeShell (by omega)]
      exact (Finset.mem_filter.mp hu).2
    have hcard_le : ((U₂.filter (fun u ↦ latticeInfNorm u = n + 1)).card : ℝ) ≤
        ((latticeShell d (n + 1)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub_shell)
    have hconst : ∑ u ∈ U₂.filter (fun u ↦ latticeInfNorm u = n + 1),
        ((latticeInfNorm u - 1 : ℕ) : ℝ) ^ (-q) =
        ((U₂.filter (fun u ↦ latticeInfNorm u = n + 1)).card : ℝ) * (n : ℝ) ^ (-q) := by
      have hcongr : ∀ u ∈ U₂.filter (fun u ↦ latticeInfNorm u = n + 1),
          ((latticeInfNorm u - 1 : ℕ) : ℝ) ^ (-q) = (n : ℝ) ^ (-q) := by
        intro u hu
        rw [(Finset.mem_filter.mp hu).2, Nat.add_sub_cancel]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    calc
      ((U₂.filter (fun u ↦ latticeInfNorm u = n + 1)).card : ℝ) * (n : ℝ) ^ (-q) ≤
          (C_d * (n : ℝ) ^ (d - 1)) * (n : ℝ) ^ (-q) :=
        mul_le_mul_of_nonneg_right (hcard_le.trans (card_latticeShell_le d hn1))
          (Real.rpow_nonneg hn_pos.le (-q))
      _ = C_d * ((n : ℝ) ^ ((d - 1 : ℕ) : ℝ) * (n : ℝ) ^ (-q)) := by
        rw [Real.rpow_natCast]
        ring
      _ = C_d * (n : ℝ) ^ α := by
        rw [← Real.rpow_add hn_pos]
        rfl
  calc
    (∑ n ∈ Finset.Icc 1 K, ∑ u ∈ U₂.filter (fun u ↦ latticeInfNorm u = n + 1),
        ((latticeInfNorm u - 1 : ℕ) : ℝ) ^ (-q)) ≤
        ∑ n ∈ Finset.Icc 1 K, C_d * (n : ℝ) ^ α := Finset.sum_le_sum hterm
    _ = C_d * ∑ n ∈ Finset.Icc 1 K, (n : ℝ) ^ α := (Finset.mul_sum _ _ _).symm
    _ ≤ C_d * ∑' n : ℕ, (n : ℝ) ^ α :=
        mul_le_mul_of_nonneg_left
          (hsum.sum_le_tsum (Finset.Icc 1 K) fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg n) α)
          hC_nonneg

private noncomputable def cellSlice {d : ℕ} (a : ℝ) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (z : Fin d → ℤ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  X.filter fun x ↦ cellMap a x = z

private lemma two_mul_clusterEnergy_cellSlice_partition {d : ℕ} (V : ℝ → ℝ) (a : ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) :
    2 * clusterEnergy V X =
      (∑ z ∈ X.image (cellMap a), 2 * clusterEnergy V (cellSlice a X z)) +
        ∑ z ∈ X.image (cellMap a), ∑ w ∈ (X.image (cellMap a)).erase z,
          ∑ x ∈ cellSlice a X z, ∑ y ∈ cellSlice a X w, V (dist x y) := by
  let Z := X.image (cellMap a)
  rw [two_mul_clusterEnergy_eq_offDiag]
  have hoff_part : X.offDiag =
      (Z.biUnion fun z ↦ (cellSlice a X z).offDiag) ∪
        Z.biUnion fun z ↦ (Z.erase z).biUnion fun w ↦ cellSlice a X z ×ˢ cellSlice a X w := by
    ext ⟨x, y⟩
    simp only [Finset.mem_offDiag, Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase,
      Finset.mem_product, cellSlice, Finset.mem_filter, Z, Finset.mem_image]
    constructor
    · rintro ⟨hx, hy, hxy⟩
      by_cases hczw : cellMap a x = cellMap a y
      · exact Or.inl ⟨cellMap a x, ⟨x, hx, rfl⟩, ⟨hx, rfl⟩, ⟨hy, hczw.symm⟩, hxy⟩
      · exact Or.inr ⟨cellMap a x, ⟨x, hx, rfl⟩, cellMap a y,
          ⟨Ne.symm hczw, ⟨y, hy, rfl⟩⟩, ⟨hx, rfl⟩, ⟨hy, rfl⟩⟩
    · rintro (⟨z, -, ⟨hx, _⟩, ⟨hy, _⟩, hxy⟩ | ⟨z, -, w, ⟨hwz, -⟩, ⟨hx, hxz⟩, ⟨hy, hyw⟩⟩)
      · exact ⟨hx, hy, hxy⟩
      · refine ⟨hx, hy, fun h ↦ hwz ?_⟩
        rw [← hyw, ← h, hxz]
  have hdisj_union : Disjoint
      (Z.biUnion fun z ↦ (cellSlice a X z).offDiag)
      (Z.biUnion fun z ↦ (Z.erase z).biUnion fun w ↦ cellSlice a X z ×ˢ cellSlice a X w) := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_erase, Finset.mem_product,
      cellSlice, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨z, -, ⟨_, hxz⟩, ⟨_, hyz⟩, -⟩
    rcases h2 with ⟨z', -, w', ⟨hwz', -⟩, ⟨_, hxz'⟩, ⟨_, hyw'⟩⟩
    exact hwz' (hyw'.symm.trans (hyz.trans (hxz.symm.trans hxz')))
  have hdisj_diag : Set.PairwiseDisjoint (Z : Set (Fin d → ℤ))
      (fun z ↦ (cellSlice a X z).offDiag) := by
    intro z₁ _ z₂ _ hz₁₂
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨x, _⟩ h₁ h₂
    have hx₁ := (Finset.mem_filter.mp (Finset.mem_offDiag.mp h₁).1).2
    have hx₂ := (Finset.mem_filter.mp (Finset.mem_offDiag.mp h₂).1).2
    exact hz₁₂ (hx₁.symm.trans hx₂)
  have hdisj_outer : Set.PairwiseDisjoint (Z : Set (Fin d → ℤ))
      (fun z ↦ (Z.erase z).biUnion fun w ↦ cellSlice a X z ×ˢ cellSlice a X w) := by
    intro z₁ _ z₂ _ hz₁₂
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨x, _⟩ h₁ h₂
    simp only [Finset.mem_biUnion, Finset.mem_product, cellSlice, Finset.mem_filter] at h₁ h₂
    rcases h₁ with ⟨_, -, ⟨_, hx₁⟩, -⟩
    rcases h₂ with ⟨_, -, ⟨_, hx₂⟩, -⟩
    exact hz₁₂ (hx₁.symm.trans hx₂)
  rw [hoff_part, Finset.sum_union hdisj_union, Finset.sum_biUnion hdisj_diag,
    Finset.sum_biUnion hdisj_outer]
  congr 1
  · exact Finset.sum_congr rfl fun z _ ↦ (two_mul_clusterEnergy_eq_offDiag V (cellSlice a X z)).symm
  · refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hdisj_inner : Set.PairwiseDisjoint (Z.erase z : Set (Fin d → ℤ))
        (fun w ↦ cellSlice a X z ×ˢ cellSlice a X w) := by
      intro w₁ _ w₂ _ hw₁₂
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨_, y⟩ h₁ h₂
      have hy₁ := (Finset.mem_filter.mp (Finset.mem_product.mp h₁).2).2
      have hy₂ := (Finset.mem_filter.mp (Finset.mem_product.mp h₂).2).2
      exact hw₁₂ (hy₁.symm.trans hy₂)
    rw [Finset.sum_biUnion hdisj_inner]
    exact Finset.sum_congr rfl fun w _ ↦
      Finset.sum_product (cellSlice a X z) (cellSlice a X w) (fun p ↦ V (dist p.1 p.2))

private noncomputable def cellWeight {d : ℕ} (M₀ c₂ a q : ℝ) (u : Fin d → ℤ) : ℝ :=
  if latticeInfNorm u = 0 then 0
  else if latticeInfNorm u = 1 then M₀
  else c₂ * a ^ (-q) * ((latticeInfNorm u - 1 : ℕ) : ℝ) ^ (-q)

private lemma cellWeight_nonneg {d : ℕ} {M₀ c₂ a q : ℝ} (hM₀ : 0 ≤ M₀) (hc₂ : 0 ≤ c₂)
    (ha : 0 < a) (u : Fin d → ℤ) : 0 ≤ cellWeight M₀ c₂ a q u := by
  dsimp only [cellWeight]
  split_ifs
  · exact le_refl 0
  · exact hM₀
  · exact mul_nonneg (mul_nonneg hc₂ (Real.rpow_nonneg ha.le (-q)))
      (Real.rpow_nonneg (Nat.cast_nonneg _) (-q))

private lemma sum_cellWeight_le {d : ℕ} {M₀ c₂ a q S : ℝ} (hM₀ : 0 ≤ M₀) (hc₂ : 0 ≤ c₂)
    (ha_pos : 0 < a) (ha_le_one : a ≤ 1) (hq0 : 0 < q)
    (hS_bound : ∀ U : Finset (Fin d → ℤ),
      (∑ u ∈ U.filter (fun u ↦ 2 ≤ latticeInfNorm u),
        ((latticeInfNorm u - 1 : ℕ) : ℝ) ^ (-q)) ≤ S)
    (Z : Finset (Fin d → ℤ)) (z : Fin d → ℤ) :
    ∑ w ∈ Z, cellWeight M₀ c₂ a q (w - z) ≤
      (((3 ^ d : ℕ) : ℝ) * M₀ + c₂ * S) * a ^ (-q) := by
  let U : Finset (Fin d → ℤ) := Z.image fun w ↦ w - z
  have hinj : ∀ w₁ ∈ Z, ∀ w₂ ∈ Z, w₁ - z = w₂ - z → w₁ = w₂ := fun _ _ _ _ h ↦
    sub_left_inj.mp h
  rw [← Finset.sum_image hinj,
    ← Finset.sum_filter_add_sum_filter_not U (fun u ↦ latticeInfNorm u ≤ 1)]
  have hnear : ∑ u ∈ U.filter (fun u ↦ latticeInfNorm u ≤ 1), cellWeight M₀ c₂ a q u ≤
      ((3 ^ d : ℕ) : ℝ) * M₀ := by
    have hsub1 : U.filter (fun u ↦ latticeInfNorm u ≤ 1) ⊆ latticeBall d 1 := fun u hu ↦
      mem_latticeBall.mpr (Finset.mem_filter.mp hu).2
    have hW_le : ∀ u ∈ U.filter (fun u ↦ latticeInfNorm u ≤ 1), cellWeight M₀ c₂ a q u ≤ M₀ := by
      intro u hu
      have hu1 : latticeInfNorm u ≤ 1 := (Finset.mem_filter.mp hu).2
      dsimp only [cellWeight]
      split_ifs with h0 h1
      · exact hM₀
      · exact le_refl M₀
      · exact absurd (by omega : latticeInfNorm u = 1) h1
    calc
      ∑ u ∈ U.filter (fun u ↦ latticeInfNorm u ≤ 1), cellWeight M₀ c₂ a q u ≤
          ∑ _u ∈ U.filter (fun u ↦ latticeInfNorm u ≤ 1), M₀ := Finset.sum_le_sum hW_le
      _ = ((U.filter (fun u ↦ latticeInfNorm u ≤ 1)).card : ℝ) * M₀ := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((latticeBall d 1).card : ℝ) * M₀ :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub1)) hM₀
      _ = ((3 ^ d : ℕ) : ℝ) * M₀ := by rw [card_latticeBall]
  have hfar : ∑ u ∈ U.filter (fun u ↦ ¬ latticeInfNorm u ≤ 1), cellWeight M₀ c₂ a q u ≤
      c₂ * S * a ^ (-q) := by
    have hfilt_eq : U.filter (fun u ↦ ¬ latticeInfNorm u ≤ 1) =
        U.filter (fun u ↦ 2 ≤ latticeInfNorm u) := by
      ext u
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hu, _h⟩ ↦ ⟨hu, by omega⟩, fun ⟨hu, _h⟩ ↦ ⟨hu, by omega⟩⟩
    rw [hfilt_eq]
    have hW_far : ∀ u ∈ U.filter (fun u ↦ 2 ≤ latticeInfNorm u),
        cellWeight M₀ c₂ a q u =
          c₂ * a ^ (-q) * ((latticeInfNorm u - 1 : ℕ) : ℝ) ^ (-q) := by
      intro u hu
      have hu2 : 2 ≤ latticeInfNorm u := (Finset.mem_filter.mp hu).2
      have h0 : latticeInfNorm u ≠ 0 := by omega
      have h1 : latticeInfNorm u ≠ 1 := by omega
      simp [cellWeight, h0, h1]
    rw [Finset.sum_congr rfl hW_far, ← Finset.mul_sum]
    calc
      (c₂ * a ^ (-q)) * ∑ u ∈ U.filter (fun u ↦ 2 ≤ latticeInfNorm u),
          ((latticeInfNorm u - 1 : ℕ) : ℝ) ^ (-q) ≤ (c₂ * a ^ (-q)) * S :=
        mul_le_mul_of_nonneg_left (hS_bound U)
          (mul_nonneg hc₂ (Real.rpow_nonneg ha_pos.le (-q)))
      _ = c₂ * S * a ^ (-q) := by ring
  have hone_le_aq : 1 ≤ a ^ (-q) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ha_pos ha_le_one (by linarith)
  have hM_scale : ((3 ^ d : ℕ) : ℝ) * M₀ ≤ ((3 ^ d : ℕ) : ℝ) * M₀ * a ^ (-q) :=
    le_mul_of_one_le_right (by positivity) hone_le_aq
  linarith

private lemma interCell_sum_ge {d : ℕ} {V : ℝ → ℝ} {q c₂ M₀ a : ℝ}
    (hq0 : 0 < q) (hc₂ : 0 ≤ c₂) (hM₀ : 0 ≤ M₀) (ha_pos : 0 < a)
    (hV_lb : ∀ r, 0 < r → -M₀ ≤ V r) (hV_tail : ∀ r, 0 < r → -c₂ * r ^ (-q) ≤ V r)
    (X : Finset (EuclideanSpace ℝ (Fin d))) {z w : Fin d → ℤ} (hzw : z ≠ w) :
    -(cellWeight M₀ c₂ a q (w - z) *
        ((((cellSlice a X z).card : ℝ) ^ 2 + ((cellSlice a X w).card : ℝ) ^ 2) / 2)) ≤
      ∑ x ∈ cellSlice a X z, ∑ y ∈ cellSlice a X w, V (dist x y) := by
  have hnorm_ne : latticeInfNorm (w - z) ≠ 0 := fun h0 ↦
    hzw (sub_eq_zero.mp (latticeInfNorm_eq_zero.mp h0)).symm
  have hpoint : ∀ x ∈ cellSlice a X z, ∀ y ∈ cellSlice a X w,
      -cellWeight M₀ c₂ a q (w - z) ≤ V (dist x y) := by
    intro x hx y hy
    have hxy_ne : x ≠ y := fun h ↦ by
      have hz_eq := (Finset.mem_filter.mp hx).2
      have hw_eq := (Finset.mem_filter.mp hy).2
      exact hzw (hz_eq.symm.trans (h ▸ hw_eq))
    have hdist_pos : 0 < dist x y := dist_pos.mpr hxy_ne
    by_cases h1 : latticeInfNorm (w - z) = 1
    · have hW1 : cellWeight M₀ c₂ a q (w - z) = M₀ := by simp [cellWeight, h1]
      rw [hW1]
      exact hV_lb (dist x y) hdist_pos
    · have hk2 : 2 ≤ latticeInfNorm (w - z) := by omega
      have hW2 : cellWeight M₀ c₂ a q (w - z) =
          c₂ * a ^ (-q) * ((latticeInfNorm (w - z) - 1 : ℕ) : ℝ) ^ (-q) := by
        simp [cellWeight, hnorm_ne, h1]
      rw [hW2]
      have hcell_sub : cellMap a y - cellMap a x = w - z := by
        rw [(Finset.mem_filter.mp hy).2, (Finset.mem_filter.mp hx).2]
      have hdist_ge : ((latticeInfNorm (w - z) - 1 : ℕ) : ℝ) * a ≤ dist y x :=
        mul_le_dist_of_latticeInfNorm_ge_two ha_pos
          (congrArg latticeInfNorm hcell_sub.symm) hk2
      rw [dist_comm] at hdist_ge
      have hk1_pos : (0 : ℝ) < ((latticeInfNorm (w - z) - 1 : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (by omega)
      have hrpow_anti : (dist x y) ^ (-q) ≤
          (((latticeInfNorm (w - z) - 1 : ℕ) : ℝ) * a) ^ (-q) := by
        rw [Real.rpow_neg hdist_pos.le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) q)
          (Real.rpow_le_rpow (by positivity) hdist_ge hq0.le)
      have hmul_rpow : (((latticeInfNorm (w - z) - 1 : ℕ) : ℝ) * a) ^ (-q) =
          a ^ (-q) * ((latticeInfNorm (w - z) - 1 : ℕ) : ℝ) ^ (-q) := by
        rw [Real.mul_rpow hk1_pos.le ha_pos.le, mul_comm]
      have htail := hV_tail (dist x y) hdist_pos
      have hc2_bound : c₂ * (dist x y) ^ (-q) ≤
          c₂ * (a ^ (-q) * ((latticeInfNorm (w - z) - 1 : ℕ) : ℝ) ^ (-q)) :=
        mul_le_mul_of_nonneg_left (hrpow_anti.trans_eq hmul_rpow) hc₂
      linarith
  let mz : ℝ := ((cellSlice a X z).card : ℝ)
  let mw : ℝ := ((cellSlice a X w).card : ℝ)
  have hsum_xy : -(cellWeight M₀ c₂ a q (w - z) * (mz * mw)) ≤
      ∑ x ∈ cellSlice a X z, ∑ y ∈ cellSlice a X w, V (dist x y) := by
    calc
      -(cellWeight M₀ c₂ a q (w - z) * (mz * mw)) =
          ∑ _x ∈ cellSlice a X z, ∑ _y ∈ cellSlice a X w, (-cellWeight M₀ c₂ a q (w - z)) := by
        simp only [Finset.sum_const, nsmul_eq_mul, mz, mw]
        ring
      _ ≤ ∑ x ∈ cellSlice a X z, ∑ y ∈ cellSlice a X w, V (dist x y) :=
        Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ hpoint x hx y hy
  have hamgm : mz * mw ≤ (mz ^ 2 + mw ^ 2) / 2 := by nlinarith [sq_nonneg (mz - mw)]
  have hW_amgm :=
    mul_le_mul_of_nonneg_left hamgm (cellWeight_nonneg (q := q) hM₀ hc₂ ha_pos (w - z))
  linarith

/-- **Fisher–Ruelle stability theorem** for radial potentials with a short-range repulsive power
core $c_1 r^{-p}$ on $(0, r_0]$, a global lower bound $-M_0$, and an integrable attractive tail
bound $-c_2 r^{-q}$ with $0 < q < p$ and $d < q$. -/
theorem isRuelleStable_of_shortRange_power_core {d : ℕ} {V : ℝ → ℝ} {p q c₁ c₂ r₀ M₀ : ℝ}
    (hq0 : 0 < q) (hdq : (d : ℝ) < q) (hpq : q < p) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (hr₀ : 0 < r₀) (hM₀ : 0 ≤ M₀) (hV_lb : ∀ r, 0 < r → -M₀ ≤ V r)
    (hV_core : ∀ r, 0 < r → r ≤ r₀ → c₁ * r ^ (-p) ≤ V r)
    (hV_tail : ∀ r, 0 < r → -c₂ * r ^ (-q) ≤ V r) :
    IsRuelleStable d V := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · exact isRuelleStable_zero_dim V
  · have hp0 : 0 < p := hq0.trans hpq
    have hsub : 0 < p - q := sub_pos.mpr hpq
    have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)
    obtain ⟨S, hS_nonneg, hS_bound⟩ := exists_shell_tail_bound hd_pos hdq
    let A₁ : ℝ := c₁ * (Real.sqrt d) ^ (-p)
    have hA₁_pos : 0 < A₁ := mul_pos hc₁ (Real.rpow_pos_of_pos hsqrt_pos (-p))
    let K_tot : ℝ := ((3 ^ d : ℕ) : ℝ) * M₀ + c₂ * S
    have hK_nonneg : 0 ≤ K_tot := by positivity
    let a : ℝ := min (min 1 (r₀ / Real.sqrt d)) ((A₁ / (K_tot + 1)) ^ (1 / (p - q)))
    have ha_pos : 0 < a := lt_min (lt_min zero_lt_one (div_pos hr₀ hsqrt_pos))
      (Real.rpow_pos_of_pos (div_pos hA₁_pos (by linarith)) _)
    have ha_le_one : a ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have ha_sqrt_le : Real.sqrt d * a ≤ r₀ := by
      have ha_div : a ≤ r₀ / Real.sqrt d := (min_le_left _ _).trans (min_le_right _ _)
      exact (mul_le_mul_of_nonneg_left ha_div hsqrt_pos.le).trans_eq
        (mul_div_cancel₀ r₀ hsqrt_pos.ne')
    have ha_dom : K_tot * a ^ (-q) ≤ A₁ * a ^ (-p) := by
      have ha_pow : a ^ (p - q) ≤ A₁ / (K_tot + 1) := by
        calc
          a ^ (p - q) ≤ (((A₁ / (K_tot + 1)) ^ (1 / (p - q))) ^ (p - q)) :=
            Real.rpow_le_rpow ha_pos.le (min_le_right _ _) hsub.le
          _ = (A₁ / (K_tot + 1)) ^ ((1 / (p - q)) * (p - q)) :=
            (Real.rpow_mul (by positivity) _ _).symm
          _ = A₁ / (K_tot + 1) := by rw [one_div_mul_cancel hsub.ne', Real.rpow_one]
      have hmul1 : (K_tot + 1) * a ^ (p - q) ≤ A₁ :=
        (le_div_iff₀' (by linarith : 0 < K_tot + 1)).mp ha_pow
      have hmul2 : K_tot * a ^ (p - q) ≤ A₁ := by
        nlinarith [Real.rpow_pos_of_pos ha_pos (p - q)]
      have hmul3 := mul_le_mul_of_nonneg_right hmul2 (Real.rpow_pos_of_pos ha_pos (-p)).le
      have hrpow_id : a ^ (p - q) * a ^ (-p) = a ^ (-q) := by
        rw [← Real.rpow_add ha_pos]
        congr 1
        ring
      calc
        K_tot * a ^ (-q) = K_tot * (a ^ (p - q) * a ^ (-p)) := by rw [hrpow_id]
        _ = (K_tot * a ^ (p - q)) * a ^ (-p) := by ring
        _ ≤ A₁ * a ^ (-p) := hmul3
    let B : ℝ := (1 / 2 : ℝ) * (A₁ * a ^ (-p))
    refine ⟨B, by dsimp only [B]; positivity, fun X ↦ ?_⟩
    let Z : Finset (Fin d → ℤ) := X.image (cellMap a)
    let m (z : Fin d → ℤ) : ℝ := ((cellSlice a X z).card : ℝ)
    have hX_part : X = Z.biUnion (cellSlice a X) := by
      ext x
      simp only [Finset.mem_biUnion, Z, Finset.mem_image, cellSlice, Finset.mem_filter]
      exact ⟨fun hx ↦ ⟨cellMap a x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
    have hcell_disj : Set.PairwiseDisjoint (Z : Set (Fin d → ℤ)) (cellSlice a X) := by
      intro z₁ _ z₂ _ hz₁₂
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      exact hz₁₂ ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
    have hcard_sum : (X.card : ℝ) = ∑ z ∈ Z, m z := by
      have hc : X.card = ∑ z ∈ Z, (cellSlice a X z).card := by
        conv_lhs => rw [hX_part]
        exact Finset.card_biUnion hcell_disj
      rw [hc, Nat.cast_sum]
    have hintra_sum : ∑ z ∈ Z, (A₁ * a ^ (-p)) * (m z ^ 2 - m z) ≤
        ∑ z ∈ Z, 2 * clusterEnergy V (cellSlice a X z) := by
      refine Finset.sum_le_sum fun z _ ↦ ?_
      have hpair : ∀ x ∈ cellSlice a X z, ∀ y ∈ cellSlice a X z, x ≠ y →
          A₁ * a ^ (-p) ≤ V (dist x y) := by
        intro x hx y hy hxy
        have hdist_pos : 0 < dist x y := dist_pos.mpr hxy
        have hdist_le : dist x y ≤ Real.sqrt d * a := dist_le_of_cellMap_eq ha_pos
          ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
        have hrpow_anti : (Real.sqrt d * a) ^ (-p) ≤ (dist x y) ^ (-p) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg hdist_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hdist_pos p)
            (Real.rpow_le_rpow hdist_pos.le hdist_le hp0.le)
        calc
          A₁ * a ^ (-p) = c₁ * (Real.sqrt d * a) ^ (-p) := by
            rw [Real.mul_rpow hsqrt_pos.le ha_pos.le]; ring
          _ ≤ c₁ * (dist x y) ^ (-p) := mul_le_mul_of_nonneg_left hrpow_anti hc₁.le
          _ ≤ V (dist x y) := hV_core (dist x y) hdist_pos (hdist_le.trans ha_sqrt_le)
      have hcmp := mul_choose_two_le_clusterEnergy hpair
      have hsq : m z ^ 2 - m z = m z * (m z - 1) := by ring
      rw [hsq]
      linarith
    have hinter_sum : -(∑ z ∈ Z, (K_tot * a ^ (-q)) * m z ^ 2) ≤
        ∑ z ∈ Z, ∑ w ∈ Z.erase z, ∑ x ∈ cellSlice a X z, ∑ y ∈ cellSlice a X w,
          V (dist x y) := by
      have hstep1 : -(∑ z ∈ Z, ∑ w ∈ Z, cellWeight M₀ c₂ a q (w - z) *
            ((m z ^ 2 + m w ^ 2) / 2)) ≤
          ∑ z ∈ Z, ∑ w ∈ Z.erase z, ∑ x ∈ cellSlice a X z, ∑ y ∈ cellSlice a X w,
            V (dist x y) := by
        have herase : ∀ z ∈ Z,
            ∑ w ∈ Z, cellWeight M₀ c₂ a q (w - z) * ((m z ^ 2 + m w ^ 2) / 2) =
              ∑ w ∈ Z.erase z, cellWeight M₀ c₂ a q (w - z) * ((m z ^ 2 + m w ^ 2) / 2) := by
          intro z hz
          rw [← Finset.add_sum_erase Z _ hz]
          have hW0 : cellWeight M₀ c₂ a q (z - z) = 0 := by
            simp [cellWeight, sub_self, latticeInfNorm_eq_zero.mpr]
          rw [hW0, zero_mul, zero_add]
        rw [Finset.sum_congr rfl herase, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun z _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun w hw ↦
          interCell_sum_ge hq0 hc₂ hM₀ ha_pos hV_lb hV_tail X (Finset.mem_erase.mp hw).1.symm
      have hsymm_quad : (∑ z ∈ Z, ∑ w ∈ Z, cellWeight M₀ c₂ a q (w - z) *
            ((m z ^ 2 + m w ^ 2) / 2)) =
          ∑ z ∈ Z, (∑ w ∈ Z, cellWeight M₀ c₂ a q (w - z)) * m z ^ 2 := by
        have hlin : ∀ z w : Fin d → ℤ,
            cellWeight M₀ c₂ a q (w - z) * ((m z ^ 2 + m w ^ 2) / 2) =
              (1 / 2 : ℝ) * (cellWeight M₀ c₂ a q (w - z) * m z ^ 2) +
                (1 / 2 : ℝ) * (cellWeight M₀ c₂ a q (w - z) * m w ^ 2) := fun _ _ ↦ by ring
        simp_rw [hlin, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hswap : (∑ z ∈ Z, ∑ w ∈ Z, cellWeight M₀ c₂ a q (w - z) * m w ^ 2) =
            ∑ z ∈ Z, ∑ w ∈ Z, cellWeight M₀ c₂ a q (w - z) * m z ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
          dsimp only [cellWeight]
          rw [latticeInfNorm_sub_comm w z]
        rw [hswap]
        have hfac : ∀ z ∈ Z, (∑ w ∈ Z, cellWeight M₀ c₂ a q (w - z) * m z ^ 2) =
            (∑ w ∈ Z, cellWeight M₀ c₂ a q (w - z)) * m z ^ 2 :=
          fun _ _ ↦ (Finset.sum_mul _ _ _).symm
        rw [Finset.sum_congr rfl hfac]
        ring
      have hquad_le : ∑ z ∈ Z, (∑ w ∈ Z, cellWeight M₀ c₂ a q (w - z)) * m z ^ 2 ≤
          ∑ z ∈ Z, (K_tot * a ^ (-q)) * m z ^ 2 :=
        Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_right
          (sum_cellWeight_le hM₀ hc₂ ha_pos ha_le_one hq0 hS_bound Z z) (sq_nonneg _)
      linarith
    have htotal := two_mul_clusterEnergy_cellSlice_partition V a X
    have hquad_nonneg : 0 ≤ ∑ z ∈ Z, (A₁ * a ^ (-p) - K_tot * a ^ (-q)) * m z ^ 2 :=
      Finset.sum_nonneg fun z _ ↦ mul_nonneg (sub_nonneg.mpr ha_dom) (sq_nonneg (m z))
    have halg : (∑ z ∈ Z, (A₁ * a ^ (-p)) * (m z ^ 2 - m z)) -
        (∑ z ∈ Z, (K_tot * a ^ (-q)) * m z ^ 2) =
        (∑ z ∈ Z, (A₁ * a ^ (-p) - K_tot * a ^ (-q)) * m z ^ 2) -
          (A₁ * a ^ (-p)) * ∑ z ∈ Z, m z := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ ↦ by ring
    have h2B : -2 * (B * (X.card : ℝ)) = -(A₁ * a ^ (-p)) * ∑ z ∈ Z, m z := by
      rw [hcard_sum]
      dsimp only [B]
      ring
    linarith

/-- Every unit-normalized Mie $(p, q)$ potential with $0 < q < p$ and $d < q$ is Ruelle-stable on
$\mathbb{R}^d$. -/
theorem isRuelleStable_mie {d : ℕ} {p q : ℝ} (hq0 : 0 < q) (hdq : (d : ℝ) < q) (hpq : q < p) :
    IsRuelleStable d (mie p q) := by
  have hp : 0 < p := hq0.trans hpq
  have hsub : 0 < p - q := sub_pos.mpr hpq
  exact isRuelleStable_of_shortRange_power_core hq0 hdq hpq
    (div_pos hq0 (mul_pos zero_lt_two hsub))
    (div_nonneg hp.le hsub.le)
    (Real.rpow_pos_of_pos (div_pos hq0 (mul_pos zero_lt_two hp)) _)
    zero_le_one
    (fun _ hr ↦ neg_one_le_mie hq0 hpq hr)
    (fun _ hr hr_le ↦ half_div_mul_rpow_le_mie hq0 hpq hr hr_le)
    (fun _ hr ↦ by simpa only [neg_div'] using neg_div_mul_rpow_le_mie hq0 hpq hr)

/-- The unit-normalized Lennard–Jones $(12, 6)$ potential is Ruelle-stable on $\mathbb{R}^d$ for
every dimension $d \le 5$. -/
theorem isRuelleStable_lennardJones {d : ℕ} (hd : d ≤ 5) :
    IsRuelleStable d lennardJones := by
  have hdq : (d : ℝ) < 6 := by
    have hd5 : (d : ℝ) ≤ 5 := Nat.cast_le.mpr hd
    linarith
  obtain ⟨B, hB0, hB⟩ := isRuelleStable_mie (d := d) (p := 12) (q := 6)
    (by norm_num) hdq (by norm_num)
  refine ⟨B, hB0, fun X ↦ (hB X).trans_eq ?_⟩
  have h2 : 2 * clusterEnergy (mie 12 6) X = 2 * clusterEnergy lennardJones X := by
    rw [two_mul_clusterEnergy_eq_offDiag, two_mul_clusterEnergy_eq_offDiag]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    exact mie_twelve_six_eq_lennardJones (dist_pos.mpr (Finset.mem_offDiag.mp hu).2.2)
  linarith

/-- The unit-normalized Lennard–Jones $(12, 6)$ potential is Ruelle-stable on physical
three-dimensional space $\mathbb{R}^3$. -/
theorem isRuelleStable_lennardJones_three : IsRuelleStable 3 lennardJones :=
  isRuelleStable_lennardJones (by decide)

end RuelleStability

/-! ### 2. Catastrophic instability for negative constant and soft-core Morse potentials -/

section Instability

private noncomputable def basisZero {d : ℕ} (hd : 1 ≤ d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single ⟨0, hd⟩ 1

private lemma norm_basisZero {d : ℕ} (hd : 1 ≤ d) : ‖basisZero hd‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, one_pow,
    Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
  · simp [basisZero]
  · intro j _ hj
    simp [basisZero, hj]
  · intro h
    exact absurd (Finset.mem_univ _) h

private noncomputable def lineConfig {d : ℕ} (hd : 1 ≤ d) (δ : ℝ) (N : ℕ) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  (Finset.range N).image fun k : ℕ ↦ ((k : ℝ) * δ) • basisZero hd

private lemma card_lineConfig {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (lineConfig hd δ N).card = N := by
  rw [lineConfig, Finset.card_image_of_injective]
  · exact Finset.card_range N
  · intro j k hjk
    have hnorm : ‖((j : ℝ) * δ - (k : ℝ) * δ) • basisZero hd‖ = 0 := by
      rw [sub_smul, sub_eq_zero.mpr hjk, norm_zero]
    rw [norm_smul, norm_basisZero hd, mul_one, norm_eq_zero] at hnorm
    have hsub : ((j : ℝ) - (k : ℝ)) * δ = 0 := by linarith
    have hjk_real : (j : ℝ) = (k : ℝ) := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hδ.ne')
    exact Nat.cast_injective hjk_real

private lemma dist_lineConfig_le {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 ≤ δ) {N : ℕ}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ lineConfig hd δ N) (hy : y ∈ lineConfig hd δ N) :
    dist x y ≤ (N : ℝ) * δ := by
  simp only [lineConfig, Finset.mem_image, Finset.mem_range] at hx hy
  rcases hx with ⟨j, hj, rfl⟩
  rcases hy with ⟨k, hk, rfl⟩
  rw [dist_eq_norm, ← sub_smul, norm_smul, norm_basisZero hd, mul_one, Real.norm_eq_abs,
    ← sub_mul, abs_mul, abs_of_nonneg hδ]
  refine mul_le_mul_of_nonneg_right ?_ hδ
  have hjN : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hj.le
  have hkN : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk.le
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- A negative constant potential `fun _ ↦ c` (`c < 0`) is not Ruelle-stable in any positive
dimension `1 ≤ d`. -/
theorem not_isRuelleStable_const_neg {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : c < 0) :
    ¬ IsRuelleStable d (fun _ ↦ c) := by
  rintro ⟨B, _, hB⟩
  have hneg_c : 0 < -c := neg_pos.mpr hc
  let N : ℕ := ⌊2 * B / (-c)⌋₊ + 2
  have hN_pos : 1 ≤ N := by omega
  have hN_gt : 2 * B / (-c) + 1 < (N : ℝ) := by
    have hlt := Nat.lt_floor_add_one (2 * B / (-c))
    dsimp only [N]
    push_cast
    linarith
  let X := lineConfig hd 1 N
  have hcard : X.card = N := card_lineConfig hd zero_lt_one N
  have hub := clusterEnergy_le_mul_choose_two (X := X) (V := fun _ ↦ c) (c := c)
    (fun _ _ _ _ _ ↦ le_refl c)
  have hlb := hB X
  rw [hcard] at hub hlb
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hmul : 2 * B < (-c) * ((N : ℝ) - 1) :=
    (div_lt_iff₀' hneg_c).mp (by linarith)
  nlinarith

/-- For soft-core stiffness `0 < a < log 2`, the normalized Morse potential `morse a` satisfies
`morse a 0 < 0` and is not Ruelle-stable in any positive dimension `1 ≤ d`. -/
theorem not_isRuelleStable_morse_of_lt_log_two {d : ℕ} (hd : 1 ≤ d) {a : ℝ} (ha0 : 0 < a)
    (ha : a < Real.log 2) : ¬ IsRuelleStable d (morse a) := by
  rintro ⟨B, _, hB⟩
  have hm0 : morse a 0 < 0 := morse_zero_neg_of_lt_log_two ha0 ha
  let c : ℝ := morse a 0 / 2
  have hc : c < 0 := by dsimp only [c]; linarith
  have hneg_c : 0 < -c := neg_pos.mpr hc
  have hcont : Continuous (morse a) := by
    rw [funext (morse_def a)]
    fun_prop
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (-c) hneg_c
  let N : ℕ := ⌊2 * B / (-c)⌋₊ + 2
  have hN_pos : 1 ≤ N := by omega
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hN_gt : 2 * B / (-c) + 1 < (N : ℝ) := by
    have hlt := Nat.lt_floor_add_one (2 * B / (-c))
    dsimp only [N]
    push_cast
    linarith
  let step : ℝ := δ / (2 * (N : ℝ))
  have hstep_pos : 0 < step := div_pos hδ_pos (mul_pos zero_lt_two hN_real_pos)
  let X := lineConfig hd step N
  have hcard : X.card = N := card_lineConfig hd hstep_pos N
  have hpair : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → morse a (dist x y) ≤ c := by
    intro x hx y hy _
    have hdist_le : dist x y ≤ (N : ℝ) * step := dist_lineConfig_le hd hstep_pos.le hx hy
    have hN_step : (N : ℝ) * step = δ / 2 := by
      dsimp only [step]
      field_simp [hN_real_pos.ne']
    have hdist_lt : dist (dist x y) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
      linarith
    have hclose := hδ_ball hdist_lt
    rw [Real.dist_eq, abs_lt] at hclose
    dsimp only [c] at hclose ⊢
    linarith
  have hub := clusterEnergy_le_mul_choose_two hpair
  have hlb := hB X
  rw [hcard] at hub hlb
  have hmul : 2 * B < (-c) * ((N : ℝ) - 1) :=
    (div_lt_iff₀' hneg_c).mp (by linarith)
  nlinarith

end Instability

/-! ### 3. Ground-state energy, optimal stability constant, and Fekete thermodynamic limit -/

section GroundState

/-- The $N$-particle ground-state energy
$E_V^*(N) = \inf \{ E_V(X) : X \subset \mathbb{R}^d,\; |X| = N \}$. -/
@[expose] noncomputable def groundEnergy (d : ℕ) (V : ℝ → ℝ) (N : ℕ) : ℝ :=
  sInf (clusterEnergy V '' { X : Finset (EuclideanSpace ℝ (Fin d)) | X.card = N })

/-- Unfolding identity for `PaperLib.PotentialTheory.PairPotential.groundEnergy`. -/
theorem groundEnergy_def (d : ℕ) (V : ℝ → ℝ) (N : ℕ) :
    groundEnergy d V N =
      sInf (clusterEnergy V '' { X : Finset (EuclideanSpace ℝ (Fin d)) | X.card = N }) :=
  rfl

private lemma nonempty_configs_of_pos_dim {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    ({ X : Finset (EuclideanSpace ℝ (Fin d)) | X.card = N }).Nonempty :=
  ⟨lineConfig hd 1 N, card_lineConfig hd zero_lt_one N⟩

private lemma bddBelow_clusterEnergy_image {d : ℕ} {V : ℝ → ℝ} (hV : IsRuelleStable d V)
    (N : ℕ) :
    BddBelow (clusterEnergy V '' { X : Finset (EuclideanSpace ℝ (Fin d)) | X.card = N }) := by
  obtain ⟨B, _, hB⟩ := isRuelleStable_iff.mp hV
  refine ⟨-B * (N : ℝ), ?_⟩
  rintro _ ⟨X, hX, rfl⟩
  rw [Set.mem_ofPred_eq] at hX
  simpa only [hX] using hB X

/-- The $0$-particle ground-state energy is zero. -/
@[simp, grind =]
theorem groundEnergy_zero (d : ℕ) (V : ℝ → ℝ) : groundEnergy d V 0 = 0 := by
  have himg :
      (clusterEnergy V '' { X : Finset (EuclideanSpace ℝ (Fin d)) | X.card = 0 }) = {0} := by
    ext y
    simp
  rw [groundEnergy_def, himg, csInf_singleton]

/-- In dimension $d \ge 1$, the $1$-particle ground-state energy is zero. -/
theorem groundEnergy_one {d : ℕ} (hd : 1 ≤ d) (V : ℝ → ℝ) : groundEnergy d V 1 = 0 := by
  have himg :
      (clusterEnergy V '' { X : Finset (EuclideanSpace ℝ (Fin d)) | X.card = 1 }) = {0} := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.card_eq_one, Set.mem_singleton_iff]
    constructor
    · rintro ⟨X, ⟨x, rfl⟩, rfl⟩
      exact clusterEnergy_singleton V x
    · rintro rfl
      exact ⟨{basisZero hd}, ⟨basisZero hd, rfl⟩, clusterEnergy_singleton V (basisZero hd)⟩
  rw [groundEnergy_def, himg, csInf_singleton]

/-- For a Ruelle-stable potential, `groundEnergy d V X.card` bounds `clusterEnergy V X` from
below. -/
theorem groundEnergy_le_clusterEnergy {d : ℕ} {V : ℝ → ℝ} (hV : IsRuelleStable d V)
    (X : Finset (EuclideanSpace ℝ (Fin d))) :
    groundEnergy d V X.card ≤ clusterEnergy V X :=
  csInf_le (bddBelow_clusterEnergy_image hV X.card) ⟨X, rfl, rfl⟩

/-- Any uniform linear lower bound `-B * |X| ≤ clusterEnergy V X` transfers to
`-B * N ≤ groundEnergy d V N` for `1 ≤ d`. -/
theorem neg_mul_le_groundEnergy {d : ℕ} {V : ℝ → ℝ} {B : ℝ} (hd : 1 ≤ d)
    (hB : ∀ X : Finset (EuclideanSpace ℝ (Fin d)), -B * (X.card : ℝ) ≤ clusterEnergy V X)
    (N : ℕ) :
    -B * (N : ℝ) ≤ groundEnergy d V N := by
  refine le_csInf ((nonempty_configs_of_pos_dim hd N).image (clusterEnergy V)) ?_
  rintro _ ⟨X, hX, rfl⟩
  rw [Set.mem_ofPred_eq] at hX
  simpa only [hX] using hB X

/-- Positive-index subadditivity $E_V^*(M + N) \le E_V^*(M) + E_V^*(N)$ ($M, N \ge 1$) for
Ruelle-stable potentials in dimension $d \ge 1$ that are nonpositive beyond a cutoff radius
$R_0 > 0$. -/
theorem posSubadditive_groundEnergy {d : ℕ} {V : ℝ → ℝ} (hd : 1 ≤ d) (hV : IsRuelleStable d V)
    (htail : ∃ R₀ > 0, ∀ r ≥ R₀, V r ≤ 0) :
    Subadditive.PosSubadditive (groundEnergy d V) := by
  obtain ⟨R₀, hR₀, hV_tail⟩ := htail
  intro M N _ _
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨_, ⟨Y, hY_card, rfl⟩, hY_lt⟩ := exists_lt_of_csInf_lt
    ((nonempty_configs_of_pos_dim hd M).image (clusterEnergy V))
    (lt_add_of_pos_right (groundEnergy d V M) hε2)
  obtain ⟨_, ⟨Z, hZ_card, rfl⟩, hZ_lt⟩ := exists_lt_of_csInf_lt
    ((nonempty_configs_of_pos_dim hd N).image (clusterEnergy V))
    (lt_add_of_pos_right (groundEnergy d V N) hε2)
  rw [Set.mem_ofPred_eq] at hY_card hZ_card
  let R_Y : ℝ := ∑ y ∈ Y, ‖y‖
  let R_Z : ℝ := ∑ z ∈ Z, ‖z‖
  have hRY_nonneg : 0 ≤ R_Y := Finset.sum_nonneg fun y _ ↦ norm_nonneg y
  have hRZ_nonneg : 0 ≤ R_Z := Finset.sum_nonneg fun z _ ↦ norm_nonneg z
  let L : ℝ := R₀ + 1 + R_Y + R_Z
  have hL_pos : 0 < L := by linarith
  let v : EuclideanSpace ℝ (Fin d) := L • basisZero hd
  have hv_norm : ‖v‖ = L := by
    rw [norm_smul, norm_basisZero hd, mul_one, Real.norm_eq_abs, abs_of_pos hL_pos]
  let Z' : Finset (EuclideanSpace ℝ (Fin d)) := Z.image (· + v)
  have hsep : ∀ y ∈ Y, ∀ z ∈ Z, R₀ + 1 ≤ dist y (z + v) := by
    intro y hy z hz
    have hy_le : ‖y‖ ≤ R_Y := Finset.single_le_sum (fun x _ ↦ norm_nonneg x) hy
    have hz_le : ‖z‖ ≤ R_Z := Finset.single_le_sum (fun x _ ↦ norm_nonneg x) hz
    have htri1 : ‖v‖ ≤ ‖y - z‖ + ‖y - (z + v)‖ := by
      have hv_eq : v = (y - z) - (y - (z + v)) := by abel
      calc
        ‖v‖ = ‖(y - z) - (y - (z + v))‖ := by rw [← hv_eq]
        _ ≤ ‖y - z‖ + ‖y - (z + v)‖ := norm_sub_le _ _
    have htri2 : ‖y - z‖ ≤ ‖y‖ + ‖z‖ := norm_sub_le y z
    rw [hv_norm, ← dist_eq_norm y (z + v)] at htri1
    dsimp only [L] at htri1
    linarith
  have hdisj : Disjoint Y Z' := by
    rw [Finset.disjoint_left]
    intro x hxY hxZ'
    rcases Finset.mem_image.mp hxZ' with ⟨z, hz, rfl⟩
    have hgt : R₀ + 1 ≤ dist (z + v) (z + v) := hsep (z + v) hxY z hz
    rw [dist_self] at hgt
    linarith
  have hZ'_card : Z'.card = N := by
    rw [Finset.card_image_of_injective _ (add_left_injective v), hZ_card]
  have hunion_card : (Y ∪ Z').card = M + N := by
    rw [Finset.card_union_of_disjoint hdisj, hY_card, hZ'_card]
  have hcross_nonpos : ∑ y ∈ Y, ∑ z' ∈ Z', V (dist y z') ≤ 0 := by
    refine Finset.sum_nonpos fun y hy ↦ Finset.sum_nonpos fun z' hz' ↦ ?_
    rcases Finset.mem_image.mp hz' with ⟨z, hz, rfl⟩
    exact hV_tail (dist y (z + v)) (by linarith [hsep y hy z hz])
  have hge := groundEnergy_le_clusterEnergy hV (Y ∪ Z')
  rw [hunion_card, clusterEnergy_disjoint_union hdisj, clusterEnergy_translate] at hge
  linarith

/-- For a Ruelle-stable potential in dimension $d \ge 1$ that is nonpositive beyond a cutoff
radius $R_0 > 0$, `groundEnergy d V N ≤ 0` for every `N : ℕ`. -/
theorem groundEnergy_nonpos_of_tail_nonpos {d : ℕ} {V : ℝ → ℝ} (hd : 1 ≤ d)
    (hV : IsRuelleStable d V) (htail : ∃ R₀ > 0, ∀ r ≥ R₀, V r ≤ 0) (N : ℕ) :
    groundEnergy d V N ≤ 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hsub := (posSubadditive_groundEnergy hd hV htail).apply_mul_le hN (le_refl 1)
    rw [Nat.mul_one, groundEnergy_one hd V, mul_zero] at hsub
    exact hsub

/-- Optimal Ruelle stability constant
$C_{\mathrm{stab}}(d, V) = \sup_{N \ge 1} \frac{-E_V^*(N)}{N}$. -/
@[expose] noncomputable def stabilityConst (d : ℕ) (V : ℝ → ℝ) : ℝ :=
  sSup ((fun N : ℕ ↦ -groundEnergy d V N / (N : ℝ)) '' Set.Ici 1)

/-- Unfolding identity for `PaperLib.PotentialTheory.PairPotential.stabilityConst`. -/
theorem stabilityConst_def (d : ℕ) (V : ℝ → ℝ) :
    stabilityConst d V = sSup ((fun N : ℕ ↦ -groundEnergy d V N / (N : ℝ)) '' Set.Ici 1) :=
  rfl

private lemma bddAbove_neg_groundEnergy_div {d : ℕ} {V : ℝ → ℝ} (hd : 1 ≤ d)
    (hV : IsRuelleStable d V) :
    BddAbove ((fun N : ℕ ↦ -groundEnergy d V N / (N : ℝ)) '' Set.Ici 1) := by
  obtain ⟨B, _, hB⟩ := isRuelleStable_iff.mp hV
  refine ⟨B, ?_⟩
  rintro _ ⟨N, hN, rfl⟩
  rw [Set.mem_Ici] at hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlb := neg_mul_le_groundEnergy hd hB N
  exact (div_le_iff₀ hN_pos).mpr (by linarith)

/-- For every `N ≥ 1`, `-groundEnergy d V N / N ≤ stabilityConst d V` under Ruelle stability in
dimension `1 ≤ d`. -/
theorem neg_groundEnergy_div_le_stabilityConst {d : ℕ} {V : ℝ → ℝ} (hd : 1 ≤ d)
    (hV : IsRuelleStable d V) {N : ℕ} (hN : 1 ≤ N) :
    -groundEnergy d V N / (N : ℝ) ≤ stabilityConst d V :=
  le_csSup (bddAbove_neg_groundEnergy_div hd hV) ⟨N, hN, rfl⟩

/-- Nonnegativity `0 ≤ stabilityConst d V` for Ruelle-stable potentials in dimension `1 ≤ d`. -/
theorem stabilityConst_nonneg {d : ℕ} {V : ℝ → ℝ} (hd : 1 ≤ d) (hV : IsRuelleStable d V) :
    0 ≤ stabilityConst d V := by
  have h1 := neg_groundEnergy_div_le_stabilityConst hd hV (le_refl 1)
  rw [groundEnergy_one hd V] at h1
  norm_num at h1
  exact h1

/-- Universal optimal stability inequality: `-stabilityConst d V * |X| ≤ clusterEnergy V X` for
every finite configuration `X ⊂ ℝ^d` (`1 ≤ d`). -/
theorem neg_stabilityConst_mul_card_le_clusterEnergy {d : ℕ} {V : ℝ → ℝ} (hd : 1 ≤ d)
    (hV : IsRuelleStable d V) (X : Finset (EuclideanSpace ℝ (Fin d))) :
    -stabilityConst d V * (X.card : ℝ) ≤ clusterEnergy V X := by
  rcases Nat.eq_zero_or_pos X.card with h0 | hpos
  · rw [Finset.card_eq_zero.mp h0, Finset.card_empty, Nat.cast_zero, mul_zero, clusterEnergy_empty]
  · have hdiv := neg_groundEnergy_div_le_stabilityConst hd hV hpos
    have hcard_pos : (0 : ℝ) < X.card := Nat.cast_pos.mpr hpos
    have hmul : -stabilityConst d V * (X.card : ℝ) ≤ groundEnergy d V X.card := by
      have h := (div_le_iff₀ hcard_pos).mp hdiv
      linarith
    exact hmul.trans (groundEnergy_le_clusterEnergy hV X)

/-- Optimal stability lower bound `-stabilityConst d V * N ≤ groundEnergy d V N` for all `N : ℕ`
in dimension `1 ≤ d`. -/
theorem neg_stabilityConst_mul_le_groundEnergy {d : ℕ} {V : ℝ → ℝ} (hd : 1 ≤ d)
    (hV : IsRuelleStable d V) (N : ℕ) :
    -stabilityConst d V * (N : ℝ) ≤ groundEnergy d V N :=
  neg_mul_le_groundEnergy hd (neg_stabilityConst_mul_card_le_clusterEnergy hd hV) N

/-- **Fekete thermodynamic ground-state limit**: for a Ruelle-stable potential in dimension
`1 ≤ d` that is nonpositive beyond a cutoff radius `R₀ > 0`, `-groundEnergy d V N / N` converges as
`N → ∞` to `stabilityConst d V`. -/
theorem tendsto_neg_groundEnergy_div {d : ℕ} {V : ℝ → ℝ} (hd : 1 ≤ d) (hV : IsRuelleStable d V)
    (htail : ∃ R₀ > 0, ∀ r ≥ R₀, V r ≤ 0) :
    Tendsto (fun N : ℕ ↦ -groundEnergy d V N / (N : ℝ)) atTop (𝓝 (stabilityConst d V)) := by
  have hsub := posSubadditive_groundEnergy hd hV htail
  have hbdd : ∀ N : ℕ, 1 ≤ N →
      -stabilityConst d V * (N : ℝ) ≤ groundEnergy d V N ∧
        groundEnergy d V N ≤ 0 * (N : ℝ) := fun N _ ↦
    ⟨neg_stabilityConst_mul_le_groundEnergy hd hV N,
      (groundEnergy_nonpos_of_tail_nonpos hd hV htail N).trans_eq (zero_mul _).symm⟩
  obtain ⟨L, hL_mem, hL_tend⟩ := Subadditive.tendsto_div_of_pos_of_bdd hsub hbdd
  have hneg_tend : Tendsto (fun N : ℕ ↦ -groundEnergy d V N / (N : ℝ)) atTop (𝓝 (-L)) := by
    simpa only [neg_div] using hL_tend.neg
  have hle1 : -L ≤ stabilityConst d V := by linarith [hL_mem.1]
  have hle2 : stabilityConst d V ≤ -L := by
    rw [stabilityConst_def]
    refine csSup_le ⟨0, ⟨1, le_refl 1, by dsimp only; rw [groundEnergy_one hd V]; norm_num⟩⟩ ?_
    rintro _ ⟨m, hm, rfl⟩
    dsimp only
    rw [Set.mem_Ici] at hm
    have hmul_tend : Tendsto (fun k : ℕ ↦ k * m) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_right k hm) tendsto_id
    have hsubseq : Tendsto (fun k : ℕ ↦ groundEnergy d V (k * m) / ((k * m : ℕ) : ℝ))
        atTop (𝓝 L) := hL_tend.comp hmul_tend
    have hL_le : L ≤ groundEnergy d V m / (m : ℝ) := by
      refine le_of_tendsto hsubseq ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hk_mul := hsub.apply_mul_le hk hm
      calc
        groundEnergy d V (k * m) / ((k * m : ℕ) : ℝ) ≤
            ((k : ℝ) * groundEnergy d V m) / ((k : ℝ) * (m : ℝ)) := by
          rw [Nat.cast_mul]
          exact div_le_div_of_nonneg_right hk_mul (by positivity)
        _ = groundEnergy d V m / (m : ℝ) := mul_div_mul_left _ _ hk_pos.ne'
    have hneg_div : -groundEnergy d V m / (m : ℝ) = -(groundEnergy d V m / (m : ℝ)) :=
      neg_div _ _
    linarith
  have hEq : -L = stabilityConst d V := le_antisymm hle1 hle2
  rwa [hEq] at hneg_tend

end GroundState

/-! ### 4. Three-dimensional Lennard–Jones ground-state limit and regular octahedron bound -/

section LennardJonesThree

/-- For all `N : ℕ`, the three-dimensional Lennard–Jones $N$-particle ground-state energy is
nonpositive. -/
theorem groundEnergy_lennardJones_three_nonpos (N : ℕ) :
    groundEnergy 3 lennardJones N ≤ 0 :=
  groundEnergy_nonpos_of_tail_nonpos (by decide) isRuelleStable_lennardJones_three
    ⟨1, zero_lt_one, fun _ hr ↦ (lennardJones_neg_of_ge_one hr).le⟩ N

/-- Thermodynamic convergence `-groundEnergy 3 lennardJones N / N → stabilityConst 3 lennardJones`
as `N → ∞`. -/
theorem tendsto_neg_groundEnergy_lennardJones_three :
    Tendsto (fun N : ℕ ↦ -groundEnergy 3 lennardJones N / (N : ℝ)) atTop
      (𝓝 (stabilityConst 3 lennardJones)) :=
  tendsto_neg_groundEnergy_div (by decide) isRuelleStable_lennardJones_three
    ⟨1, zero_lt_one, fun _ hr ↦ (lennardJones_neg_of_ge_one hr).le⟩

private lemma dist_sq_single_three (a b : Fin 3) (u v : ℝ) :
    dist (EuclideanSpace.single a u) (EuclideanSpace.single b v) ^ 2 =
      if a = b then (u - v) ^ 2 else u ^ 2 + v ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single a]
    · simp [Real.dist_eq, sq_abs]
    · intro k _ hka
      simp [hka]
    · intro h
      exact absurd (Finset.mem_univ a) h
  · simp only [hab, ↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase a).erase b,
        dist (EuclideanSpace.single a u k) (EuclideanSpace.single b v k) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
      have hka : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [hka, hkb]
    rw [hrest, add_zero]
    simp only [Real.dist_eq, sq_abs, PiLp.single_apply, ↓reduceIte, hab, Ne.symm hab]
    ring

private noncomputable def octMap (s : ℝ) (i : Fin 6) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single ⟨i.val / 2, by omega⟩ (if i.val % 2 = 0 then s else -s)

private lemma dist_sq_octMap (s : ℝ) {i j : Fin 6} (hij : i < j) :
    dist (octMap s i) (octMap s j) ^ 2 =
      if i.val / 2 = j.val / 2 then 4 * s ^ 2 else 2 * s ^ 2 := by
  rw [octMap, octMap, dist_sq_single_three]
  have _hlt : i.val < j.val := hij
  by_cases hdiv : i.val / 2 = j.val / 2
  · have hij_eq : (⟨i.val / 2, by omega⟩ : Fin 3) = ⟨j.val / 2, by omega⟩ := Fin.ext hdiv
    have hmod_i : i.val % 2 = 0 := by omega
    have hmod_j : j.val % 2 ≠ 0 := by omega
    rw [hij_eq]
    simp only [hdiv, hmod_i, hmod_j, ↓reduceIte]
    ring
  · have hij_ne : (⟨i.val / 2, by omega⟩ : Fin 3) ≠ ⟨j.val / 2, by omega⟩ :=
      fun h ↦ hdiv (congrArg Fin.val h)
    have hsq_sgn : ∀ k : Fin 6, (if k.val % 2 = 0 then s else -s) ^ 2 = s ^ 2 := by
      intro k
      split_ifs <;> ring
    simp only [hij_ne, hdiv, ↓reduceIte, hsq_sgn]
    ring

private lemma octMap_injective {s : ℝ} (hs : 0 < s) : Function.Injective (octMap s) := by
  intro i j hij
  by_contra hne
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hd := dist_sq_octMap s hlt
    rw [hij, dist_self, zero_pow (by decide)] at hd
    split_ifs at hd <;> nlinarith
  · exact hne rfl
  · have hd := dist_sq_octMap s hgt
    rw [hij, dist_self, zero_pow (by decide)] at hd
    split_ifs at hd <;> nlinarith

private lemma lennardJones_of_sq {r u : ℝ} (hu : r ^ 2 = u) :
    lennardJones r = (u ^ 6)⁻¹ - 2 * (u ^ 3)⁻¹ := by
  rw [lennardJones_def, show r ^ 12 = (r ^ 2) ^ 6 by ring,
    show r ^ 6 = (r ^ 2) ^ 3 by ring, hu]

private lemma sum_octahedron_ite (A B : ℝ) :
    (∑ i : Fin 6, ∑ j ∈ Finset.Ioi i, (if i.val / 2 = j.val / 2 then A else B)) =
      3 * A + 12 * B := by
  have hsplit : ∀ i j : Fin 6,
      (if i.val / 2 = j.val / 2 then A else B) =
        (if i.val / 2 = j.val / 2 then (1 : ℝ) else 0) * A +
          (if i.val / 2 = j.val / 2 then (0 : ℝ) else 1) * B := by
    intro i j
    split_ifs <;> ring
  have hinner : ∀ i : Fin 6,
      (∑ j ∈ Finset.Ioi i, (if i.val / 2 = j.val / 2 then A else B)) =
        (∑ j ∈ Finset.Ioi i, if i.val / 2 = j.val / 2 then (1 : ℝ) else 0) * A +
          (∑ j ∈ Finset.Ioi i, if i.val / 2 = j.val / 2 then (0 : ℝ) else 1) * B := by
    intro i
    simp_rw [hsplit i]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  rw [Finset.sum_congr rfl fun i _ ↦ hinner i, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul]
  have hcA_nat : (∑ x : Fin 6, ∑ x_1 ∈ Finset.Ioi x,
      if x.val / 2 = x_1.val / 2 then (1 : ℕ) else 0) = 3 := by decide
  have hcB_nat : (∑ x : Fin 6, ∑ x_1 ∈ Finset.Ioi x,
      if x.val / 2 = x_1.val / 2 then (0 : ℕ) else 1) = 12 := by decide
  have hcA : (∑ x : Fin 6, ∑ x_1 ∈ Finset.Ioi x,
      if x.val / 2 = x_1.val / 2 then (1 : ℝ) else 0) = 3 := by
    have h := congrArg (Nat.cast (R := ℝ)) hcA_nat
    simpa only [Nat.cast_sum, apply_ite (Nat.cast (R := ℝ)), Nat.cast_one, Nat.cast_zero,
      Nat.cast_ofNat] using h
  have hcB : (∑ x : Fin 6, ∑ x_1 ∈ Finset.Ioi x,
      if x.val / 2 = x_1.val / 2 then (0 : ℝ) else 1) = 12 := by
    have h := congrArg (Nat.cast (R := ℝ)) hcB_nat
    simpa only [Nat.cast_sum, apply_ite (Nat.cast (R := ℝ)), Nat.cast_one, Nat.cast_zero,
      Nat.cast_ofNat] using h
  rw [hcA, hcB]

private lemma clusterEnergy_octahedron (s : ℝ) (hs : 0 < s) :
    clusterEnergy lennardJones (Finset.univ.map ⟨octMap s, octMap_injective hs⟩) =
      3 * (((4 * s ^ 2) ^ 6)⁻¹ - 2 * ((4 * s ^ 2) ^ 3)⁻¹) +
        12 * (((2 * s ^ 2) ^ 6)⁻¹ - 2 * ((2 * s ^ 2) ^ 3)⁻¹) := by
  rw [clusterEnergy_map_fin_eq_sum_Ioi]
  simp only [Function.Embedding.coeFn_mk]
  have hterm : ∀ i : Fin 6, ∀ j ∈ Finset.Ioi i,
      lennardJones (dist (octMap s i) (octMap s j)) =
        if i.val / 2 = j.val / 2 then ((4 * s ^ 2) ^ 6)⁻¹ - 2 * ((4 * s ^ 2) ^ 3)⁻¹
        else ((2 * s ^ 2) ^ 6)⁻¹ - 2 * ((2 * s ^ 2) ^ 3)⁻¹ := by
    intro i j hj
    have hsq := dist_sq_octMap s (Finset.mem_Ioi.mp hj)
    by_cases hdiv : i.val / 2 = j.val / 2 <;> simp only [hdiv, ↓reduceIte] at hsq ⊢ <;>
      exact lennardJones_of_sq hsq
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl (hterm i)]
  exact sum_octahedron_ite _ _

/-- Explicit six-atom regular octahedron lower bound
$\frac{211867}{100000} \le C_{\mathrm{stab}}(3, V_{\mathrm{LJ}})$ via scale $s = \frac{88}{125}$. -/
theorem stabilityConst_lennardJones_three_ge :
    (211867 : ℝ) / 100000 ≤ stabilityConst 3 lennardJones := by
  let s : ℝ := 88 / 125
  have hs : 0 < s := by norm_num [s]
  let X_oct : Finset (EuclideanSpace ℝ (Fin 3)) :=
    Finset.univ.map ⟨octMap s, octMap_injective hs⟩
  have hcard : X_oct.card = 6 := by simp [X_oct]
  have hge_ground : groundEnergy 3 lennardJones 6 ≤ clusterEnergy lennardJones X_oct := by
    simpa only [hcard] using groundEnergy_le_clusterEnergy isRuelleStable_lennardJones_three X_oct
  have hle_stab : -groundEnergy 3 lennardJones 6 / (6 : ℝ) ≤ stabilityConst 3 lennardJones :=
    neg_groundEnergy_div_le_stabilityConst (by decide) isRuelleStable_lennardJones_three (by decide)
  have hoct_val : (211867 : ℝ) / 100000 ≤ -clusterEnergy lennardJones X_oct / (6 : ℝ) := by
    rw [clusterEnergy_octahedron s hs]
    norm_num [s]
  linarith

end LennardJonesThree

end PaperLib.PotentialTheory.PairPotential
