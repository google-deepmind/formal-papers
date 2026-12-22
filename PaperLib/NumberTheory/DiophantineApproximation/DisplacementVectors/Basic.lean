module

public import PaperLib.Analysis.Normed.SubmultiplicativeRay

import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet

/-!
# Displacement Vectors, Lattice Distance, and Arbitrary-Norm Best Approximations

Foundational definitions and generalized Dirichlet / best-approximation theory for an arbitrary
norm `N : Seminorm ℝ (Fin d → ℝ)` on $\mathbb{R}^d$:

- `TauCeti.ratVecSet`: rational vectors $\mathbb{Q}^d \subseteq \mathbb{R}^d$, common
  denominators, and irrational existence (`TauCeti.exists_not_mem_ratVecSet`).
- `TauCeti.latticeDist`: lattice distance $\langle u \rangle_N = \inf_{p \in \mathbb{Z}^d}
  N(u - p)$, periodicity, scaling, continuity (`TauCeti.continuous_latticeDist`), attainment
  (`TauCeti.exists_int_latticeDist_eq`), and positivity on irrational multiples.
- `TauCeti.minLatticeDist`: truncated minimum lattice distance $\inf_{1 \le q \le T} \langle q v
  \rangle_N$, attainment for $T \ge 1$, and antitonicity on $[1, \infty)$.
- `TauCeti.uniformDirichletSet`, `TauCeti.uniformDirichletConst`, `TauCeti.asympDirichletConst`:
  generalized Dirichlet theorem (`TauCeti.uniformDirichletConst_pos`,
  `TauCeti.uniformDirichletConst_mem`), infinitely many solutions, and
  $\gamma_N^{\mathrm{asymp}} \le \gamma_N$.
- `TauCeti.IsBestApproxSeq`, `TauCeti.shortDisplacement`, `TauCeti.longDisplacement`: existence
  and uniqueness of best approximations, scaling invariance, $N(\alpha_n(v)) < N(\beta_n(v)) \le
  \gamma_N$, and concrete witnesses on `Fin 2 → ℝ`.

## Main declarations

- `TauCeti.ratVecSet`, `TauCeti.mem_ratVecSet_iff_exists_nat_smul`,
  `TauCeti.exists_not_mem_ratVecSet`
- `TauCeti.latticeDist`, `TauCeti.continuous_latticeDist`, `TauCeti.exists_int_latticeDist_eq`,
  `TauCeti.latticeDist_eq_zero_iff`, `TauCeti.latticeDist_pos_of_not_mem_ratVecSet`
- `TauCeti.minLatticeDist`, `TauCeti.exists_nat_minLatticeDist_eq`,
  `TauCeti.minLatticeDist_antitone`
- `TauCeti.uniformDirichletSet`, `TauCeti.uniformDirichletConst`, `TauCeti.asympDirichletConst`,
  `TauCeti.uniformDirichletConst_pos`, `TauCeti.uniformDirichletConst_mem`,
  `TauCeti.infinite_setOf_rpow_mul_latticeDist_le`,
  `TauCeti.asympDirichletConst_le_uniformDirichletConst`
- `TauCeti.IsBestApproxSeq`, `TauCeti.shortDisplacement`, `TauCeti.longDisplacement`,
  `TauCeti.exists_isBestApproxSeq`, `TauCeti.IsBestApproxSeq.den_eq`,
  `TauCeti.IsBestApproxSeq.eventually_num_eq`, `TauCeti.isBestApproxSeq_smul_iff`,
  `TauCeti.IsBestApproxSeq.norm_shortDisplacement_lt_longDisplacement`,
  `TauCeti.IsBestApproxSeq.norm_longDisplacement_le_uniformDirichletConst`

## References

* Alon Agin, *Constructing Displacement Vectors*, arXiv:2308.03049 (2023) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped NNReal

namespace TauCeti

/-! ### Section 1: Rational Vector Set -/

section RatVecSet

/-- The subset $\mathbb{Q}^d \subseteq \mathbb{R}^d$ of vectors with rational coordinates. -/
def ratVecSet (d : ℕ) : Set (Fin d → ℝ) := {v : Fin d → ℝ | ∀ i : Fin d, ∃ r : ℚ, v i = r}

/-- Definitional unfolding of `TauCeti.ratVecSet`. -/
theorem ratVecSet_def (d : ℕ) :
    ratVecSet d = {v : Fin d → ℝ | ∀ i : Fin d, ∃ r : ℚ, v i = r} := rfl

/-- Membership characterization of `TauCeti.ratVecSet`. -/
theorem mem_ratVecSet_iff (d : ℕ) (v : Fin d → ℝ) :
    v ∈ ratVecSet d ↔ ∀ i : Fin d, ∃ r : ℚ, v i = r := Iff.rfl

/-- In dimension zero, every vector is rational. -/
theorem ratVecSet_zero : ratVecSet 0 = Set.univ := by ext v; simp [mem_ratVecSet_iff]

/-- The zero vector belongs to `TauCeti.ratVecSet d`. -/
theorem zero_mem_ratVecSet (d : ℕ) : (0 : Fin d → ℝ) ∈ ratVecSet d := fun _ ↦ ⟨0, by simp⟩

/-- Every integer vector belongs to `TauCeti.ratVecSet d`. -/
theorem intCast_mem_ratVecSet (d : ℕ) (p : Fin d → ℤ) :
    (fun i ↦ (p i : ℝ)) ∈ ratVecSet d := fun i ↦ ⟨p i, by simp⟩

/-- A vector $v \in \mathbb{R}^d$ lies in `ratVecSet d` iff `q • v` is integral for some `1 ≤ q`. -/
theorem mem_ratVecSet_iff_exists_nat_smul {d : ℕ} {v : Fin d → ℝ} :
    v ∈ ratVecSet d ↔ ∃ q : ℕ, 1 ≤ q ∧ ∃ p : Fin d → ℤ, (q : ℝ) • v = fun i ↦ (p i : ℝ) := by
  constructor
  · intro hv; choose r hr using hv
    let q : ℕ := ∏ j : Fin d, (r j).den
    refine ⟨q, Finset.prod_pos fun j _ ↦ (r j).den_pos,
      fun i ↦ (∏ j ∈ Finset.univ.erase i, ((r j).den : ℤ)) * (r i).num, ?_⟩
    ext i
    have hsplit : q = (∏ j ∈ Finset.univ.erase i, (r j).den) * (r i).den := by
      dsimp [q]
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (r j).den) (Finset.mem_univ i), mul_comm]
    have hden : ((r i).den : ℝ) * (r i : ℝ) = (r i).num := by exact_mod_cast (r i).den_mul_eq_num
    simp only [Pi.smul_apply, smul_eq_mul, hr i, hsplit]; push_cast; rw [mul_assoc, hden]
  · rintro ⟨q, hq, p, hqp⟩ i
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hi := congr_fun hqp i; simp only [Pi.smul_apply, smul_eq_mul] at hi
    refine ⟨(p i : ℚ) / (q : ℚ), ?_⟩; push_cast; exact (eq_div_iff hq_ne).mpr (by linarith)

/-- In positive dimension $d \ge 1$, there exists an irrational vector outside `ratVecSet d`. -/
theorem exists_not_mem_ratVecSet (d : ℕ) [NeZero d] : ∃ v : Fin d → ℝ, v ∉ ratVecSet d :=
  ⟨fun _ ↦ Real.sqrt 2, fun h ↦ by obtain ⟨r, hr⟩ := h 0; exact irrational_sqrt_two ⟨r, hr.symm⟩⟩

end RatVecSet

/-! ### Section 2: Lattice Distance -/

section LatticeDist

private lemma seminorm_le_sum_norm {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (x : Fin d → ℝ) :
    N x ≤ (∑ i : Fin d, N (Pi.single i (1 : ℝ))) * ‖x‖ := by
  have hx : x = ∑ i : Fin d, x i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  calc N x = N (∑ i : Fin d, x i • Pi.single i (1 : ℝ)) := by conv_lhs => rw [hx]
    _ ≤ ∑ i : Fin d, N (x i • Pi.single i (1 : ℝ)) :=
        Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) _ _
    _ = ∑ i : Fin d, |x i| * N (Pi.single i (1 : ℝ)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin d, ‖x‖ * N (Pi.single i (1 : ℝ)) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (norm_le_pi_norm x i) (apply_nonneg N _)
    _ = (∑ i : Fin d, N (Pi.single i (1 : ℝ))) * ‖x‖ := by rw [← Finset.mul_sum, mul_comm]

private lemma exists_pos_le_le_norm {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)} (hN : N.IsDefinite) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : Fin d → ℝ, c * ‖x‖ ≤ N x ∧ N x ≤ C * ‖x‖ :=
  Seminorm.exists_pos_le_le (Seminorm.isDefinite_normSeminorm ℝ (Fin d → ℝ)) hN

/-- Lattice distance $\langle u \rangle_N = \inf_{p \in \mathbb{Z}^d} N(u - p)$ from
$u \in \mathbb{R}^d$ to $\mathbb{Z}^d$ with respect to `N`. -/
noncomputable def latticeDist {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (u : Fin d → ℝ) : ℝ :=
  sInf (Set.range fun p : Fin d → ℤ ↦ N (u - fun i ↦ (p i : ℝ)))

/-- Definitional unfolding of `TauCeti.latticeDist`. -/
theorem latticeDist_def {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (u : Fin d → ℝ) :
    latticeDist N u = sInf (Set.range fun p : Fin d → ℤ ↦ N (u - fun i ↦ (p i : ℝ))) := rfl

/-- The range defining `TauCeti.latticeDist` is bounded below by `0`. -/
theorem bddBelow_latticeDist_range {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (u : Fin d → ℝ) :
    BddBelow (Set.range fun p : Fin d → ℤ ↦ N (u - fun i ↦ (p i : ℝ))) :=
  ⟨0, Set.forall_mem_range.mpr fun _ ↦ apply_nonneg N _⟩

/-- `TauCeti.latticeDist N u` is always nonnegative. -/
theorem latticeDist_nonneg {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (u : Fin d → ℝ) :
    0 ≤ latticeDist N u :=
  Real.sInf_nonneg (Set.forall_mem_range.mpr fun _ ↦ apply_nonneg N _)

/-- Every integer vector `p : Fin d → ℤ` gives `latticeDist N u ≤ N (u - p)`. -/
theorem latticeDist_le {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (u : Fin d → ℝ) (p : Fin d → ℤ) :
    latticeDist N u ≤ N (u - fun i ↦ (p i : ℝ)) :=
  csInf_le (bddBelow_latticeDist_range N u) ⟨p, rfl⟩

/-- The lattice distance satisfies `latticeDist N u ≤ N u`. -/
theorem latticeDist_le_apply {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (u : Fin d → ℝ) :
    latticeDist N u ≤ N u :=
  (latticeDist_le N u 0).trans_eq (by congr 1; ext i; simp)

/-- The lattice distance of `0` vanishes. -/
@[simp, grind =]
theorem latticeDist_zero {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) : latticeDist N 0 = 0 :=
  le_antisymm ((latticeDist_le_apply N 0).trans_eq (map_zero N)) (latticeDist_nonneg N 0)

/-- Every integer vector has lattice distance `0`. -/
@[simp]
theorem latticeDist_intCast {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (m : Fin d → ℤ) :
    latticeDist N (fun i ↦ (m i : ℝ)) = 0 :=
  le_antisymm ((latticeDist_le N _ m).trans_eq (by simp)) (latticeDist_nonneg N _)

/-- Negation invariance `latticeDist N (-u) = latticeDist N u`. -/
@[simp, grind =]
theorem latticeDist_neg {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (u : Fin d → ℝ) :
    latticeDist N (-u) = latticeDist N u := by
  have hle (x : Fin d → ℝ) : latticeDist N (-x) ≤ latticeDist N x := by
    refine le_csInf (Set.range_nonempty _) ?_; rintro _ ⟨p, rfl⟩
    refine (latticeDist_le N (-x) (-p)).trans_eq ?_
    rw [← map_neg_eq_map N]; congr 1; ext i; simp [sub_eq_add_neg, add_comm]
  exact le_antisymm (hle u) (by simpa using hle (-u))

/-- Integer-translation invariance `latticeDist N (u + m) = latticeDist N u`. -/
@[simp]
theorem latticeDist_add_intCast {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (u : Fin d → ℝ)
    (m : Fin d → ℤ) :
    latticeDist N (u + fun i ↦ (m i : ℝ)) = latticeDist N u := by
  have hle (x : Fin d → ℝ) (k : Fin d → ℤ) :
      latticeDist N (x + fun i ↦ (k i : ℝ)) ≤ latticeDist N x := by
    refine le_csInf (Set.range_nonempty _) ?_; rintro _ ⟨p, rfl⟩
    refine (latticeDist_le N _ (p + k)).trans_eq ?_
    congr 1; ext i; simp only [Pi.add_apply, Pi.sub_apply, Int.cast_add]; ring
  have hback := hle (u + fun i ↦ (m i : ℝ)) (-m)
  have hsum : (u + fun i ↦ (m i : ℝ)) + (fun i ↦ ((-m) i : ℝ)) = u := by ext i; simp
  exact le_antisymm (hle u m) (by rwa [hsum] at hback)

/-- Integer-subtraction invariance `latticeDist N (u - m) = latticeDist N u`. -/
@[simp]
theorem latticeDist_sub_intCast {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (u : Fin d → ℝ)
    (m : Fin d → ℤ) :
    latticeDist N (u - fun i ↦ (m i : ℝ)) = latticeDist N u := by
  have hsub : u - (fun i ↦ (m i : ℝ)) = u + fun i ↦ ((-m) i : ℝ) := by
    ext i; simp [sub_eq_add_neg]
  rw [hsub, latticeDist_add_intCast]

/-- Scaling the seminorm by `c : ℝ≥0` scales `TauCeti.latticeDist` by `c`. -/
@[simp, grind =]
theorem latticeDist_nnreal_smul {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (c : ℝ≥0)
    (u : Fin d → ℝ) :
    latticeDist (c • N) u = (c : ℝ) * latticeDist N u := by
  rcases eq_or_lt_of_le c.coe_nonneg with hc0 | hc_pos
  · obtain rfl : c = 0 := NNReal.coe_eq_zero.mp hc0.symm
    simp only [zero_smul, NNReal.coe_zero, zero_mul]
    exact le_antisymm ((latticeDist_le_apply 0 u).trans_eq rfl) (latticeDist_nonneg 0 u)
  · refine le_antisymm ?_ (le_csInf (Set.range_nonempty _) fun _ ⟨p, hp⟩ ↦ hp ▸ by
      simpa [NNReal.smul_def] using mul_le_mul_of_nonneg_left (latticeDist_le N u p) hc_pos.le)
    rw [← div_le_iff₀' hc_pos]
    refine le_csInf (Set.range_nonempty _) fun _ ⟨p, hp⟩ ↦ hp ▸ (div_le_iff₀' hc_pos).mpr ?_
    exact (latticeDist_le (c • N) u p).trans_eq (by simp [NNReal.smul_def])

/-- Scaling the seminorm by `c ≥ 0` scales `TauCeti.latticeDist` by `c`. -/
theorem latticeDist_smul_of_nonneg {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) {c : ℝ} (hc : 0 ≤ c)
    (u : Fin d → ℝ) : latticeDist (c.toNNReal • N) u = c * latticeDist N u := by
  rw [latticeDist_nnreal_smul, Real.coe_toNNReal c hc]

/-- Subadditivity of `TauCeti.latticeDist`. -/
theorem latticeDist_add_le {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (u v : Fin d → ℝ) :
    latticeDist N (u + v) ≤ latticeDist N u + latticeDist N v := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := exists_lt_of_csInf_lt
    (Set.range_nonempty _) (lt_add_of_pos_right (latticeDist N u) (half_pos hε))
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ := exists_lt_of_csInf_lt
    (Set.range_nonempty _) (lt_add_of_pos_right (latticeDist N v) (half_pos hε))
  have hsum : u + v - (fun i ↦ ((p + q) i : ℝ)) =
      (u - fun i ↦ (p i : ℝ)) + (v - fun i ↦ (q i : ℝ)) := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Int.cast_add]; ring
  calc latticeDist N (u + v) ≤ N (u + v - fun i ↦ ((p + q) i : ℝ)) := latticeDist_le N _ (p + q)
    _ ≤ N (u - fun i ↦ (p i : ℝ)) + N (v - fun i ↦ (q i : ℝ)) := hsum ▸ map_add_le_add N _ _
    _ ≤ latticeDist N u + latticeDist N v + ε := by linarith

/-- Lipschitz bound `|latticeDist N u - latticeDist N v| ≤ N (u - v)`. -/
theorem abs_latticeDist_sub_le {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (u v : Fin d → ℝ) :
    |latticeDist N u - latticeDist N v| ≤ N (u - v) := by
  have htri (a b : Fin d → ℝ) : latticeDist N a ≤ N (a - b) + latticeDist N b := by
    calc latticeDist N a = latticeDist N ((a - b) + b) := by simp
      _ ≤ latticeDist N (a - b) + latticeDist N b := latticeDist_add_le N (a - b) b
      _ ≤ N (a - b) + latticeDist N b := add_le_add_left (latticeDist_le_apply N _) _
  exact abs_sub_le_iff.mpr ⟨by linarith [htri u v], by linarith [htri v u, map_sub_rev N u v]⟩

/-- `TauCeti.latticeDist N` is continuous for every seminorm `N` on `Fin d → ℝ`. -/
@[continuity, fun_prop]
theorem continuous_latticeDist {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) :
    Continuous (latticeDist N) := by
  let C : ℝ := ∑ i : Fin d, N (Pi.single i (1 : ℝ))
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ apply_nonneg N _
  refine (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun u v ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal C hC]
  exact (abs_latticeDist_sub_le N u v).trans (seminorm_le_sum_norm N (u - v))

/-- For a definite seminorm `N`, `latticeDist N u` is attained at some `p : Fin d → ℤ`. -/
theorem exists_int_latticeDist_eq {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)} (hN : N.IsDefinite)
    (u : Fin d → ℝ) : ∃ p : Fin d → ℤ, latticeDist N u = N (u - fun i ↦ (p i : ℝ)) := by
  obtain ⟨c, _, hc, _, hle⟩ := exists_pos_le_le_norm hN
  let R : ℝ := (N u + 1) / c
  have hR_pos : 0 < R := div_pos (add_pos_of_nonneg_of_pos (apply_nonneg N u) one_pos) hc
  let B : ℤ := ⌈‖u‖ + R⌉
  let S : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-B) B
  have h0S : (0 : Fin d → ℤ) ∈ S := by
    rw [Fintype.mem_piFinset]; intro _; rw [Finset.mem_Icc]
    have hnn : (0 : ℤ) ≤ B := Int.ceil_nonneg (add_nonneg (norm_nonneg u) hR_pos.le)
    exact ⟨neg_nonpos.mpr hnn, hnn⟩
  obtain ⟨p₀, _, hp₀_min⟩ := Finset.exists_min_image S (fun p ↦ N (u - fun i ↦ (p i : ℝ))) ⟨0, h0S⟩
  refine ⟨p₀, le_antisymm (latticeDist_le N u p₀) (le_csInf (Set.range_nonempty _) ?_)⟩
  rintro _ ⟨p, rfl⟩
  by_cases hpS : p ∈ S
  · exact hp₀_min p hpS
  · rw [Fintype.mem_piFinset] at hpS; push Not at hpS; obtain ⟨i, hi⟩ := hpS
    have hB : ‖u‖ + R ≤ (B : ℝ) := Int.le_ceil _
    have hgt : ‖u‖ + R < |(p i : ℝ)| := by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
      rcases hi with hlt | hlt
      · have : (p i : ℝ) ≤ -(B : ℝ) - 1 := by exact_mod_cast (by omega : p i ≤ -B - 1)
        rw [abs_of_neg (by linarith [norm_nonneg u, hR_pos])]; linarith
      · have : (B : ℝ) + 1 ≤ (p i : ℝ) := by exact_mod_cast (by omega : B + 1 ≤ p i)
        rw [abs_of_nonneg (by linarith [norm_nonneg u, hR_pos])]; linarith
    have hui : |u i| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u i
    have htri := abs_sub_abs_le_abs_sub (p i : ℝ) (u i); rw [abs_sub_comm] at htri
    have hnorm : R < ‖u - fun j ↦ (p j : ℝ)‖ :=
      (by linarith : R < |u i - (p i : ℝ)|).trans_le
        (norm_le_pi_norm (u - fun j ↦ (p j : ℝ)) i)
    have hp_big : N u + 1 < N (u - fun j ↦ (p j : ℝ)) := by
      calc N u + 1 = c * R := by dsimp [R]; field_simp
        _ < c * ‖u - fun j ↦ (p j : ℝ)‖ := mul_lt_mul_of_pos_left hnorm hc
        _ ≤ N (u - fun j ↦ (p j : ℝ)) := (hle _).1
    have h0 : N (u - fun j ↦ ((0 : ℤ) : ℝ)) = N u := by congr 1; ext j; simp
    linarith [(hp₀_min 0 h0S).trans_eq h0]

/-- For a definite seminorm `N`, `latticeDist N u = 0` iff `u` is an integer vector. -/
theorem latticeDist_eq_zero_iff {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)} (hN : N.IsDefinite)
    (u : Fin d → ℝ) : latticeDist N u = 0 ↔ ∃ p : Fin d → ℤ, u = fun i ↦ (p i : ℝ) := by
  constructor
  · intro hz; obtain ⟨p, hp⟩ := exists_int_latticeDist_eq hN u
    rw [hz] at hp; exact ⟨p, sub_eq_zero.mp (hN _ hp.symm)⟩
  · rintro ⟨p, rfl⟩; simp

/-- If `v ∉ ratVecSet d` and `N` is definite, then `0 < latticeDist N ((q : ℝ) • v)` for
`q ≥ 1`. -/
theorem latticeDist_pos_of_not_mem_ratVecSet {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)}
    (hN : N.IsDefinite) {v : Fin d → ℝ} (hv : v ∉ ratVecSet d) {q : ℕ} (hq : 1 ≤ q) :
    0 < latticeDist N ((q : ℝ) • v) := by
  refine lt_of_le_of_ne (latticeDist_nonneg N _) fun h0 ↦ hv ?_
  obtain ⟨p, hp⟩ := (latticeDist_eq_zero_iff hN ((q : ℝ) • v)).mp h0.symm
  exact mem_ratVecSet_iff_exists_nat_smul.mpr ⟨q, hq, p, hp⟩

private lemma exists_pos_lower_int_ne_zero {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)}
    (hN : N.IsDefinite) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : Fin d → ℤ, m ≠ 0 → δ ≤ N (fun i ↦ (m i : ℝ)) := by
  obtain ⟨c, _, hc, _, hle⟩ := exists_pos_le_le_norm hN
  refine ⟨c, hc, fun m hm ↦ ?_⟩
  have hex : ∃ i : Fin d, m i ≠ 0 := by by_contra hall; push Not at hall; exact hm (funext hall)
  obtain ⟨i, hi⟩ := hex
  have hnorm : (1 : ℝ) ≤ ‖fun j ↦ (m j : ℝ)‖ :=
    (by exact_mod_cast Int.one_le_abs hi : (1 : ℝ) ≤ |(m i : ℝ)|).trans
      (norm_le_pi_norm (fun j ↦ (m j : ℝ)) i)
  exact (mul_one c).symm.trans_le ((mul_le_mul_of_nonneg_left hnorm hc.le).trans (hle _).1)

end LatticeDist

/-! ### Section 3: Minimum Lattice Distance -/

section MinLatticeDist

/-- Truncated minimum lattice distance
$\min_{1 \le q \le T} \langle q v \rangle_N = \inf \{ \langle q v \rangle_N \mid 1 \le q \le T \}$.
-/
noncomputable def minLatticeDist {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ)
    (T : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ T ∧ r = latticeDist N ((q : ℝ) • v)}

/-- Definitional unfolding of `TauCeti.minLatticeDist`. -/
theorem minLatticeDist_def {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ) (T : ℝ) :
    minLatticeDist N v T =
      sInf {r : ℝ | ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ T ∧ r = latticeDist N ((q : ℝ) • v)} := rfl

/-- The candidate set defining `TauCeti.minLatticeDist` is bounded below by `0`. -/
theorem bddBelow_minLatticeDist_set {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ)
    (T : ℝ) :
    BddBelow {r : ℝ | ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ T ∧ r = latticeDist N ((q : ℝ) • v)} :=
  ⟨0, by rintro _ ⟨q, _, _, rfl⟩; exact latticeDist_nonneg N _⟩

/-- For `1 ≤ T`, the candidate set defining `TauCeti.minLatticeDist` is nonempty. -/
theorem nonempty_minLatticeDist_set {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ)
    {T : ℝ} (hT : 1 ≤ T) :
    {r : ℝ | ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ T ∧ r = latticeDist N ((q : ℝ) • v)}.Nonempty :=
  ⟨latticeDist N v, 1, le_rfl, by simpa using hT, by simp⟩

/-- `TauCeti.minLatticeDist N v T` is nonnegative for all `T : ℝ`. -/
theorem minLatticeDist_nonneg {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ) (T : ℝ) :
    0 ≤ minLatticeDist N v T :=
  Real.sInf_nonneg (by rintro _ ⟨q, _, _, rfl⟩; exact latticeDist_nonneg N _)

/-- Any denominator `1 ≤ q ≤ T` bounds `TauCeti.minLatticeDist N v T` above by `⟨q v⟩_N`. -/
theorem minLatticeDist_le {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ) {T : ℝ}
    {q : ℕ} (hq1 : 1 ≤ q) (hqT : (q : ℝ) ≤ T) :
    minLatticeDist N v T ≤ latticeDist N ((q : ℝ) • v) :=
  csInf_le (bddBelow_minLatticeDist_set N v T) ⟨q, hq1, hqT, rfl⟩

/-- Below `1`, the candidate set is empty and `TauCeti.minLatticeDist` defaults to `0`. -/
theorem minLatticeDist_eq_zero_of_lt_one {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ)
    {T : ℝ} (hT : T < 1) : minLatticeDist N v T = 0 := by
  have hempty :
      {r : ℝ | ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ T ∧ r = latticeDist N ((q : ℝ) • v)} = ∅ := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨q, hq1, hqT, _⟩
    exact absurd hqT (not_le.mpr (lt_of_lt_of_le hT (by exact_mod_cast hq1)))
  rw [minLatticeDist_def, hempty, Real.sInf_empty]

/-- At `T = 1`, `minLatticeDist N v 1 = latticeDist N v`. -/
@[simp, grind =]
theorem minLatticeDist_one {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ) :
    minLatticeDist N v 1 = latticeDist N v := by
  refine le_antisymm (by simpa using minLatticeDist_le N v le_rfl le_rfl)
    (le_csInf (nonempty_minLatticeDist_set N v le_rfl) ?_)
  rintro _ ⟨q, hq1, hqT, rfl⟩
  have hq_le : q ≤ 1 := by exact_mod_cast hqT
  have hq : q = 1 := by omega
  subst hq; simp

/-- For `1 ≤ T`, `TauCeti.minLatticeDist N v T` is attained at some `1 ≤ q ≤ T`. -/
theorem exists_nat_minLatticeDist_eq {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ)
    {T : ℝ} (hT : 1 ≤ T) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ T ∧ minLatticeDist N v T = latticeDist N ((q : ℝ) • v) := by
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have h1S : 1 ∈ Finset.Icc 1 ⌊T⌋₊ :=
    Finset.mem_Icc.mpr ⟨le_rfl, (Nat.le_floor_iff hT0).mpr (by simpa using hT)⟩
  obtain ⟨q₀, hq₀S, hq₀_min⟩ :=
    Finset.exists_min_image (Finset.Icc 1 ⌊T⌋₊) (fun q ↦ latticeDist N ((q : ℝ) • v)) ⟨1, h1S⟩
  rw [Finset.mem_Icc] at hq₀S
  have hq₀T : (q₀ : ℝ) ≤ T := (Nat.le_floor_iff hT0).mp hq₀S.2
  refine ⟨q₀, hq₀S.1, hq₀T, le_antisymm (minLatticeDist_le N v hq₀S.1 hq₀T)
    (le_csInf (nonempty_minLatticeDist_set N v hT) ?_)⟩
  rintro _ ⟨q, hq1, hqT, rfl⟩
  exact hq₀_min q (Finset.mem_Icc.mpr ⟨hq1, (Nat.le_floor_iff hT0).mpr hqT⟩)

/-- `TauCeti.minLatticeDist N v` is antitone on `[1, ∞)`. -/
theorem minLatticeDist_antitone {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ) :
    AntitoneOn (minLatticeDist N v) (Set.Ici 1) := by
  intro T₁ hT₁ T₂ _ hle
  refine csInf_le_csInf (bddBelow_minLatticeDist_set N v T₂)
    (nonempty_minLatticeDist_set N v hT₁) ?_
  rintro r ⟨q, hq1, hqT, rfl⟩; exact ⟨q, hq1, hqT.trans hle, rfl⟩

/-- Monotonicity inequality `minLatticeDist N v T₂ ≤ minLatticeDist N v T₁` for `1 ≤ T₁ ≤ T₂`. -/
theorem minLatticeDist_le_of_le {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ)
    {T₁ T₂ : ℝ} (hT₁ : 1 ≤ T₁) (hle : T₁ ≤ T₂) :
    minLatticeDist N v T₂ ≤ minLatticeDist N v T₁ :=
  minLatticeDist_antitone N v hT₁ (hT₁.trans hle) hle

/-- Scaling the seminorm by `c : ℝ≥0` scales `TauCeti.minLatticeDist` by `c`. -/
@[simp, grind =]
theorem minLatticeDist_nnreal_smul {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (c : ℝ≥0)
    (v : Fin d → ℝ) (T : ℝ) : minLatticeDist (c • N) v T = (c : ℝ) * minLatticeDist N v T := by
  rcases lt_or_ge T 1 with hT | hT
  · simp [minLatticeDist_eq_zero_of_lt_one _ v hT]
  · obtain ⟨q₁, hq₁1, hq₁T, hmin₁⟩ := exists_nat_minLatticeDist_eq (c • N) v hT
    obtain ⟨q₀, hq₀1, hq₀T, hmin₀⟩ := exists_nat_minLatticeDist_eq N v hT
    refine le_antisymm ?_ ?_
    · calc minLatticeDist (c • N) v T ≤ latticeDist (c • N) ((q₀ : ℝ) • v) :=
          minLatticeDist_le (c • N) v hq₀1 hq₀T
        _ = (c : ℝ) * minLatticeDist N v T := by rw [latticeDist_nnreal_smul, ← hmin₀]
    · calc (c : ℝ) * minLatticeDist N v T ≤ (c : ℝ) * latticeDist N ((q₁ : ℝ) • v) :=
          mul_le_mul_of_nonneg_left (minLatticeDist_le N v hq₁1 hq₁T) c.coe_nonneg
        _ = minLatticeDist (c • N) v T := by rw [← latticeDist_nnreal_smul, ← hmin₁]

/-- Scaling the seminorm by `c ≥ 0` scales `TauCeti.minLatticeDist` by `c`. -/
theorem minLatticeDist_smul_of_nonneg {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) {c : ℝ} (hc : 0 ≤ c)
    (v : Fin d → ℝ) (T : ℝ) : minLatticeDist (c.toNNReal • N) v T = c * minLatticeDist N v T := by
  rw [minLatticeDist_nnreal_smul, Real.coe_toNNReal c hc]

end MinLatticeDist

/-! ### Section 4: Uniform and Asymptotic Dirichlet Constants -/

section DirichletConstants

/-- Admissible uniform Dirichlet bounds $\gamma > 0$ for `N` on $\mathbb{R}^d$: every
$v \in \mathbb{R}^d$ and $T > 1$ admit $1 \le q \le T$ with
$T^{1/d} \langle q v \rangle_N \le \gamma$. -/
def uniformDirichletSet {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) : Set ℝ :=
  {γ : ℝ | 0 < γ ∧ ∀ v : Fin d → ℝ, ∀ T : ℝ, 1 < T →
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ T ∧ T ^ (1 / (d : ℝ)) * latticeDist N ((q : ℝ) • v) ≤ γ}

/-- Definitional unfolding of `TauCeti.uniformDirichletSet`. -/
theorem uniformDirichletSet_def {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) :
    uniformDirichletSet N = {γ : ℝ | 0 < γ ∧ ∀ v : Fin d → ℝ, ∀ T : ℝ, 1 < T →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ T ∧
        T ^ (1 / (d : ℝ)) * latticeDist N ((q : ℝ) • v) ≤ γ} := rfl

/-- Membership characterization of `TauCeti.uniformDirichletSet`. -/
theorem mem_uniformDirichletSet_iff {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (γ : ℝ) :
    γ ∈ uniformDirichletSet N ↔ 0 < γ ∧ ∀ v : Fin d → ℝ, ∀ T : ℝ, 1 < T →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ T ∧
        T ^ (1 / (d : ℝ)) * latticeDist N ((q : ℝ) • v) ≤ γ := Iff.rfl

/-- The **uniform Dirichlet constant** $\gamma_N$ of a seminorm `N` on $\mathbb{R}^d$. -/
noncomputable def uniformDirichletConst {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) : ℝ :=
  sInf (uniformDirichletSet N)

/-- Definitional unfolding of `TauCeti.uniformDirichletConst`. -/
theorem uniformDirichletConst_def {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) :
    uniformDirichletConst N = sInf (uniformDirichletSet N) := rfl

/-- `TauCeti.uniformDirichletSet N` is bounded below by `0`. -/
theorem bddBelow_uniformDirichletSet {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) :
    BddBelow (uniformDirichletSet N) := ⟨0, fun _ h ↦ h.1.le⟩

/-- `TauCeti.uniformDirichletConst N` is always nonnegative. -/
theorem uniformDirichletConst_nonneg {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) :
    0 ≤ uniformDirichletConst N := Real.sInf_nonneg fun _ h ↦ h.1.le

/-- Any element of `TauCeti.uniformDirichletSet N` bounds `TauCeti.uniformDirichletConst N`. -/
theorem uniformDirichletConst_le_of_mem {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)} {γ : ℝ}
    (hγ : γ ∈ uniformDirichletSet N) : uniformDirichletConst N ≤ γ :=
  csInf_le (bddBelow_uniformDirichletSet N) hγ

private lemma simultaneous_dirichlet_norm_mem {d : ℕ} [NeZero d] (v : Fin d → ℝ)
    {T : ℝ} (hT : 1 < T) :
    ∃ (q : ℕ) (p : Fin d → ℤ), 1 ≤ q ∧ (q : ℝ) ≤ T ∧
      ‖(q : ℝ) • v - fun i ↦ (p i : ℝ)‖ ≤ (T ^ (1 / (d : ℝ)))⁻¹ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hQ : 1 < T ^ (1 / (d : ℝ)) := Real.one_lt_rpow hT (one_div_pos.mpr hd_pos)
  obtain ⟨x, y, hy_pos, hy_le, hx⟩ := simultaneous_dirichlet v hQ
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hy_pos.le
  have hQ_pow : (T ^ (1 / (d : ℝ))) ^ Fintype.card (Fin d) = T := by
    rw [Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hT.le),
      one_div_mul_cancel hd_pos.ne', Real.rpow_one]
  refine ⟨q, x, by exact_mod_cast hy_pos, hy_le.trans_eq (by simpa using hQ_pow),
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_⟩
  simpa [Real.norm_eq_abs, abs_sub_comm, mul_comm] using hx i

/-- For `d ≥ 1`, `TauCeti.uniformDirichletSet N` is nonempty for every seminorm `N`. -/
theorem uniformDirichletSet_nonempty {d : ℕ} [NeZero d] (N : Seminorm ℝ (Fin d → ℝ)) :
    (uniformDirichletSet N).Nonempty := by
  let S₀ : ℝ := ∑ i : Fin d, N (Pi.single i (1 : ℝ))
  have hS₀_nn : 0 ≤ S₀ := Finset.sum_nonneg fun _ _ ↦ apply_nonneg N _
  refine ⟨S₀ + 1, by linarith, fun v T hT ↦ ?_⟩
  obtain ⟨q, p, hq1, hqT, hnorm⟩ := simultaneous_dirichlet_norm_mem v hT
  have hQ_pos : 0 < T ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos (zero_lt_one.trans hT) _
  have hN_le : latticeDist N ((q : ℝ) • v) ≤ (S₀ + 1) * (T ^ (1 / (d : ℝ)))⁻¹ := by
    calc latticeDist N ((q : ℝ) • v) ≤ N ((q : ℝ) • v - fun i ↦ (p i : ℝ)) := latticeDist_le N _ p
      _ ≤ S₀ * ‖(q : ℝ) • v - fun i ↦ (p i : ℝ)‖ := seminorm_le_sum_norm N _
      _ ≤ (S₀ + 1) * (T ^ (1 / (d : ℝ)))⁻¹ :=
          mul_le_mul (by linarith) hnorm (norm_nonneg _) (by linarith)
  exact ⟨q, hq1, hqT, (mul_le_mul_of_nonneg_left hN_le hQ_pos.le).trans_eq
    (by field_simp [hQ_pos.ne'])⟩

/-- For `normSeminorm ℝ (Fin d → ℝ)` in dimension `d ≥ 1`, `uniformDirichletConst ≤ 1`. -/
theorem uniformDirichletConst_normSeminorm_le_one (d : ℕ) [NeZero d] :
    uniformDirichletConst (normSeminorm ℝ (Fin d → ℝ)) ≤ 1 := by
  refine uniformDirichletConst_le_of_mem ⟨one_pos, fun v T hT ↦ ?_⟩
  obtain ⟨q, p, hq1, hqT, hnorm⟩ := simultaneous_dirichlet_norm_mem v hT
  have hQ_pos : 0 < T ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos (zero_lt_one.trans hT) _
  refine ⟨q, hq1, hqT, ?_⟩
  exact (mul_le_mul_of_nonneg_left ((latticeDist_le _ _ p).trans hnorm) hQ_pos.le).trans_eq
    (mul_inv_cancel₀ hQ_pos.ne')

private lemma half_le_abs_half_sub_int (m : ℤ) : (1 / 2 : ℝ) ≤ |(1 / 2 : ℝ) - m| := by
  rcases le_or_gt m 0 with hm0 | hm1
  · have hmR : (m : ℝ) ≤ 0 := Int.cast_nonpos.mpr hm0
    rw [abs_of_nonneg (by linarith)]; linarith
  · have hmR : (1 : ℝ) ≤ m := (by exact_mod_cast hm1)
    rw [abs_of_nonpos (by linarith)]; linarith

/-- For `d ≥ 1` and a definite seminorm `N`, `0 < uniformDirichletConst N`. -/
theorem uniformDirichletConst_pos {d : ℕ} [NeZero d] {N : Seminorm ℝ (Fin d → ℝ)}
    (hN : N.IsDefinite) : 0 < uniformDirichletConst N := by
  obtain ⟨c, _, hc, _, hle⟩ := exists_pos_le_le_norm hN
  let v : Fin d → ℝ := Pi.single 0 (1 / 2 : ℝ)
  have hv_dist : c / 2 ≤ latticeDist N v := by
    refine le_csInf (Set.range_nonempty _) fun _ ⟨p, hp⟩ ↦ hp ▸ ?_
    have hcoord : (1 / 2 : ℝ) ≤ |v 0 - (p 0 : ℝ)| := by
      simpa [v] using half_le_abs_half_sub_int (p 0)
    have hnorm := hcoord.trans (norm_le_pi_norm (v - fun i ↦ (p i : ℝ)) 0)
    exact (by ring : c / 2 = c * (1 / 2)).trans_le
      ((mul_le_mul_of_nonneg_left hnorm hc.le).trans (hle _).1)
  have hT_pos : 0 < (3 / 2 : ℝ) ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  refine (mul_pos hT_pos (half_pos hc)).trans_le
    (le_csInf (uniformDirichletSet_nonempty N) fun γ hγ ↦ ?_)
  obtain ⟨q, hq1, hqT, hbd⟩ := hγ.2 v (3 / 2 : ℝ) (by norm_num)
  have hq : q = 1 := by
    by_contra hne; have : (2 : ℝ) ≤ q := by exact_mod_cast (by omega : 2 ≤ q)
    linarith
  subst hq; simp only [Nat.cast_one, one_smul] at hbd
  exact (mul_le_mul_of_nonneg_left hv_dist hT_pos.le).trans hbd

private lemma uniformDirichletConst_le_of_tendsto_mul {d : ℕ} [NeZero d]
    (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ) {T : ℝ} (hT : 1 < T) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ T ∧
      T ^ (1 / (d : ℝ)) * latticeDist N ((q : ℝ) • v) ≤ uniformDirichletConst N := by
  have hT0 : 0 ≤ T := zero_le_one.trans hT.le
  let S : Finset ℕ := Finset.Icc 1 ⌊T⌋₊
  have h1S : 1 ∈ S := Finset.mem_Icc.mpr ⟨le_rfl, (Nat.le_floor_iff hT0).mpr (by simpa using hT.le)⟩
  obtain ⟨q₀, hq₀S, hq₀_min⟩ :=
    Finset.exists_min_image S (fun q ↦ latticeDist N ((q : ℝ) • v)) ⟨1, h1S⟩
  rw [Finset.mem_Icc] at hq₀S
  have hq₀T : (q₀ : ℝ) ≤ T := (Nat.le_floor_iff hT0).mp hq₀S.2
  refine ⟨q₀, hq₀S.1, hq₀T, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  obtain ⟨γ, hγ, hγ_lt⟩ := exists_lt_of_csInf_lt (uniformDirichletSet_nonempty N)
    (lt_add_of_pos_right (uniformDirichletConst N) hε)
  obtain ⟨q, hq1, hqT, hbd⟩ := hγ.2 v T hT
  have hqS : q ∈ S := Finset.mem_Icc.mpr ⟨hq1, (Nat.le_floor_iff hT0).mpr hqT⟩
  calc T ^ (1 / (d : ℝ)) * latticeDist N ((q₀ : ℝ) • v)
        ≤ T ^ (1 / (d : ℝ)) * latticeDist N ((q : ℝ) • v) :=
      mul_le_mul_of_nonneg_left (hq₀_min q hqS) (Real.rpow_nonneg hT0 _)
    _ ≤ γ := hbd
    _ ≤ uniformDirichletConst N + ε := hγ_lt.le

/-- Attainment of `TauCeti.uniformDirichletConst`:
`uniformDirichletConst N ∈ uniformDirichletSet N`. -/
theorem uniformDirichletConst_mem {d : ℕ} [NeZero d] {N : Seminorm ℝ (Fin d → ℝ)}
    (hN : N.IsDefinite) : uniformDirichletConst N ∈ uniformDirichletSet N :=
  ⟨uniformDirichletConst_pos hN, fun v _ hT ↦ uniformDirichletConst_le_of_tendsto_mul N v hT⟩

/-- Explicit quantitative uniform Dirichlet bound attained at `uniformDirichletConst N`. -/
theorem exists_nat_rpow_mul_latticeDist_le {d : ℕ} [NeZero d] {N : Seminorm ℝ (Fin d → ℝ)}
    (hN : N.IsDefinite) (v : Fin d → ℝ) {T : ℝ} (hT : 1 < T) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ T ∧
      T ^ (1 / (d : ℝ)) * latticeDist N ((q : ℝ) • v) ≤ uniformDirichletConst N :=
  (uniformDirichletConst_mem hN).2 v T hT

private lemma exists_nat_lt_latticeDist_of_pos {d : ℕ} [NeZero d] {N : Seminorm ℝ (Fin d → ℝ)}
    (hN : N.IsDefinite) (v : Fin d → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (uniformDirichletConst N / δ + 2) ^ d ∧
      (uniformDirichletConst N / δ + 2) * latticeDist N ((q : ℝ) • v) ≤
        uniformDirichletConst N := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hnn : 0 ≤ uniformDirichletConst N / δ := div_nonneg (uniformDirichletConst_nonneg N) hδ.le
  let A : ℝ := uniformDirichletConst N / δ + 2
  have hA_gt1 : 1 < A := by dsimp [A]; linarith
  let T : ℝ := A ^ d
  have hT_rpow : T ^ (1 / (d : ℝ)) = A := by
    dsimp [T]; rw [← Real.rpow_natCast A d, ← Real.rpow_mul (by linarith),
      mul_one_div_cancel hd_pos.ne', Real.rpow_one]
  have hlt1 : 1 < A ^ d := one_lt_pow₀ hA_gt1 (NeZero.ne d)
  obtain ⟨q, hq1, hqT, hbd⟩ := exists_nat_rpow_mul_latticeDist_le hN v hlt1
  rw [hT_rpow] at hbd; exact ⟨q, hq1, hqT, hbd⟩

/-- Infinitely many `q ≥ 1` satisfy `q ^ (1 / d) * latticeDist N ((q : ℝ) • v) ≤ γ_N`. -/
theorem infinite_setOf_rpow_mul_latticeDist_le {d : ℕ} [NeZero d]
    {N : Seminorm ℝ (Fin d → ℝ)} (hN : N.IsDefinite) (v : Fin d → ℝ) :
    {q : ℕ | 1 ≤ q ∧
      (q : ℝ) ^ (1 / (d : ℝ)) * latticeDist N ((q : ℝ) • v) ≤
        uniformDirichletConst N}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun M ↦ ?_
  by_cases hv : v ∈ ratVecSet d
  · obtain ⟨q₀, hq₀, p₀, hqp₀⟩ := mem_ratVecSet_iff_exists_nat_smul.mp hv
    refine ⟨(M + 1) * q₀, ⟨Nat.mul_pos M.succ_pos hq₀, ?_⟩,
      (Nat.lt_succ_self M).trans_le (Nat.le_mul_of_pos_right _ hq₀)⟩
    have hsmul : (((M + 1) * q₀ : ℕ) : ℝ) • v = fun i ↦ (((M + 1 : ℤ) * p₀ i : ℤ) : ℝ) := by
      ext i; have hi := congr_fun hqp₀ i; simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
      push_cast; rw [mul_assoc, hi]
    rw [hsmul, latticeDist_intCast, mul_zero]; exact uniformDirichletConst_nonneg N
  · obtain ⟨k₀, hk₀S, hk₀_min⟩ := Finset.exists_min_image (Finset.Icc 1 (max M 1))
      (fun k ↦ latticeDist N ((k : ℝ) • v)) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_right M 1⟩⟩
    let δ : ℝ := latticeDist N ((k₀ : ℝ) • v)
    have hδ_pos : 0 < δ := latticeDist_pos_of_not_mem_ratVecSet hN hv (Finset.mem_Icc.mp hk₀S).1
    obtain ⟨q, hq1, hqT, hbd⟩ := exists_nat_lt_latticeDist_of_pos hN v hδ_pos
    have hnn : 0 ≤ uniformDirichletConst N / δ :=
      div_nonneg (uniformDirichletConst_nonneg N) hδ_pos.le
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    have hT_rpow : ((uniformDirichletConst N / δ + 2) ^ d : ℝ) ^ (1 / (d : ℝ)) =
        uniformDirichletConst N / δ + 2 := by
      rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (by linarith),
        mul_one_div_cancel hd_pos.ne', Real.rpow_one]
    have hq_gt : M < q := by
      by_contra hle
      have hδ_le := hk₀_min q (Finset.mem_Icc.mpr ⟨hq1, (not_lt.mp hle).trans (le_max_left M 1)⟩)
      have hcontr : uniformDirichletConst N <
          (uniformDirichletConst N / δ + 2) * latticeDist N ((q : ℝ) • v) := by
        calc uniformDirichletConst N = (uniformDirichletConst N / δ) * δ := by
              field_simp [hδ_pos.ne']
          _ < (uniformDirichletConst N / δ + 2) * δ := mul_lt_mul_of_pos_right (by linarith) hδ_pos
          _ ≤ (uniformDirichletConst N / δ + 2) * latticeDist N ((q : ℝ) • v) :=
              mul_le_mul_of_nonneg_left hδ_le (by linarith)
      exact hcontr.not_ge hbd
    have hqrpow : (q : ℝ) ^ (1 / (d : ℝ)) ≤ uniformDirichletConst N / δ + 2 :=
      hT_rpow ▸ Real.rpow_le_rpow (Nat.cast_nonneg q) hqT (one_div_nonneg.mpr hd_pos.le)
    exact ⟨q, ⟨hq1, (mul_le_mul_of_nonneg_right hqrpow (latticeDist_nonneg N _)).trans hbd⟩, hq_gt⟩

/-- Scaling the seminorm by `c > 0` (`c : ℝ≥0`) scales `TauCeti.uniformDirichletConst` by `c`. -/
theorem uniformDirichletConst_nnreal_smul_of_pos {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ))
    {c : ℝ≥0} (hc : 0 < c) : uniformDirichletConst (c • N) = (c : ℝ) * uniformDirichletConst N := by
  have hcR : (0 : ℝ) < c := hc
  have hset : uniformDirichletSet (c • N) = (fun γ : ℝ ↦ (c : ℝ) * γ) '' uniformDirichletSet N := by
    ext γ; simp only [mem_uniformDirichletSet_iff, Set.mem_image, latticeDist_nnreal_smul]
    constructor
    · rintro ⟨hγ, h⟩; refine ⟨γ / c, ⟨div_pos hγ hcR, fun v T hT ↦ ?_⟩, by field_simp [hcR.ne']⟩
      obtain ⟨q, hq1, hqT, hbd⟩ := h v T hT
      refine ⟨q, hq1, hqT, (le_div_iff₀ hcR).mpr ?_⟩
      linarith [show T ^ (1 / (d : ℝ)) * latticeDist N ((q : ℝ) • v) * (c : ℝ) =
        T ^ (1 / (d : ℝ)) * ((c : ℝ) * latticeDist N ((q : ℝ) • v)) by ring]
    · rintro ⟨γ', ⟨hγ', h⟩, rfl⟩; refine ⟨mul_pos hcR hγ', fun v T hT ↦ ?_⟩
      obtain ⟨q, hq1, hqT, hbd⟩ := h v T hT
      exact ⟨q, hq1, hqT, (by ring :
        T ^ (1 / (d : ℝ)) * ((c : ℝ) * latticeDist N ((q : ℝ) • v)) =
          (c : ℝ) * (T ^ (1 / (d : ℝ)) * latticeDist N ((q : ℝ) • v))).trans_le
        (mul_le_mul_of_nonneg_left hbd hcR.le)⟩
  rw [uniformDirichletConst_def, uniformDirichletConst_def, hset]
  rcases Set.eq_empty_or_nonempty (uniformDirichletSet N) with hempty | hne
  · simp [hempty]
  · refine le_antisymm ?_ (le_csInf (hne.image _) fun _ ⟨γ, hγ, hge⟩ ↦ hge ▸
      mul_le_mul_of_nonneg_left (csInf_le (bddBelow_uniformDirichletSet N) hγ) hcR.le)
    rw [mul_comm, ← div_le_iff₀ hcR]
    refine le_csInf hne fun γ hγ ↦ (div_le_iff₀ hcR).mpr ?_; rw [mul_comm]
    exact csInf_le ⟨0, by rintro _ ⟨γ', hγ', rfl⟩; exact mul_nonneg hcR.le hγ'.1.le⟩ ⟨γ, hγ, rfl⟩

/-- Scaling the seminorm by `c > 0` (`c : ℝ`) scales `TauCeti.uniformDirichletConst` by `c`. -/
theorem uniformDirichletConst_smul_of_pos {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ))
    {c : ℝ} (hc : 0 < c) :
    uniformDirichletConst (c.toNNReal • N) = c * uniformDirichletConst N := by
  rw [uniformDirichletConst_nnreal_smul_of_pos N (Real.toNNReal_pos.mpr hc),
    Real.coe_toNNReal c hc.le]

/-- Upper boundedness guard along `atTop` for `T ↦ T ^ (1 / d) * minLatticeDist N v T`. -/
theorem isBoundedUnder_rpow_mul_minLatticeDist {d : ℕ} [NeZero d]
    (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ) :
    IsBoundedUnder (· ≤ ·) atTop (fun T : ℝ ↦ T ^ (1 / (d : ℝ)) * minLatticeDist N v T) := by
  refine isBoundedUnder_of ⟨uniformDirichletConst N, fun T ↦ ?_⟩
  rcases lt_trichotomy T 1 with hlt | rfl | hgt
  · rw [minLatticeDist_eq_zero_of_lt_one N v hlt, mul_zero]; exact uniformDirichletConst_nonneg N
  · rw [Real.one_rpow, one_mul, minLatticeDist_one]
    obtain ⟨q, hq1, hqT, hbd⟩ :=
      uniformDirichletConst_le_of_tendsto_mul N v (by norm_num : (1 : ℝ) < 3 / 2)
    have hq : q = 1 := by
      by_contra hne; have : (2 : ℝ) ≤ q := by exact_mod_cast (by omega : 2 ≤ q)
      linarith
    subst hq; simp only [Nat.cast_one, one_smul] at hbd
    exact (le_mul_of_one_le_left (latticeDist_nonneg N v)
      (Real.one_le_rpow (by norm_num) (by positivity))).trans hbd
  · obtain ⟨q, hq1, hqT, hbd⟩ := uniformDirichletConst_le_of_tendsto_mul N v hgt
    exact (mul_le_mul_of_nonneg_left (minLatticeDist_le N v hq1 hqT)
      (Real.rpow_nonneg (zero_le_one.trans hgt.le) _)).trans hbd

/-- Coboundedness guard along `atTop` for `T ↦ T ^ (1 / d) * minLatticeDist N v T`. -/
theorem isCoboundedUnder_rpow_mul_minLatticeDist {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ))
    (v : Fin d → ℝ) :
    IsCoboundedUnder (· ≤ ·) atTop (fun T : ℝ ↦ T ^ (1 / (d : ℝ)) * minLatticeDist N v T) :=
  IsCoboundedUnder.of_frequently_ge (Eventually.frequently ((eventually_ge_atTop (0 : ℝ)).mono
    fun T hT ↦ mul_nonneg (Real.rpow_nonneg hT _) (minLatticeDist_nonneg N v T)))

/-- For `d ≥ 1`, `0 ≤ limsup (fun T : ℝ ↦ T ^ (1 / d) * minLatticeDist N v T) atTop`. -/
theorem limsup_rpow_mul_minLatticeDist_nonneg {d : ℕ} [NeZero d]
    (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ) :
    0 ≤ limsup (fun T : ℝ ↦ T ^ (1 / (d : ℝ)) * minLatticeDist N v T) atTop :=
  le_limsup_of_frequently_le (Eventually.frequently ((eventually_ge_atTop (0 : ℝ)).mono
    fun T hT ↦ mul_nonneg (Real.rpow_nonneg hT _) (minLatticeDist_nonneg N v T)))
    (isBoundedUnder_rpow_mul_minLatticeDist N v)

/-- For `d ≥ 1`, `limsup (fun T : ℝ ↦ T ^ (1 / d) * minLatticeDist N v T) atTop ≤ γ_N`. -/
theorem limsup_rpow_mul_minLatticeDist_le_uniformDirichletConst {d : ℕ} [NeZero d]
    (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ) :
    limsup (fun T : ℝ ↦ T ^ (1 / (d : ℝ)) * minLatticeDist N v T) atTop ≤
      uniformDirichletConst N := by
  refine limsup_le_of_le (isCoboundedUnder_rpow_mul_minLatticeDist N v)
    ((eventually_gt_atTop (1 : ℝ)).mono fun T hT ↦ ?_)
  obtain ⟨q, hq1, hqT, hbd⟩ := uniformDirichletConst_le_of_tendsto_mul N v hT
  exact (mul_le_mul_of_nonneg_left (minLatticeDist_le N v hq1 hqT)
    (Real.rpow_nonneg (zero_le_one.trans hT.le) _)).trans hbd

/-- The **asymptotic Dirichlet constant**
$\gamma_N^{\mathrm{asymp}} := \sup_{v \in \mathbb{R}^d \setminus \mathbb{Q}^d}
\limsup_{T \to \infty} T^{1/d} \min_{1 \le q \le T} \langle q v \rangle_N$. -/
noncomputable def asympDirichletConst {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) : ℝ :=
  sSup {x : ℝ | ∃ v : Fin d → ℝ, v ∉ ratVecSet d ∧
    x = limsup (fun T : ℝ ↦ T ^ (1 / (d : ℝ)) * minLatticeDist N v T) atTop}

/-- Definitional unfolding of `TauCeti.asympDirichletConst`. -/
theorem asympDirichletConst_def {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) :
    asympDirichletConst N = sSup {x : ℝ | ∃ v : Fin d → ℝ, v ∉ ratVecSet d ∧
      x = limsup (fun T : ℝ ↦ T ^ (1 / (d : ℝ)) * minLatticeDist N v T) atTop} := rfl

private lemma neZero_of_not_mem_ratVecSet {d : ℕ} {v : Fin d → ℝ} (hv : v ∉ ratVecSet d) :
    NeZero d := ⟨fun h ↦ hv (by subst h; simp [ratVecSet_zero])⟩

/-- `TauCeti.asympDirichletConst N` is always nonnegative. -/
theorem asympDirichletConst_nonneg {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) :
    0 ≤ asympDirichletConst N := by
  refine Real.sSup_nonneg ?_; rintro _ ⟨v, hv, rfl⟩
  exact @limsup_rpow_mul_minLatticeDist_nonneg d (neZero_of_not_mem_ratVecSet hv) N v

/-- The set defining `TauCeti.asympDirichletConst N` is bounded above by `γ_N`. -/
theorem bddAbove_asympDirichletSet {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) :
    BddAbove {x : ℝ | ∃ v : Fin d → ℝ, v ∉ ratVecSet d ∧
      x = limsup (fun T : ℝ ↦ T ^ (1 / (d : ℝ)) * minLatticeDist N v T) atTop} := by
  refine ⟨uniformDirichletConst N, ?_⟩; rintro _ ⟨v, hv, rfl⟩
  exact @limsup_rpow_mul_minLatticeDist_le_uniformDirichletConst d
    (neZero_of_not_mem_ratVecSet hv) N v

/-- The asymptotic Dirichlet constant never exceeds the uniform Dirichlet constant:
$\gamma_N^{\mathrm{asymp}} \le \gamma_N$. -/
theorem asympDirichletConst_le_uniformDirichletConst {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) :
    asympDirichletConst N ≤ uniformDirichletConst N := by
  refine Real.sSup_le ?_ (uniformDirichletConst_nonneg N); rintro _ ⟨v, hv, rfl⟩
  exact @limsup_rpow_mul_minLatticeDist_le_uniformDirichletConst d
    (neZero_of_not_mem_ratVecSet hv) N v

end DirichletConstants

/-! ### Section 5: Best Approximation Sequences and Displacement Vectors -/

section BestApproxSeq

/-- A sequence `(q, p) : ℕ → ℕ × (Fin d → ℤ)` is a **best approximation sequence** for `v`
with respect to `N` if `q 0 = 1`, `q n < q (n + 1)`, `q (n + 1)` is the least positive integer
achieving strictly smaller lattice distance than `q n`, and each `p n` attains `⟨q n v⟩_N`. -/
def IsBestApproxSeq {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ)
    (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ) : Prop :=
  q 0 = 1 ∧ (∀ n : ℕ, q n < q (n + 1)) ∧
    (∀ n : ℕ, IsLeast {Q : ℕ | 1 ≤ Q ∧
      latticeDist N ((Q : ℝ) • v) < latticeDist N ((q n : ℝ) • v)} (q (n + 1))) ∧
    (∀ n : ℕ, N ((q n : ℝ) • v - fun i ↦ (p n i : ℝ)) = latticeDist N ((q n : ℝ) • v))

/-- Definitional unfolding of `TauCeti.IsBestApproxSeq`. -/
theorem isBestApproxSeq_def {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ)
    (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ) :
    IsBestApproxSeq N v q p =
      (q 0 = 1 ∧ (∀ n : ℕ, q n < q (n + 1)) ∧
        (∀ n : ℕ, IsLeast {Q : ℕ | 1 ≤ Q ∧
          latticeDist N ((Q : ℝ) • v) < latticeDist N ((q n : ℝ) • v)} (q (n + 1))) ∧
        (∀ n : ℕ, N ((q n : ℝ) • v - fun i ↦ (p n i : ℝ)) =
          latticeDist N ((q n : ℝ) • v))) := rfl

/-- Characterization of `TauCeti.IsBestApproxSeq`. -/
theorem isBestApproxSeq_iff {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ)
    (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ) :
    IsBestApproxSeq N v q p ↔
      q 0 = 1 ∧ (∀ n : ℕ, q n < q (n + 1)) ∧
        (∀ n : ℕ, IsLeast {Q : ℕ | 1 ≤ Q ∧
          latticeDist N ((Q : ℝ) • v) < latticeDist N ((q n : ℝ) • v)} (q (n + 1))) ∧
        (∀ n : ℕ, N ((q n : ℝ) • v - fun i ↦ (p n i : ℝ)) =
          latticeDist N ((q n : ℝ) • v)) := Iff.rfl

/-- Characterization of `TauCeti.IsBestApproxSeq` replacing `IsLeast` with `sInf` on `ℕ`. -/
theorem isBestApproxSeq_iff_sInf {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ)
    (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ) :
    IsBestApproxSeq N v q p ↔
      q 0 = 1 ∧ (∀ n : ℕ, q n < q (n + 1)) ∧
        (∀ n : ℕ, q (n + 1) = sInf {Q : ℕ | 1 ≤ Q ∧
          latticeDist N ((Q : ℝ) • v) < latticeDist N ((q n : ℝ) • v)}) ∧
        (∀ n : ℕ, N ((q n : ℝ) • v - fun i ↦ (p n i : ℝ)) =
          latticeDist N ((q n : ℝ) • v)) := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, fun n ↦ (h.2.2.1 n).csInf_eq.symm, h.2.2.2⟩,
    fun ⟨hq0, hlt, hsInf, hp⟩ ↦ ⟨hq0, hlt, fun n ↦ ?_, hp⟩⟩
  have hne : {Q : ℕ | 1 ≤ Q ∧
      latticeDist N ((Q : ℝ) • v) < latticeDist N ((q n : ℝ) • v)}.Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h0 : q (n + 1) = 0 := by simpa [hempty] using hsInf n
    have hpos : 0 < q (n + 1) := (Nat.zero_le (q n)).trans_lt (hlt n)
    omega
  rw [hsInf n]; exact isLeast_csInf hne

namespace IsBestApproxSeq

variable {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)} {v : Fin d → ℝ} {q : ℕ → ℕ} {p : ℕ → Fin d → ℤ}

/-- Initial denominator `q 0 = 1`. -/
theorem den_zero (h : IsBestApproxSeq N v q p) : q 0 = 1 := h.1

/-- Strict increase of consecutive denominators `q n < q (n + 1)`. -/
theorem den_lt_succ (h : IsBestApproxSeq N v q p) (n : ℕ) : q n < q (n + 1) := h.2.1 n

/-- Strict monotonicity of the denominator sequence `q`. -/
theorem strictMono_den (h : IsBestApproxSeq N v q p) : StrictMono q :=
  strictMono_nat_of_lt_succ h.den_lt_succ

/-- Every best approximation denominator satisfies `n + 1 ≤ q n`. -/
theorem den_ge_succ (h : IsBestApproxSeq N v q p) (n : ℕ) : n + 1 ≤ q n := by
  induction n with
  | zero => simp [h.den_zero]
  | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt (h.den_lt_succ k))

/-- Every best approximation denominator satisfies `1 ≤ q n`. -/
theorem one_le_den (h : IsBestApproxSeq N v q p) (n : ℕ) : 1 ≤ q n :=
  (Nat.le_add_left 1 n).trans (h.den_ge_succ n)

/-- The denominator sequence `q` diverges to `atTop`. -/
theorem tendsto_den_atTop (h : IsBestApproxSeq N v q p) : Tendsto q atTop atTop :=
  h.strictMono_den.tendsto_atTop

/-- `q (n + 1)` is the least denominator `Q ≥ 1` improving upon `⟨q n v⟩_N`. -/
theorem isLeast_den_succ (h : IsBestApproxSeq N v q p) (n : ℕ) :
    IsLeast {Q : ℕ | 1 ≤ Q ∧ latticeDist N ((Q : ℝ) • v) < latticeDist N ((q n : ℝ) • v)}
      (q (n + 1)) := h.2.2.1 n

/-- Strict decrease of consecutive lattice distances `⟨q (n + 1) v⟩_N < ⟨q n v⟩_N`. -/
theorem latticeDist_succ_lt (h : IsBestApproxSeq N v q p) (n : ℕ) :
    latticeDist N ((q (n + 1) : ℝ) • v) < latticeDist N ((q n : ℝ) • v) :=
  (h.isLeast_den_succ n).1.2

/-- Strict antitonicity of `n ↦ latticeDist N ((q n : ℝ) • v)`. -/
theorem strictAnti_latticeDist (h : IsBestApproxSeq N v q p) :
    StrictAnti (fun n : ℕ ↦ latticeDist N ((q n : ℝ) • v)) :=
  strictAnti_nat_of_succ_lt h.latticeDist_succ_lt

/-- Every lattice distance `⟨q n v⟩_N` along a best approximation sequence is strictly positive. -/
theorem latticeDist_pos (h : IsBestApproxSeq N v q p) (n : ℕ) :
    0 < latticeDist N ((q n : ℝ) • v) :=
  (latticeDist_nonneg N _).trans_lt (h.latticeDist_succ_lt n)

/-- Nearest integer vector attainment `N ((q n : ℝ) • v - p n) = ⟨q n v⟩_N`. -/
theorem norm_num_eq (h : IsBestApproxSeq N v q p) (n : ℕ) :
    N ((q n : ℝ) • v - fun i ↦ (p n i : ℝ)) = latticeDist N ((q n : ℝ) • v) := h.2.2.2 n

/-- On `[q n, q (n + 1))`, `minLatticeDist N v T = latticeDist N ((q n : ℝ) • v)`. -/
theorem minLatticeDist_eq (h : IsBestApproxSeq N v q p) {n : ℕ} {T : ℝ}
    (hlo : (q n : ℝ) ≤ T) (hhi : T < (q (n + 1) : ℝ)) :
    minLatticeDist N v T = latticeDist N ((q n : ℝ) • v) := by
  have h1q : (1 : ℝ) ≤ q n := by exact_mod_cast h.one_le_den n
  refine le_antisymm (minLatticeDist_le N v (h.one_le_den n) hlo)
    (le_csInf (nonempty_minLatticeDist_set N v (h1q.trans hlo)) ?_)
  rintro _ ⟨Q, hQ1, hQT, rfl⟩
  have hQ_lt : Q < q (n + 1) := by exact_mod_cast hQT.trans_lt hhi
  by_contra hlt; push Not at hlt
  exact hQ_lt.not_ge ((h.isLeast_den_succ n).2 ⟨hQ1, hlt⟩)

/-- Any vector admitting a best approximation sequence is irrational (`v ∉ ratVecSet d`). -/
theorem not_mem_ratVecSet (h : IsBestApproxSeq N v q p) : v ∉ ratVecSet d := by
  intro hv
  obtain ⟨Q₀, hQ₀, _, hQp₀⟩ := mem_ratVecSet_iff_exists_nat_smul.mp hv
  have hle : q (Q₀ + 1) ≤ Q₀ := (h.isLeast_den_succ Q₀).2 ⟨hQ₀, by
    rw [hQp₀, latticeDist_intCast]; exact h.latticeDist_pos Q₀⟩
  have hge : Q₀ + 2 ≤ q (Q₀ + 1) := h.den_ge_succ (Q₀ + 1)
  omega

/-- Any space admitting a best approximation sequence has positive dimension (`NeZero d`). -/
theorem neZero_dim (h : IsBestApproxSeq N v q p) : NeZero d :=
  neZero_of_not_mem_ratVecSet h.not_mem_ratVecSet

end IsBestApproxSeq

/-- Scaling the seminorm by `c > 0` (`c : ℝ≥0`) preserves best approximation sequences. -/
theorem isBestApproxSeq_nnreal_smul_iff {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) {c : ℝ≥0}
    (hc : 0 < c) (v : Fin d → ℝ) (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ) :
    IsBestApproxSeq (c • N) v q p ↔ IsBestApproxSeq N v q p := by
  have hcR : (0 : ℝ) < c := hc
  simp only [isBestApproxSeq_iff, latticeDist_nnreal_smul, mul_lt_mul_iff_right₀ hcR,
    smul_apply, NNReal.smul_def, smul_eq_mul, mul_eq_mul_left_iff, hcR.ne', or_false]

/-- Scaling the seminorm by `c > 0` (`c : ℝ`) preserves best approximation sequences. -/
theorem isBestApproxSeq_smul_iff {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) {c : ℝ} (hc : 0 < c)
    (v : Fin d → ℝ) (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ) :
    IsBestApproxSeq (c.toNNReal • N) v q p ↔ IsBestApproxSeq N v q p :=
  isBestApproxSeq_nnreal_smul_iff N (Real.toNNReal_pos.mpr hc) v q p

/-- Negating `(v, p)` preserves `TauCeti.IsBestApproxSeq`. -/
theorem isBestApproxSeq_neg_iff {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ)
    (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ) :
    IsBestApproxSeq N (-v) q (-p) ↔ IsBestApproxSeq N v q p := by
  simp only [isBestApproxSeq_iff, smul_neg, latticeDist_neg]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun n ↦ ?_
  have hnorm : N (-((q n : ℝ) • v) - fun i ↦ ((-p) n i : ℝ)) =
      N ((q n : ℝ) • v - fun i ↦ (p n i : ℝ)) := by
    rw [← map_neg_eq_map N]; congr 1; ext i; simp [sub_eq_add_neg, add_comm]
  rw [hnorm]

/-- Shifting `v` by an integer vector `m` shifts numerators by `n ↦ p n + q n • m`. -/
theorem isBestApproxSeq_add_intCast_iff {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ)
    (m : Fin d → ℤ) (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ) :
    IsBestApproxSeq N (v + fun i ↦ (m i : ℝ)) q (fun n i ↦ p n i + (q n : ℤ) * m i) ↔
      IsBestApproxSeq N v q p := by
  have hdist (Q : ℕ) :
      latticeDist N ((Q : ℝ) • (v + fun i ↦ (m i : ℝ))) = latticeDist N ((Q : ℝ) • v) := by
    have hsplit : (Q : ℝ) • (v + fun i ↦ (m i : ℝ)) =
        (Q : ℝ) • v + fun i ↦ (((Q : ℤ) * m i : ℤ) : ℝ) := by
      ext i; simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]; push_cast; ring
    rw [hsplit, latticeDist_add_intCast]
  have hnorm (n : ℕ) :
      N ((q n : ℝ) • (v + fun i ↦ (m i : ℝ)) -
          fun i ↦ ((p n i + (q n : ℤ) * m i : ℤ) : ℝ)) =
        N ((q n : ℝ) • v - fun i ↦ (p n i : ℝ)) := by
    congr 1; ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    push_cast; ring
  simp only [isBestApproxSeq_iff, hdist, hnorm]

/-- **Existence of best approximation sequences**: every irrational vector $v \in \mathbb{R}^d
\setminus \mathbb{Q}^d$ admits a best approximation sequence `(q, p)` with respect to any definite
seminorm `N`. -/
theorem exists_isBestApproxSeq {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)} (hN : N.IsDefinite)
    {v : Fin d → ℝ} (hv : v ∉ ratVecSet d) :
    ∃ (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ), IsBestApproxSeq N v q p := by
  classical
  have hne : NeZero d := neZero_of_not_mem_ratVecSet hv
  have hstep : ∀ Q : ℕ, 1 ≤ Q → ∃ Q' : ℕ, IsLeast {R : ℕ | 1 ≤ R ∧
      latticeDist N ((R : ℝ) • v) < latticeDist N ((Q : ℝ) • v)} Q' := by
    intro Q hQ
    have hpos : 0 < latticeDist N ((Q : ℝ) • v) := latticeDist_pos_of_not_mem_ratVecSet hN hv hQ
    obtain ⟨Q', hQ'1, _, hbd⟩ := @exists_nat_lt_latticeDist_of_pos d hne N hN v
      (latticeDist N ((Q : ℝ) • v)) hpos
    have hlt_Q' : latticeDist N ((Q' : ℝ) • v) < latticeDist N ((Q : ℝ) • v) := by
      have hmul_nn : 0 ≤ uniformDirichletConst N / latticeDist N ((Q : ℝ) • v) + 2 := by
        have := div_nonneg (@uniformDirichletConst_nonneg d N) hpos.le; positivity
      refine lt_of_mul_lt_mul_left ?_ hmul_nn
      calc (uniformDirichletConst N / latticeDist N ((Q : ℝ) • v) + 2) *
              latticeDist N ((Q' : ℝ) • v) ≤ uniformDirichletConst N := hbd
        _ = (uniformDirichletConst N / latticeDist N ((Q : ℝ) • v)) *
              latticeDist N ((Q : ℝ) • v) := by field_simp [hpos.ne']
        _ < (uniformDirichletConst N / latticeDist N ((Q : ℝ) • v) + 2) *
              latticeDist N ((Q : ℝ) • v) := mul_lt_mul_of_pos_right (by linarith) hpos
    have hne_set : ∃ R : ℕ, 1 ≤ R ∧
        latticeDist N ((R : ℝ) • v) < latticeDist N ((Q : ℝ) • v) := ⟨Q', hQ'1, hlt_Q'⟩
    exact ⟨Nat.find hne_set, Nat.find_spec hne_set, fun R hR ↦ by
      by_contra hlt; exact Nat.find_min hne_set (not_le.mp hlt) hR⟩
  choose next hnext using fun Q : {Q : ℕ // 1 ≤ Q} ↦ hstep Q.val Q.property
  let qSub : ℕ → {Q : ℕ // 1 ≤ Q} := Nat.rec ⟨1, le_rfl⟩ (fun _ cur ↦ ⟨next cur, (hnext cur).1.1⟩)
  let q : ℕ → ℕ := fun n ↦ (qSub n).val
  have hleast : ∀ n : ℕ, IsLeast
      {R : ℕ | 1 ≤ R ∧ latticeDist N ((R : ℝ) • v) < latticeDist N ((q n : ℝ) • v)}
      (q (n + 1)) := fun n ↦ hnext (qSub n)
  have hlt : ∀ n : ℕ, q n < q (n + 1) := by
    intro n; induction n with
    | zero =>
      have h1 : 1 ≤ q 1 := (hleast 0).1.1
      have hne1 : q 1 ≠ 1 := fun h1eq ↦ by
        have hlt0 := (hleast 0).1.2; have hq0 : q 0 = 1 := rfl
        rw [Nat.zero_add, h1eq, hq0] at hlt0; exact lt_irrefl _ hlt0
      change 1 < q 1; omega
    | succ k _ =>
      have hlt_k2 := ((hleast (k + 1)).1.2).trans (hleast k).1.2
      exact lt_of_le_of_ne ((hleast k).2 ⟨(hleast (k + 1)).1.1, hlt_k2⟩) fun heq ↦
        lt_irrefl (latticeDist N ((q (k + 1) : ℝ) • v)) (heq ▸ (hleast (k + 1)).1.2)
  choose p hp using fun n : ℕ ↦ exists_int_latticeDist_eq hN ((q n : ℝ) • v)
  exact ⟨q, p, rfl, hlt, hleast, fun n ↦ (hp n).symm⟩

/-- **Uniqueness of denominators**: any two best approximation sequences for `v` with respect to
`N` have identical denominators `q₁ n = q₂ n` for all `n : ℕ`. -/
theorem IsBestApproxSeq.den_eq {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)} {v : Fin d → ℝ}
    {q₁ q₂ : ℕ → ℕ} {p₁ p₂ : ℕ → Fin d → ℤ}
    (h₁ : IsBestApproxSeq N v q₁ p₁) (h₂ : IsBestApproxSeq N v q₂ p₂) (n : ℕ) :
    q₁ n = q₂ n := by
  induction n with
  | zero => exact h₁.den_zero.trans h₂.den_zero.symm
  | succ k ih =>
    have hL₁ := h₁.isLeast_den_succ k; rw [ih] at hL₁; exact hL₁.unique (h₂.isLeast_den_succ k)

/-- The $n$th **short displacement vector** $\alpha_n(v) := q_n^{1/d}(q_n v - p_n)$. -/
noncomputable def shortDisplacement (d : ℕ) (v : Fin d → ℝ) (q : ℕ → ℕ)
    (p : ℕ → Fin d → ℤ) (n : ℕ) : Fin d → ℝ :=
  (q n : ℝ) ^ (1 / (d : ℝ)) • ((q n : ℝ) • v - fun i ↦ (p n i : ℝ))

/-- The $n$th **long displacement vector** $\beta_n(v) := q_{n+1}^{1/d}(q_n v - p_n)$. -/
noncomputable def longDisplacement (d : ℕ) (v : Fin d → ℝ) (q : ℕ → ℕ)
    (p : ℕ → Fin d → ℤ) (n : ℕ) : Fin d → ℝ :=
  (q (n + 1) : ℝ) ^ (1 / (d : ℝ)) • ((q n : ℝ) • v - fun i ↦ (p n i : ℝ))

/-- Definitional unfolding of `TauCeti.shortDisplacement`. -/
theorem shortDisplacement_def (d : ℕ) (v : Fin d → ℝ) (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ)
    (n : ℕ) :
    shortDisplacement d v q p n =
      (q n : ℝ) ^ (1 / (d : ℝ)) • ((q n : ℝ) • v - fun i ↦ (p n i : ℝ)) := rfl

/-- Definitional unfolding of `TauCeti.longDisplacement`. -/
theorem longDisplacement_def (d : ℕ) (v : Fin d → ℝ) (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ)
    (n : ℕ) :
    longDisplacement d v q p n =
      (q (n + 1) : ℝ) ^ (1 / (d : ℝ)) • ((q n : ℝ) • v - fun i ↦ (p n i : ℝ)) := rfl

/-- Coordinatewise evaluation of `TauCeti.shortDisplacement`. -/
@[simp, grind =]
theorem shortDisplacement_apply (d : ℕ) (v : Fin d → ℝ) (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ)
    (n : ℕ) (i : Fin d) :
    shortDisplacement d v q p n i = (q n : ℝ) ^ (1 / (d : ℝ)) * ((q n : ℝ) * v i - p n i) := rfl

/-- Coordinatewise evaluation of `TauCeti.longDisplacement`. -/
@[simp, grind =]
theorem longDisplacement_apply (d : ℕ) (v : Fin d → ℝ) (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ)
    (n : ℕ) (i : Fin d) :
    longDisplacement d v q p n i =
      (q (n + 1) : ℝ) ^ (1 / (d : ℝ)) * ((q n : ℝ) * v i - p n i) := rfl

/-- Negating `(v, p)` negates `TauCeti.shortDisplacement`. -/
@[simp, grind =]
theorem shortDisplacement_neg (d : ℕ) (v : Fin d → ℝ) (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ)
    (n : ℕ) : shortDisplacement d (-v) q (-p) n = -shortDisplacement d v q p n := by
  ext i; simp only [shortDisplacement_apply, Pi.neg_apply, Int.cast_neg]; ring

/-- Negating `(v, p)` negates `TauCeti.longDisplacement`. -/
@[simp, grind =]
theorem longDisplacement_neg (d : ℕ) (v : Fin d → ℝ) (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ)
    (n : ℕ) : longDisplacement d (-v) q (-p) n = -longDisplacement d v q p n := by
  ext i; simp only [longDisplacement_apply, Pi.neg_apply, Int.cast_neg]; ring

/-- Seminorm of `TauCeti.shortDisplacement`. -/
theorem seminorm_shortDisplacement {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ)
    (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ) (n : ℕ) :
    N (shortDisplacement d v q p n) =
      (q n : ℝ) ^ (1 / (d : ℝ)) * N ((q n : ℝ) • v - fun i ↦ (p n i : ℝ)) := by
  rw [shortDisplacement_def, map_smul_eq_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]

/-- Seminorm of `TauCeti.longDisplacement`. -/
theorem seminorm_longDisplacement {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ)
    (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ) (n : ℕ) :
    N (longDisplacement d v q p n) =
      (q (n + 1) : ℝ) ^ (1 / (d : ℝ)) * N ((q n : ℝ) • v - fun i ↦ (p n i : ℝ)) := by
  rw [longDisplacement_def, map_smul_eq_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]

/-- Lower coboundedness guard along `atTop` for `n ↦ N (β_n(v))`. -/
theorem isCoboundedUnder_norm_longDisplacement {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ))
    (v : Fin d → ℝ) (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ) :
    IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ N (longDisplacement d v q p n)) :=
  IsCoboundedUnder.of_frequently_ge
    (Eventually.frequently (Eventually.of_forall fun _ ↦ apply_nonneg N _))

namespace IsBestApproxSeq

variable {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)} {v : Fin d → ℝ} {q : ℕ → ℕ} {p : ℕ → Fin d → ℤ}

/-- At index `0`, `shortDisplacement d v q p 0 = v - p 0`. -/
theorem shortDisplacement_zero (h : IsBestApproxSeq N v q p) :
    shortDisplacement d v q p 0 = v - fun i ↦ (p 0 i : ℝ) := by
  simp [shortDisplacement_def, h.den_zero]

/-- Norm evaluation `N (α_n(v)) = q_n ^ (1 / d) * ⟨q_n v⟩_N`. -/
theorem norm_shortDisplacement_eq (h : IsBestApproxSeq N v q p) (n : ℕ) :
    N (shortDisplacement d v q p n) =
      (q n : ℝ) ^ (1 / (d : ℝ)) * latticeDist N ((q n : ℝ) • v) := by
  rw [seminorm_shortDisplacement, h.norm_num_eq]

/-- Norm evaluation `N (β_n(v)) = q_{n+1} ^ (1 / d) * ⟨q_n v⟩_N`. -/
theorem norm_longDisplacement_eq (h : IsBestApproxSeq N v q p) (n : ℕ) :
    N (longDisplacement d v q p n) =
      (q (n + 1) : ℝ) ^ (1 / (d : ℝ)) * latticeDist N ((q n : ℝ) • v) := by
  rw [seminorm_longDisplacement, h.norm_num_eq]

/-- Scaling relation `β_n(v) = (q_{n+1} / q_n) ^ (1 / d) • α_n(v)`. -/
theorem longDisplacement_eq_rpow_div_smul_shortDisplacement (h : IsBestApproxSeq N v q p)
    (n : ℕ) :
    longDisplacement d v q p n =
      ((q (n + 1) : ℝ) / (q n : ℝ)) ^ (1 / (d : ℝ)) • shortDisplacement d v q p n := by
  have hqn_pos : (0 : ℝ) < q n := by exact_mod_cast h.one_le_den n
  rw [longDisplacement_def, shortDisplacement_def, smul_smul,
    Real.div_rpow (Nat.cast_nonneg _) hqn_pos.le,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hqn_pos _).ne']

/-- Upper bound `N (β_n(v)) ≤ γ_N` for every `n : ℕ`. -/
theorem norm_longDisplacement_le_uniformDirichletConst (h : IsBestApproxSeq N v q p) (n : ℕ) :
    N (longDisplacement d v q p n) ≤ uniformDirichletConst N := by
  have hne : NeZero d := h.neZero_dim
  rw [h.norm_longDisplacement_eq]
  refine le_csInf (@uniformDirichletSet_nonempty d hne N) fun γ hγ ↦ ?_
  have hq2R : (2 : ℝ) ≤ q (n + 1) := by
    exact_mod_cast (by omega : 2 ≤ n + 1 + 1).trans (h.den_ge_succ (n + 1))
  have hdist_le (k : ℕ) :
      ((q (n + 1) : ℝ) - 1 / ((k : ℝ) + 2)) ^ (1 / (d : ℝ)) *
          latticeDist N ((q n : ℝ) • v) ≤ γ := by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hk_lt1 : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one hk_pos).mpr (by linarith)
    have hT_gt1 : 1 < (q (n + 1) : ℝ) - 1 / ((k : ℝ) + 2) := by linarith
    obtain ⟨Q, hQ1, hQT, hbd⟩ := hγ.2 v ((q (n + 1) : ℝ) - 1 / ((k : ℝ) + 2)) hT_gt1
    have hQT' : (Q : ℝ) < (q (n + 1) : ℝ) := hQT.trans_lt (by linarith [one_div_pos.mpr hk_pos])
    have hQ_lt : Q < q (n + 1) := by exact_mod_cast hQT'
    have hdist_Q : latticeDist N ((q n : ℝ) • v) ≤ latticeDist N ((Q : ℝ) • v) := by
      by_contra hlt; exact hQ_lt.not_ge ((h.isLeast_den_succ n).2 ⟨hQ1, not_le.mp hlt⟩)
    exact (mul_le_mul_of_nonneg_left hdist_Q
      (Real.rpow_nonneg (zero_le_one.trans hT_gt1.le) _)).trans hbd
  have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend_base :
      Tendsto (fun k : ℕ ↦ (q (n + 1) : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 (q (n + 1) : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (q (n + 1) : ℝ))).sub h0
  exact le_of_tendsto ((htend_base.rpow_const (Or.inl (by linarith))).mul_const _)
    (Eventually.of_forall hdist_le)

/-- Strict displacement comparison `N (α_n(v)) < N (β_n(v))` for every `n : ℕ`. -/
theorem norm_shortDisplacement_lt_longDisplacement (h : IsBestApproxSeq N v q p) (n : ℕ) :
    N (shortDisplacement d v q p n) < N (longDisplacement d v q p n) := by
  have hne : NeZero d := h.neZero_dim
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  rw [h.norm_shortDisplacement_eq, h.norm_longDisplacement_eq]
  have hrpow_lt := Real.rpow_lt_rpow (Nat.cast_nonneg (q n))
    (by exact_mod_cast h.den_lt_succ n : (q n : ℝ) < q (n + 1)) (one_div_pos.mpr hd_pos)
  exact mul_lt_mul_of_pos_right hrpow_lt (h.latticeDist_pos n)

/-- Upper boundedness guard along `atTop` for `n ↦ N (β_n(v))`. -/
theorem isBoundedUnder_norm_longDisplacement (h : IsBestApproxSeq N v q p) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ N (longDisplacement d v q p n)) :=
  isBoundedUnder_of ⟨uniformDirichletConst N, h.norm_longDisplacement_le_uniformDirichletConst⟩

/-- Along any best approximation sequence, `latticeDist N ((q n : ℝ) • v) → 0`. -/
theorem tendsto_latticeDist_zero (h : IsBestApproxSeq N v q p) :
    Tendsto (fun n : ℕ ↦ latticeDist N ((q n : ℝ) • v)) atTop (𝓝 0) := by
  have hne : NeZero d := h.neZero_dim
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have htend_rpow : Tendsto (fun n : ℕ ↦ (q (n + 1) : ℝ) ^ (1 / (d : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr hd_pos)).comp
      (tendsto_natCast_atTop_atTop.comp (h.tendsto_den_atTop.comp (tendsto_add_atTop_nat 1)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_const_nhds (x := uniformDirichletConst N)).div_atTop htend_rpow)
    (fun _ ↦ latticeDist_nonneg N _) (fun n ↦ ?_)
  have hqn1_pos : (0 : ℝ) < (q (n + 1) : ℝ) ^ (1 / (d : ℝ)) :=
    Real.rpow_pos_of_pos (by exact_mod_cast h.one_le_den (n + 1)) _
  refine (le_div_iff₀' hqn1_pos).mpr ?_
  rw [← h.norm_longDisplacement_eq n]; exact h.norm_longDisplacement_le_uniformDirichletConst n

/-- **Eventual uniqueness of numerators**: for a definite seminorm `N`, any two best
approximation sequences `(q₁, p₁)` and `(q₂, p₂)` for `v` have `p₁ n = p₂ n` eventually. -/
theorem eventually_num_eq (hN : N.IsDefinite) {q₁ q₂ : ℕ → ℕ} {p₁ p₂ : ℕ → Fin d → ℤ}
    (h₁ : IsBestApproxSeq N v q₁ p₁) (h₂ : IsBestApproxSeq N v q₂ p₂) :
    ∀ᶠ n : ℕ in atTop, p₁ n = p₂ n := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_lower_int_ne_zero hN
  refine ((h₁.tendsto_latticeDist_zero).eventually (gt_mem_nhds (half_pos hδ_pos))).mono
    fun n hn ↦ ?_
  by_contra hpne
  have hqeq : q₂ n = q₁ n := (h₁.den_eq h₂ n).symm
  have hvec : (fun i ↦ ((p₂ n - p₁ n) i : ℝ)) =
      ((q₁ n : ℝ) • v - fun i ↦ (p₁ n i : ℝ)) -
        ((q₂ n : ℝ) • v - fun i ↦ (p₂ n i : ℝ)) := by
    ext i; rw [hqeq]; simp only [Pi.sub_apply, Int.cast_sub, Pi.smul_apply, smul_eq_mul]; ring
  have hbound := hδ (p₂ n - p₁ n) (sub_ne_zero.mpr (Ne.symm hpne))
  have htri := hvec ▸ map_sub_le_add N ((q₁ n : ℝ) • v - fun i ↦ (p₁ n i : ℝ))
    ((q₂ n : ℝ) • v - fun i ↦ (p₂ n i : ℝ))
  rw [h₁.norm_num_eq n, h₂.norm_num_eq n, hqeq] at htri; linarith

end IsBestApproxSeq

end BestApproxSeq

/-! ### Section 6: Concrete `[Nontrivial]` Witnesses on `Fin 2 → ℝ` -/

section ConcreteWitnesses

/-- Concrete `[Nontrivial]` positive witness on `Fin 2 → ℝ` with `normSeminorm ℝ (Fin 2 → ℝ)`:
`v = fun _ ↦ √2` lies outside `ratVecSet 2`, admits a best approximation sequence `(q, p)`, and
satisfies `0 < γ ≤ 1` and `‖α_n(v)‖ < ‖β_n(v)‖ ≤ γ ≤ 1` for all `n : ℕ`. -/
theorem exists_not_mem_ratVecSet_and_isBestApproxSeq_finTwo :
    ∃ (v : Fin 2 → ℝ) (q : ℕ → ℕ) (p : ℕ → Fin 2 → ℤ),
      v ∉ ratVecSet 2 ∧ IsBestApproxSeq (normSeminorm ℝ (Fin 2 → ℝ)) v q p ∧
      0 < uniformDirichletConst (normSeminorm ℝ (Fin 2 → ℝ)) ∧
      uniformDirichletConst (normSeminorm ℝ (Fin 2 → ℝ)) ≤ 1 ∧
      ∀ n : ℕ,
        normSeminorm ℝ (Fin 2 → ℝ) (shortDisplacement 2 v q p n) <
          normSeminorm ℝ (Fin 2 → ℝ) (longDisplacement 2 v q p n) ∧
        normSeminorm ℝ (Fin 2 → ℝ) (longDisplacement 2 v q p n) ≤ 1 := by
  let N := normSeminorm ℝ (Fin 2 → ℝ)
  have hN : N.IsDefinite := Seminorm.isDefinite_normSeminorm ℝ (Fin 2 → ℝ)
  let v : Fin 2 → ℝ := fun _ ↦ Real.sqrt 2
  have hv : v ∉ ratVecSet 2 := fun h ↦ by
    obtain ⟨r, hr⟩ := h 0; exact irrational_sqrt_two ⟨r, hr.symm⟩
  obtain ⟨q, p, hqp⟩ := exists_isBestApproxSeq hN hv
  have hle1 : uniformDirichletConst N ≤ 1 := uniformDirichletConst_normSeminorm_le_one 2
  refine ⟨v, q, p, hv, hqp, uniformDirichletConst_pos hN, hle1, fun n ↦
    ⟨hqp.norm_shortDisplacement_lt_longDisplacement n,
     (hqp.norm_longDisplacement_le_uniformDirichletConst n).trans hle1⟩⟩

/-- Negative witness: the zero vector admits no best approximation sequence. -/
theorem not_isBestApproxSeq_zero {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (q : ℕ → ℕ)
    (p : ℕ → Fin d → ℤ) : ¬ IsBestApproxSeq N 0 q p :=
  fun h ↦ h.not_mem_ratVecSet (zero_mem_ratVecSet d)

end ConcreteWitnesses

end TauCeti
