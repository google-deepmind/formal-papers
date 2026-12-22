module

public import PaperLib.Geometry.SpherePacking.ClosedBallKissing

/-!
# Delsarte Trace-Free Symmetric Tensors and Linear Programming Bound

Develops Delsarte's trace-free symmetric `k`-tensor projection on `EuclideanSpace ℝ (Fin d)`,
partial matchings `partialMatchings` and their double-counting cardinality formula
`mul_card_partialMatchings`, trace-freeness (`sum_traceFreeTensor_update_eq_zero`), the
orthogonal Gegenbauer polynomial inner-product identity (`sum_traceFreeTensor_mul_traceFreeTensor`),
the Delsarte--Schoenberg positive semidefiniteness theorem (`sum_traceFreePoly_nonneg`,
`sum_normalizedTraceFreePoly_nonneg`), and the general Delsarte linear programming upper bound for
spherical codes with inner products at most `1 / 2` (`card_le_of_delsarte_poly`).

## Main declarations

- **Partial matchings and tensor coefficients**: `partialMatchings`, `partialMatchings_def`,
  `mem_partialMatchings_iff`, `partialMatchings_zero`, `mul_card_partialMatchings`,
  `traceFreeCoeff`, `traceFreeCoeff_def`, `traceFreeCoeff_zero`.
- **Trace-free symmetric tensors and Gegenbauer polynomials**: `traceFreeTensor`,
  `traceFreeTensor_def`, `traceFreeTensor_comp_perm`, `traceFreePoly`, `traceFreePoly_def`,
  `normalizedTraceFreePoly`, `normalizedTraceFreePoly_def`.
- **Trace-freeness, PSD theorem, and LP upper bound**: `sum_traceFreeTensor_update_eq_zero`,
  `sum_traceFreeTensor_mul_traceFreeTensor`, `sum_traceFreePoly_nonneg`,
  `traceFreePoly_eval_one_pos`, `sum_normalizedTraceFreePoly_nonneg`,
  `card_le_of_delsarte_poly`.

## References

* Andrew Mendelsohn, *Sum-Product Bounds & an Inequality for the Kissing Number in Dimension
  16*, arXiv:2303.03515 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace EuclideanGeometry

open scoped InnerProductSpace

/-! ### Partial matchings and trace-free tensor coefficients -/

section TraceFreeTensors

/-- The finite set of `r`-pairings (partial matchings of `r` pairwise disjoint `2`-element
subsets) on `S : Finset (Fin k)`. -/
def partialMatchings {k : ℕ} (S : Finset (Fin k)) (r : ℕ) :
    Finset (Finset (Finset (Fin k))) :=
  ((S.powersetCard 2).powersetCard r).filter fun M ↦
    ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p ∩ q = ∅

/-- Definitional unfolding of `partialMatchings`. -/
theorem partialMatchings_def {k : ℕ} (S : Finset (Fin k)) (r : ℕ) :
    partialMatchings S r = ((S.powersetCard 2).powersetCard r).filter fun M ↦
      ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p ∩ q = ∅ := rfl

/-- Membership characterization for `partialMatchings`. -/
@[simp, grind =]
theorem mem_partialMatchings_iff {k : ℕ} {S : Finset (Fin k)} {r : ℕ}
    {M : Finset (Finset (Fin k))} :
    M ∈ partialMatchings S r ↔
      M.card = r ∧ (∀ p ∈ M, p ⊆ S ∧ p.card = 2) ∧
        (M : Set (Finset (Fin k))).Pairwise Disjoint := by
  simp only [partialMatchings_def, Finset.mem_filter, Finset.mem_powersetCard, Set.Pairwise]
  exact ⟨fun ⟨⟨hs, hc⟩, hd⟩ ↦ ⟨hc, fun p hp ↦ Finset.mem_powersetCard.mp (hs hp),
    fun p hp q hq hpq ↦ Finset.disjoint_iff_inter_eq_empty.mpr (hd p hp q hq hpq)⟩,
    fun ⟨hc, hp, hd⟩ ↦ ⟨⟨fun p hm ↦ Finset.mem_powersetCard.mpr (hp p hm), hc⟩,
    fun p hm q hqm hpq ↦ Finset.disjoint_iff_inter_eq_empty.mp (hd hm hqm hpq)⟩⟩

@[simp, grind =]
theorem partialMatchings_zero {k : ℕ} (S : Finset (Fin k)) :
    partialMatchings S 0 = {∅} := by
  ext M; simp only [mem_partialMatchings_iff, Finset.card_eq_zero, Finset.mem_singleton]
  exact ⟨fun ⟨h, _, _⟩ ↦ h, by rintro rfl; simp⟩

private theorem mem_partialMatchings_insert {k : ℕ} {S : Finset (Fin k)} {r : ℕ}
    {M : Finset (Finset (Fin k))} {p : Finset (Fin k)}
    (hM : M ∈ partialMatchings S r) (hpS : p ⊆ S) (hp2 : p.card = 2)
    (hp_disj : Disjoint p (M.biUnion id)) :
    insert p M ∈ partialMatchings S (r + 1) := by
  rcases mem_partialMatchings_iff.mp hM with ⟨hcard, hMp, hMdisj⟩
  have hpM : p ∉ M := fun h ↦ by
    obtain ⟨x, hxp⟩ := Finset.card_pos.mp (by omega : 0 < p.card)
    exact Finset.disjoint_left.mp hp_disj hxp
      (Finset.mem_biUnion.mpr ⟨p, h, show x ∈ id p from hxp⟩)
  refine mem_partialMatchings_iff.mpr ⟨by rw [Finset.card_insert_of_notMem hpM, hcard], ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hqM <;> [exact ⟨hpS, hp2⟩; exact hMp q hqM]
  · rw [Finset.coe_insert]
    refine Set.Pairwise.insert hMdisj fun q hq _ ↦ ?_
    have hqd : Disjoint q p := Finset.disjoint_left.mpr fun x hxq hxp ↦
      Finset.disjoint_left.mp hp_disj hxp (Finset.mem_biUnion.mpr ⟨q, hq, show x ∈ id q from hxq⟩)
    exact ⟨hqd.symm, hqd⟩

private theorem erase_mem_partialMatchings {k : ℕ} {S : Finset (Fin k)} {r : ℕ}
    {M : Finset (Finset (Fin k))} {p : Finset (Fin k)}
    (hM : M ∈ partialMatchings S (r + 1)) (hpM : p ∈ M) :
    M.erase p ∈ partialMatchings (S \ p) r := by
  rcases mem_partialMatchings_iff.mp hM with ⟨hcard, hMp, hMdisj⟩
  refine mem_partialMatchings_iff.mpr ⟨by rw [Finset.card_erase_of_mem hpM, hcard]; omega, ?_,
    hMdisj.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))⟩
  intro q hq; have hqM := Finset.mem_of_mem_erase hq
  exact ⟨fun x hxq ↦ Finset.mem_sdiff.mpr ⟨(hMp q hqM).1 hxq,
    Finset.disjoint_left.mp (hMdisj hqM hpM (Finset.mem_erase.mp hq).1) hxq⟩, (hMp q hqM).2⟩

private theorem card_biUnion_of_mem_partialMatchings {k : ℕ} {S : Finset (Fin k)} {r : ℕ}
    {M : Finset (Finset (Fin k))} (hM : M ∈ partialMatchings S r) :
    (M.biUnion id).card = 2 * r := by
  rcases mem_partialMatchings_iff.mp hM with ⟨hcard, hp, hdisj⟩
  have hpd : (M : Set (Finset (Fin k))).PairwiseDisjoint id := fun p hpM q hqM hpq ↦
    hdisj hpM hqM hpq
  rw [Finset.card_biUnion hpd]
  have h2 : ∀ p ∈ M, (id p).card = 2 := fun p hpm ↦ (hp p hpm).2
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, hcard]; ring

private theorem partialMatchings_eq_empty_of_lt {k : ℕ} {S : Finset (Fin k)} {r : ℕ}
    (hlt : S.card < 2 * r) : partialMatchings S r = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro M hM
  have hsub : M.biUnion id ⊆ S :=
    Finset.biUnion_subset.mpr fun p hpm ↦ ((mem_partialMatchings_iff.mp hM).2.1 p hpm).1
  have := Finset.card_le_card hsub; rw [card_biUnion_of_mem_partialMatchings hM] at this; omega

private theorem finset_erase_comm {α : Type*} [DecidableEq α] (s : Finset α) (a b : α) :
    (s.erase a).erase b = (s.erase b).erase a := by ext x; simp only [Finset.mem_erase]; tauto

private theorem partialMatchings_filter_notMem {k : ℕ} (S : Finset (Fin k)) (x : Fin k) (r : ℕ) :
    (partialMatchings S r).filter (fun M ↦ x ∉ M.biUnion id) = partialMatchings (S.erase x) r := by
  ext M; simp only [Finset.mem_filter, mem_partialMatchings_iff, Finset.mem_biUnion, id_eq,
    not_exists, not_and]
  exact ⟨fun ⟨⟨hc, hp, hd⟩, hx⟩ ↦ ⟨hc, fun p hpm ↦ ⟨fun y hy ↦ Finset.mem_erase.mpr
    ⟨fun h ↦ hx p hpm (h ▸ hy), (hp p hpm).1 hy⟩, (hp p hpm).2⟩, hd⟩,
    fun ⟨hc, hp, hd⟩ ↦ ⟨⟨hc, fun p hpm ↦ ⟨(hp p hpm).1.trans (Finset.erase_subset _ _),
      (hp p hpm).2⟩, hd⟩, fun p hpm h ↦ by have := (hp p hpm).1 h; simp at this⟩⟩

private theorem sum_partialMatchings_cover {k : ℕ} (S : Finset (Fin k)) {x : Fin k} (hx : x ∈ S)
    (r : ℕ) (F : Finset (Finset (Fin k)) → ℝ) :
    ∑ M ∈ (partialMatchings S (r + 1)).filter (fun M ↦ x ∈ M.biUnion id), F M =
      ∑ y ∈ S.erase x, ∑ M' ∈ partialMatchings ((S.erase x).erase y) r, F (insert {x, y} M') := by
  symm
  rw [Finset.sum_sigma' (S.erase x) (fun y ↦ partialMatchings ((S.erase x).erase y) r)
    (fun y M' ↦ F (insert {x, y} M'))]
  refine Finset.sum_bij (fun p _ ↦ insert {x, p.1} p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨y, M'⟩ hp; rcases Finset.mem_sigma.mp hp with ⟨hy, hM'⟩
    have hyx : y ≠ x := (Finset.mem_erase.mp hy).1; have hyS : y ∈ S := (Finset.mem_erase.mp hy).2
    have hM'_S : M' ∈ partialMatchings S r := mem_partialMatchings_iff.mpr
      ⟨(mem_partialMatchings_iff.mp hM').1, fun q hq ↦
        ⟨((mem_partialMatchings_iff.mp hM').2.1 q hq).1.trans
          ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)),
         ((mem_partialMatchings_iff.mp hM').2.1 q hq).2⟩, (mem_partialMatchings_iff.mp hM').2.2⟩
    have hdisj : Disjoint ({x, y} : Finset (Fin k)) (M'.biUnion id) :=
      Finset.disjoint_left.mpr fun z hz hzu ↦ by
        rcases Finset.mem_biUnion.mp hzu with ⟨q, hq, hzq⟩
        have hzs := ((mem_partialMatchings_iff.mp hM').2.1 q hq).1 hzq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp at hzs
    exact Finset.mem_filter.mpr ⟨mem_partialMatchings_insert hM'_S (fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption) (Finset.card_pair hyx.symm) hdisj,
      Finset.mem_biUnion.mpr ⟨{x, y}, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩⟩
  · rintro ⟨y₁, M₁⟩ h1 ⟨y₂, M₂⟩ h2 heq
    rcases Finset.mem_sigma.mp h1 with ⟨hy1, hM1⟩; rcases Finset.mem_sigma.mp h2 with ⟨hy2, hM2⟩
    have hy_eq : y₁ = y₂ := by
      rcases Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self {x, y₁} M₁) with hpair | hmem
      · have hy_in : y₁ ∈ ({x, y₂} : Finset (Fin k)) := hpair ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
        rcases hy_in with hyx | hy12 <;> [exact absurd (hyx ▸ hy1) (by simp); exact hy12]
      · exact absurd (((mem_partialMatchings_iff.mp hM2).2.1 _ hmem).1
          (Finset.mem_insert_self x {y₁})) (by simp)
    subst hy_eq
    have hn : ∀ M ∈ partialMatchings ((S.erase x).erase y₁) r, ({x, y₁} : Finset (Fin k)) ∉ M :=
      fun M hM hm ↦ absurd (((mem_partialMatchings_iff.mp hM).2.1 _ hm).1
        (Finset.mem_insert_self x {y₁})) (by simp)
    have := congrArg (fun M ↦ M.erase {x, y₁}) heq
    simp only [Finset.erase_insert (hn M₁ hM1), Finset.erase_insert (hn M₂ hM2)] at this
    subst this; rfl
  · intro M hM; rcases Finset.mem_filter.mp hM with ⟨hM', hxM⟩
    rcases mem_partialMatchings_iff.mp hM' with ⟨_, hp, _⟩
    rcases Finset.mem_biUnion.mp hxM with ⟨p, hpM, hxp⟩
    simp only [id_eq] at hxp
    rcases Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hxp, (hp p hpM).2]) with ⟨y, hpy⟩
    have hp_eq : p = {x, y} := by rw [← Finset.insert_erase hxp, hpy]
    have hyx : y ≠ x := (Finset.mem_erase.mp (hpy ▸ Finset.mem_singleton_self y)).1
    have hyS : y ∈ S := (hp p hpM).1
      (hp_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    have h_er := erase_mem_partialMatchings hM' hpM
    rw [hp_eq, show S \ {x, y} = (S.erase x).erase y by
      ext z; simp [Finset.mem_erase]; tauto] at h_er
    exact ⟨⟨y, M.erase {x, y}⟩, Finset.mem_sigma.mpr ⟨Finset.mem_erase.mpr ⟨hyx, hyS⟩, h_er⟩,
      Finset.insert_erase (hp_eq ▸ hpM)⟩

/-- Double-counting formula for the number of `r`-pairings of a finite set `S`:
`2 ^ r * r ! * (S.card - 2 * r)! * (partialMatchings S r).card = S.card !`. -/
theorem mul_card_partialMatchings {k : ℕ} :
    ∀ (r : ℕ) (S : Finset (Fin k)), 2 * r ≤ S.card →
      2 ^ r * Nat.factorial r * Nat.factorial (S.card - 2 * r) * (partialMatchings S r).card =
        Nat.factorial S.card
  | 0, S, _ => by simp
  | r + 1, S, hr => by
    have h_cov : ∀ x ∈ S,
        (((partialMatchings S (r + 1)).filter (fun M ↦ x ∈ M.biUnion id)).card : ℝ) =
        ∑ y ∈ S.erase x, ((partialMatchings ((S.erase x).erase y) r).card : ℝ) := fun x hx ↦ by
      simpa using sum_partialMatchings_cover S hx r (fun _ ↦ (1 : ℝ))
    have hL : (2 * (r + 1) : ℝ) * ((partialMatchings S (r + 1)).card : ℝ) =
        ∑ x ∈ S, (((partialMatchings S (r + 1)).filter (fun M ↦ x ∈ M.biUnion id)).card : ℝ) := by
      simp_rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun M hM ↦ ?_
      have hsub : M.biUnion id ⊆ S := Finset.biUnion_subset.mpr fun p hp ↦
        ((mem_partialMatchings_iff.mp hM).2.1 p hp).1
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        show S.filter (fun x ↦ x ∈ M.biUnion id) = M.biUnion id by
          ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hx ↦ hsub hx,
        card_biUnion_of_mem_partialMatchings hM]; push_cast; ring
    have hR : ((2 ^ r * Nat.factorial r * Nat.factorial (S.card - 2 * (r + 1)) : ℕ) : ℝ) *
        ∑ x ∈ S, ∑ y ∈ S.erase x, ((partialMatchings ((S.erase x).erase y) r).card : ℝ) =
        (Nat.factorial S.card : ℝ) := by
      rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
      have hpt : ∀ x ∈ S, ∀ y ∈ S.erase x,
          ((2 ^ r * Nat.factorial r * Nat.factorial (S.card - 2 * (r + 1)) : ℕ) : ℝ) *
            ((partialMatchings ((S.erase x).erase y) r).card : ℝ) =
          ((Nat.factorial (S.card - 2) : ℕ) : ℝ) := fun x hx y hy ↦ by
        have h1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨x, hx⟩
        have h2 : 1 ≤ (S.erase x).card := Finset.card_pos.mpr ⟨y, hy⟩
        have hsc : ((S.erase x).erase y).card = S.card - 2 := by
          rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]; omega
        have hih := mul_card_partialMatchings r ((S.erase x).erase y) (by rw [hsc]; omega)
        rw [hsc, show S.card - 2 - 2 * r = S.card - 2 * (r + 1) by omega] at hih
        exact_mod_cast hih
      have hsum : ∑ x ∈ S, ∑ y ∈ S.erase x,
            ((2 ^ r * Nat.factorial r * Nat.factorial (S.card - 2 * (r + 1)) : ℕ) : ℝ) *
              ((partialMatchings ((S.erase x).erase y) r).card : ℝ) =
          (S.card : ℝ) * ((S.card - 1 : ℕ) : ℝ) * ((Nat.factorial (S.card - 2) : ℕ) : ℝ) := by
        calc _ = ∑ x ∈ S, ∑ _y ∈ S.erase x, ((Nat.factorial (S.card - 2) : ℕ) : ℝ) :=
              Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ hpt x hx y hy
          _ = ∑ x ∈ S, ((S.card - 1 : ℕ) : ℝ) * ((Nat.factorial (S.card - 2) : ℕ) : ℝ) :=
              Finset.sum_congr rfl fun x hx ↦ by
                rw [Finset.sum_const, Finset.card_erase_of_mem hx, nsmul_eq_mul]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [hsum]; rcases Nat.exists_eq_add_of_le' (by omega : 2 ≤ S.card) with ⟨m, hm⟩
      rw [hm]; norm_cast; rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
        Nat.factorial_succ (m + 1), Nat.factorial_succ m]; ring
    have heq_r : ((2 ^ (r + 1) * Nat.factorial (r + 1) * Nat.factorial (S.card - 2 * (r + 1)) *
        (partialMatchings S (r + 1)).card : ℕ) : ℝ) = (Nat.factorial S.card : ℝ) := by
      have h1 : ((2 ^ (r + 1) * Nat.factorial (r + 1) * Nat.factorial (S.card - 2 * (r + 1)) *
          (partialMatchings S (r + 1)).card : ℕ) : ℝ) =
          ((2 ^ r * Nat.factorial r * Nat.factorial (S.card - 2 * (r + 1)) : ℕ) : ℝ) *
            ((2 * (r + 1) : ℝ) * ((partialMatchings S (r + 1)).card : ℝ)) := by
        rw [show r + 1 = Nat.succ r from rfl, pow_succ, Nat.factorial_succ r]; push_cast; ring
      rw [h1, hL, Finset.sum_congr rfl h_cov, hR]
    exact_mod_cast heq_r

/-- Coefficient `(-1)^r / ∏_{j<r} (d + 2k - 4 - 2j)` for the `r`-pairing contraction term in the
trace-free symmetric `k`-tensor in dimension `d`. -/
noncomputable def traceFreeCoeff (d k r : ℕ) : ℝ :=
  (-1 : ℝ) ^ r / ∏ j ∈ Finset.range r, ((d : ℝ) + 2 * (k : ℝ) - 4 - 2 * (j : ℝ))

/-- Definitional unfolding of `traceFreeCoeff`. -/
theorem traceFreeCoeff_def (d k r : ℕ) :
    traceFreeCoeff d k r =
      (-1 : ℝ) ^ r / ∏ j ∈ Finset.range r, ((d : ℝ) + 2 * (k : ℝ) - 4 - 2 * (j : ℝ)) := rfl

@[simp, grind =]
theorem traceFreeCoeff_zero (d k : ℕ) : traceFreeCoeff d k 0 = 1 := by simp [traceFreeCoeff]

private theorem traceFreeCoeff_succ_mul {d k s : ℕ} (hd : 1 ≤ d) (hs : 2 * (s + 1) ≤ k) :
    traceFreeCoeff d k (s + 1) * ((d : ℝ) + 2 * (k : ℝ) - 4 - 2 * (s : ℝ)) =
      - traceFreeCoeff d k s := by
  have hfac_pos : ∀ j ≤ s, (0 : ℝ) < (d : ℝ) + 2 * (k : ℝ) - 4 - 2 * (j : ℝ) := fun j hj ↦ by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hjk : (2 * j + 2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 * j + 2 ≤ k)
    linarith
  have hprod_ne : ∏ j ∈ Finset.range s, ((d : ℝ) + 2 * (k : ℝ) - 4 - 2 * (j : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ (hfac_pos j (Finset.mem_range.mp hj).le).ne'
  have hs_ne : ((d : ℝ) + 2 * (k : ℝ) - 4 - 2 * (s : ℝ)) ≠ 0 := (hfac_pos s le_rfl).ne'
  rw [traceFreeCoeff_def, traceFreeCoeff_def, Finset.prod_range_succ, pow_succ]
  field_simp [hprod_ne, hs_ne]

/-- The trace-free symmetric `k`-tensor projection of a unit vector `u : EuclideanSpace ℝ (Fin d)`,
defined via partial matchings on `Fin k`. -/
noncomputable def traceFreeTensor {d : ℕ} (k : ℕ) (u : EuclideanSpace ℝ (Fin d))
    (α : Fin k → Fin d) : ℝ :=
  ∑ r ∈ Finset.range (k / 2 + 1),
    traceFreeCoeff d k r * ∑ M ∈ partialMatchings Finset.univ r,
      (∏ p ∈ M, if (p.image α).card = 1 then (1 : ℝ) else 0) *
        ∏ c ∈ Finset.univ \ M.biUnion id, u (α c)

/-- Definitional unfolding of `traceFreeTensor`. -/
theorem traceFreeTensor_def {d : ℕ} (k : ℕ) (u : EuclideanSpace ℝ (Fin d))
    (α : Fin k → Fin d) :
    traceFreeTensor k u α =
      ∑ r ∈ Finset.range (k / 2 + 1),
        traceFreeCoeff d k r * ∑ M ∈ partialMatchings Finset.univ r,
          (∏ p ∈ M, if (p.image α).card = 1 then (1 : ℝ) else 0) *
            ∏ c ∈ Finset.univ \ M.biUnion id, u (α c) := rfl

/-- The trace-free tensor `traceFreeTensor k u` is symmetric under index permutations. -/
theorem traceFreeTensor_comp_perm {d k : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (α : Fin k → Fin d) (σ : Equiv.Perm (Fin k)) :
    traceFreeTensor k u (α ∘ σ) = traceFreeTensor k u α := by
  rw [traceFreeTensor_def, traceFreeTensor_def]
  refine Finset.sum_congr rfl fun r _ ↦ congrArg (traceFreeCoeff d k r * ·) ?_
  refine Finset.sum_bij (fun M _ ↦ M.image (Finset.image σ)) ?_ ?_ ?_ ?_
  · intro M hM; rcases mem_partialMatchings_iff.mp hM with ⟨hcard, hp, hdisj⟩
    refine mem_partialMatchings_iff.mpr
      ⟨(Finset.card_image_of_injective M (Finset.image_injective σ.injective)).trans hcard, ?_, ?_⟩
    · intro q hq; rcases Finset.mem_image.mp hq with ⟨p, hpm, rfl⟩
      exact ⟨Finset.subset_univ _,
        (Finset.card_image_of_injective p σ.injective).trans (hp p hpm).2⟩
    · intro q₁ hq₁ q₂ hq₂ hne
      rcases Finset.mem_image.mp hq₁ with ⟨p₁, hp₁, rfl⟩
      rcases Finset.mem_image.mp hq₂ with ⟨p₂, hp₂, rfl⟩
      exact (Finset.disjoint_image σ.injective).mpr
        (hdisj hp₁ hp₂ fun h ↦ hne (congrArg (Finset.image σ) h))
  · intro _ _ _ _ h; exact (Finset.image_injective (Finset.image_injective σ.injective)) h
  · intro M' hM'; refine ⟨M'.image (Finset.image σ.symm), ?_, ?_⟩
    · rcases mem_partialMatchings_iff.mp hM' with ⟨hcard, hp, hdisj⟩
      refine mem_partialMatchings_iff.mpr ⟨(Finset.card_image_of_injective M'
        (Finset.image_injective σ.symm.injective)).trans hcard, ?_, ?_⟩
      · intro q hq; rcases Finset.mem_image.mp hq with ⟨p, hpm, rfl⟩
        exact ⟨Finset.subset_univ _,
          (Finset.card_image_of_injective p σ.symm.injective).trans (hp p hpm).2⟩
      · intro q₁ hq₁ q₂ hq₂ hne
        rcases Finset.mem_image.mp hq₁ with ⟨p₁, hp₁, rfl⟩
        rcases Finset.mem_image.mp hq₂ with ⟨p₂, hp₂, rfl⟩
        exact (Finset.disjoint_image σ.symm.injective).mpr
          (hdisj hp₁ hp₂ fun h ↦ hne (congrArg _ h))
    · ext q; simp only [Finset.mem_image]; constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        rwa [Finset.image_image, show (σ ∘ σ.symm) = id from funext σ.apply_symm_apply,
          Finset.image_id]
      · intro hq; refine ⟨q.image σ.symm, ⟨q, hq, rfl⟩, ?_⟩
        rw [Finset.image_image, show (σ ∘ σ.symm) = id from funext σ.apply_symm_apply,
          Finset.image_id]
  · intro M _; congr 1
    · refine Finset.prod_bij (fun p _ ↦ p.image σ) (fun p hp ↦ Finset.mem_image_of_mem _ hp)
        (fun _ _ _ _ h ↦ Finset.image_injective σ.injective h)
        (fun q hq ↦ by rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩)
        (fun p _ ↦ by rw [Finset.image_image])
    · refine Finset.prod_bij (fun c _ ↦ σ c) ?_ (fun _ _ _ _ h ↦ σ.injective h) ?_ (fun _ _ ↦ rfl)
      · intro c hc; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_biUnion, id_eq,
          true_and, Finset.mem_image] at hc ⊢
        rintro ⟨_, ⟨p, hp, rfl⟩, hcp⟩; rcases Finset.mem_image.mp hcp with ⟨c', hc', heq⟩
        exact hc ⟨p, hp, σ.injective heq ▸ hc'⟩
      · intro c' hc'; refine ⟨σ.symm c', ?_, σ.apply_symm_apply c'⟩
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_biUnion, id_eq, true_and,
          Finset.mem_image] at hc' ⊢
        rintro ⟨p, hp, hcp⟩
        exact hc' ⟨p.image σ, ⟨p, hp, rfl⟩,
          Finset.mem_image.mpr ⟨_, hcp, σ.apply_symm_apply c'⟩⟩

/-- Polynomial `Q_k` giving the inner product `∑ α, traceFreeTensor k u α * traceFreeTensor k v α
= (traceFreePoly d k).eval ⟪u, v⟫_ℝ` for unit vectors `u, v`. -/
noncomputable def traceFreePoly (d k : ℕ) : Polynomial ℝ :=
  ∑ r ∈ Finset.range (k / 2 + 1),
    Polynomial.C (traceFreeCoeff d k r *
      ((partialMatchings (Finset.univ : Finset (Fin k)) r).card : ℝ)) *
      Polynomial.X ^ (k - 2 * r)

/-- Definitional unfolding of `traceFreePoly`. -/
theorem traceFreePoly_def (d k : ℕ) :
    traceFreePoly d k = ∑ r ∈ Finset.range (k / 2 + 1),
      Polynomial.C (traceFreeCoeff d k r *
        ((partialMatchings (Finset.univ : Finset (Fin k)) r).card : ℝ)) *
        Polynomial.X ^ (k - 2 * r) := rfl

/-- Normalized spherical Gegenbauer polynomial `P_k^{(d)}(t) = Q_k(t) / Q_k(1)` defined from
`traceFreePoly d k`. -/
noncomputable def normalizedTraceFreePoly (d k : ℕ) : Polynomial ℝ :=
  Polynomial.C ((traceFreePoly d k).eval 1)⁻¹ * traceFreePoly d k

/-- Definitional unfolding of `normalizedTraceFreePoly`. -/
theorem normalizedTraceFreePoly_def (d k : ℕ) :
    normalizedTraceFreePoly d k =
      Polynomial.C ((traceFreePoly d k).eval 1)⁻¹ * traceFreePoly d k := rfl

private def matchingTermR {d k : ℕ} {R : Type*} [CommSemiring R] (S : Finset (Fin k))
    (M : Finset (Finset (Fin k))) (u : Fin d → R) (α : Fin k → Fin d) : R :=
  (∏ p ∈ M, if (p.image α).card = 1 then (1 : R) else 0) * ∏ c ∈ S \ M.biUnion id, u (α c)

private theorem sdiff_biUnion_insert_pair {k : ℕ} (S : Finset (Fin k)) (p : Finset (Fin k))
    (M : Finset (Finset (Fin k))) :
    S \ (insert p M).biUnion id = (S \ p) \ M.biUnion id := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert, id_eq]
  exact ⟨fun ⟨hxS, hx⟩ ↦ ⟨⟨hxS, fun h ↦ hx ⟨p, Or.inl rfl, h⟩⟩, fun ⟨q, hq, hxq⟩ ↦
    hx ⟨q, Or.inr hq, hxq⟩⟩, fun ⟨⟨hxS, hxp⟩, hxM⟩ ↦ ⟨hxS, fun ⟨q, hq, hxq⟩ ↦
    hq.elim (fun h ↦ hxp (h ▸ hxq)) (fun h ↦ hxM ⟨q, h, hxq⟩)⟩⟩

private theorem matchingTermR_insert {d k : ℕ} {R : Type*} [CommSemiring R] {S : Finset (Fin k)}
    {p : Finset (Fin k)} {M : Finset (Finset (Fin k))} (hpM : p ∉ M)
    (u : Fin d → R) (α : Fin k → Fin d) :
    matchingTermR S (insert p M) u α =
      (if (p.image α).card = 1 then (1 : R) else 0) * matchingTermR (S \ p) M u α := by
  rw [matchingTermR, Finset.prod_insert hpM, sdiff_biUnion_insert_pair, matchingTermR]; ring

private theorem matchingTermR_update_of_subset {d k : ℕ} {R : Type*} [CommSemiring R]
    {S : Finset (Fin k)} {a b : Fin k} {M : Finset (Finset (Fin k))}
    (hM : ∀ p ∈ M, p ⊆ (S.erase a).erase b) (hS : S ⊆ (Finset.univ.erase a).erase b)
    (u : Fin d → R) (α : Fin k → Fin d) (i : Fin d) :
    matchingTermR S M u (Function.update (Function.update α a i) b i) = matchingTermR S M u α := by
  rw [matchingTermR, matchingTermR]; congr 1
  · exact Finset.prod_congr rfl fun p hp ↦ by
      rw [Finset.image_congr fun c hc ↦ by
        have hcs := hM p hp hc; simp only [Finset.mem_erase] at hcs
        rw [Function.update_of_ne hcs.1, Function.update_of_ne hcs.2.1]]
  · exact Finset.prod_congr rfl fun c hc ↦ by
      have hcs := hS (Finset.mem_sdiff.mp hc).1; simp only [Finset.mem_erase] at hcs
      rw [Function.update_of_ne hcs.1, Function.update_of_ne hcs.2.1]

private theorem sum_matchingTerm_free {d k : ℕ} {S : Finset (Fin k)} {a b : Fin k}
    {M : Finset (Finset (Fin k))} (hM : ∀ p ∈ M, p ⊆ (S.erase a).erase b)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (α : Fin k → Fin d)
    (hab : a ≠ b) (haS : a ∈ S) (hbS : b ∈ S) :
    ∑ i : Fin d, matchingTermR S M u (Function.update (Function.update α a i) b i) =
      matchingTermR ((S.erase a).erase b) M u α := by
  let S' := (S.erase a).erase b
  have hMab : a ∉ M.biUnion id ∧ b ∉ M.biUnion id :=
    ⟨fun h ↦ by rcases Finset.mem_biUnion.mp h with ⟨p, hp, hxp⟩; have := hM p hp hxp; simp at this,
     fun h ↦ by rcases Finset.mem_biUnion.mp h with ⟨p, hp, hxp⟩; have := hM p hp hxp; simp at this⟩
  have hset : S \ M.biUnion id = insert a (insert b (S' \ M.biUnion id)) := by
    ext c; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, S']
    constructor
    · rintro ⟨hcS, hcM⟩; by_cases hca : c = a
      · exact Or.inl hca
      · by_cases hcb : c = b
        · exact Or.inr (Or.inl hcb)
        · exact Or.inr (Or.inr ⟨⟨hcb, hca, hcS⟩, hcM⟩)
    · rintro (rfl | rfl | ⟨⟨_, _, hcS⟩, hcM⟩)
      · exact ⟨haS, hMab.1⟩
      · exact ⟨hbS, hMab.2⟩
      · exact ⟨hcS, hcM⟩
  have ha_not : a ∉ insert b (S' \ M.biUnion id) := by
    simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase, S']
    rintro (rfl | ⟨⟨_, hne, _⟩, _⟩) <;> [exact hab rfl; exact hne rfl]
  have hu2 : ∑ i : Fin d, u i * u i = 1 := by
    have := congrArg (· ^ 2) hu; rw [EuclideanSpace.real_norm_sq_eq] at this; simpa [sq] using this
  have hterm : ∀ i : Fin d, matchingTermR S M u (Function.update (Function.update α a i) b i) =
      (u i * u i) * matchingTermR S' M u α := fun i ↦ by
    have hM' : ∀ p ∈ M, p ⊆ (S'.erase a).erase b := fun p hp x hx ↦ by
      have := hM p hp hx; simp only [Finset.mem_erase, S'] at this ⊢; exact ⟨this.1, this.2.1, this⟩
    have hrest := matchingTermR_update_of_subset hM' (fun c hc ↦ by
      have := (Finset.mem_erase.mp hc); exact Finset.mem_erase.mpr
        ⟨this.1, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp this.2).1, Finset.mem_univ _⟩⟩)
      (u : Fin d → ℝ) α i
    rw [matchingTermR, matchingTermR] at hrest
    rw [matchingTermR, hset, Finset.prod_insert ha_not, Finset.prod_insert (by simp [S']),
      Function.update_self, Function.update_of_ne hab, Function.update_self]
    calc _ = (u i * u i) * ((∏ p ∈ M,
            if (p.image (Function.update (Function.update α a i) b i)).card = 1
              then (1 : ℝ) else 0) *
          ∏ c ∈ S' \ M.biUnion id, u (Function.update (Function.update α a i) b i c)) := by ring
      _ = (u i * u i) * matchingTermR S' M u α := by rw [hrest, matchingTermR]
  simp_rw [hterm, ← Finset.sum_mul, hu2, one_mul]; rfl

private theorem sum_matchingTerm_together {d k : ℕ} {S : Finset (Fin k)} {a b : Fin k}
    {M' : Finset (Finset (Fin k))} (hM' : ∀ p ∈ M', p ⊆ (S.erase a).erase b)
    (u : EuclideanSpace ℝ (Fin d)) (α : Fin k → Fin d) (hab : a ≠ b) :
    ∑ i : Fin d, matchingTermR S (insert {a, b} M') u
        (Function.update (Function.update α a i) b i) =
      (d : ℝ) * matchingTermR ((S.erase a).erase b) M' u α := by
  let S' := (S.erase a).erase b
  have hab_not : ({a, b} : Finset (Fin k)) ∉ M' := fun h ↦ by
    have := hM' _ h (Finset.mem_insert_self a {b}); simp at this
  have hS_er : S \ {a, b} = S' := by ext c; simp [S', Finset.mem_erase]; tauto
  have hterm : ∀ i : Fin d, matchingTermR S (insert {a, b} M') u
      (Function.update (Function.update α a i) b i) = matchingTermR S' M' u α := fun i ↦ by
    have hM'' : ∀ p ∈ M', p ⊆ (S'.erase a).erase b := fun p hp x hx ↦ by
      have := hM' p hp hx; simp only [Finset.mem_erase, S'] at this ⊢
      exact ⟨this.1, this.2.1, this⟩
    rw [matchingTermR_insert hab_not, hS_er, Finset.image_insert, Finset.image_singleton,
      Function.update_self, Function.update_of_ne hab, Function.update_self,
      Finset.pair_eq_singleton, Finset.card_singleton]
    simp only [↓reduceIte, one_mul]
    exact matchingTermR_update_of_subset hM'' (fun c hc ↦ by
      have := Finset.mem_erase.mp hc; exact Finset.mem_erase.mpr ⟨this.1, Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp this.2).1, Finset.mem_univ _⟩⟩) (u : Fin d → ℝ) α i
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl

private theorem sum_matchingTerm_left {d k : ℕ} {S : Finset (Fin k)} {a b c : Fin k}
    {M' : Finset (Finset (Fin k))} (hM' : ∀ p ∈ M', p ⊆ ((S.erase a).erase b).erase c)
    (u : EuclideanSpace ℝ (Fin d)) (α : Fin k → Fin d)
    (hab : a ≠ b) (hbS : b ∈ S) (hcS' : c ∈ (S.erase a).erase b) :
    ∑ i : Fin d, matchingTermR S (insert {a, c} M') u
        (Function.update (Function.update α a i) b i) =
      matchingTermR ((S.erase a).erase b) M' u α := by
  let S' := (S.erase a).erase b
  have hM'S : ∀ p ∈ M', p ⊆ S' := fun p hp ↦ (hM' p hp).trans (Finset.erase_subset _ _)
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hcS').2).1
  have hcb : c ≠ b := (Finset.mem_erase.mp hcS').1
  have hac_not : ({a, c} : Finset (Fin k)) ∉ M' := fun h ↦ by
    have := hM' _ h (Finset.mem_insert_of_mem (Finset.mem_singleton_self c)); simp at this
  have hS_er : (S \ {a, c}) \ M'.biUnion id = insert b ((S' \ M'.biUnion id).erase c) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase,
      Finset.mem_biUnion, id_eq, S']
    constructor
    · rintro ⟨⟨hxS, hxn⟩, hxM⟩
      have hxa : x ≠ a := fun h ↦ hxn (Or.inl h); have hxc : x ≠ c := fun h ↦ hxn (Or.inr h)
      by_cases hxb : x = b <;> [exact Or.inl hxb; exact Or.inr ⟨hxc, ⟨hxb, hxa, hxS⟩, hxM⟩]
    · rintro (rfl | ⟨hxc, ⟨hxb, hxa, hxS⟩, hxM⟩)
      · refine ⟨⟨hbS, fun h' ↦ ?_⟩, fun ⟨p, hp, hbp⟩ ↦ by have := hM'S p hp hbp; simp [S'] at this⟩
        rcases h' with rfl | rfl <;> [exact hab rfl; exact hcb rfl]
      · refine ⟨⟨hxS, fun h' ↦ ?_⟩, hxM⟩
        rcases h' with rfl | rfl <;> contradiction
  have hrest_eq : ∀ i : Fin d,
      matchingTermR (S'.erase c) M' u (Function.update (Function.update α a i) b i) =
      matchingTermR (S'.erase c) M' u α := fun i ↦
    matchingTermR_update_of_subset (S := S'.erase c) (fun p hp x hx ↦ by
      have h1 := hM' p hp hx; have h2 := hM'S p hp hx
      simp only [Finset.mem_erase, S'] at h1 h2 ⊢
      exact ⟨h2.1, h2.2.1, h1.1, h1.2⟩)
      (fun x hx ↦ by
        have := Finset.mem_erase.mp (Finset.mem_erase.mp hx).2
        exact Finset.mem_erase.mpr ⟨this.1, Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp this.2).1, Finset.mem_univ _⟩⟩) (u : Fin d → ℝ) α i
  have hc_rem : c ∈ S' \ M'.biUnion id := Finset.mem_sdiff.mpr ⟨hcS', fun h ↦ by
    rcases Finset.mem_biUnion.mp h with ⟨p, hp, hcp⟩; have := hM' p hp hcp; simp at this⟩
  have h_er_eq : (S'.erase c) \ M'.biUnion id = (S' \ M'.biUnion id).erase c := by
    ext x; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
  have hterm : ∀ i : Fin d,
      matchingTermR S (insert {a, c} M') u (Function.update (Function.update α a i) b i) =
        if i = α c then u i * matchingTermR (S'.erase c) M' u α else 0 := fun i ↦ by
    have hrest := hrest_eq i
    rw [matchingTermR, matchingTermR, h_er_eq] at hrest
    rw [matchingTermR_insert hac_not, matchingTermR, hS_er, Finset.prod_insert (by simp [S']),
      Function.update_self, Finset.image_insert, Finset.image_singleton, Function.update_of_ne hab,
      Function.update_self, Function.update_of_ne hcb, Function.update_of_ne hca]
    by_cases hi : i = α c
    · subst hi; simp only [Finset.pair_eq_singleton, Finset.card_singleton, ↓reduceIte, one_mul]
      calc _ = u (α c) * ((∏ p ∈ M',
              if (p.image (Function.update (Function.update α a (α c)) b (α c))).card = 1
                then (1 : ℝ) else 0) *
              ∏ x ∈ (S' \ M'.biUnion id).erase c,
                u (Function.update (Function.update α a (α c)) b (α c) x)) := by ring
        _ = u (α c) * matchingTermR (S'.erase c) M' u α := by rw [hrest, matchingTermR, h_er_eq]
    · simp [Finset.card_pair hi, hi]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
  simp only [↓reduceIte, matchingTermR, h_er_eq]
  conv_rhs => rw [← Finset.insert_erase hc_rem, Finset.prod_insert (Finset.notMem_erase c _)]
  ring

private theorem sum_matchingTerm_both {d k : ℕ} {S : Finset (Fin k)} {a b c e : Fin k}
    {M₀ : Finset (Finset (Fin k))}
    (hM₀ : ∀ p ∈ M₀, p ⊆ (((S.erase a).erase b).erase c).erase e)
    (u : EuclideanSpace ℝ (Fin d)) (α : Fin k → Fin d)
    (hab : a ≠ b) (hcS' : c ∈ (S.erase a).erase b) (heS' : e ∈ ((S.erase a).erase b).erase c) :
    ∑ i : Fin d, matchingTermR S (insert {a, c} (insert {b, e} M₀)) u
        (Function.update (Function.update α a i) b i) =
      matchingTermR ((S.erase a).erase b) (insert {c, e} M₀) u α := by
  let S' := (S.erase a).erase b
  have hM₀S' : ∀ q ∈ M₀, q ⊆ S' := fun q hq ↦
    (hM₀ q hq).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hcS').2).1
  have hcb : c ≠ b := (Finset.mem_erase.mp hcS').1
  have hea : e ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_of_mem_erase heS')).2).1
  have heb : e ≠ b := (Finset.mem_erase.mp (Finset.mem_of_mem_erase heS')).1
  have hbe_not : ({b, e} : Finset (Fin k)) ∉ M₀ := fun h ↦ by
    have := hM₀S' _ h (Finset.mem_insert_self b {e}); simp [S'] at this
  have hce_not : ({c, e} : Finset (Fin k)) ∉ M₀ := fun h ↦ by
    have := hM₀ _ h (Finset.mem_insert_self c {e}); simp at this
  have hac_not : ({a, c} : Finset (Fin k)) ∉ insert {b, e} M₀ := by
    simp only [Finset.mem_insert]; rintro (heq | h)
    · have : a ∈ ({b, e} : Finset (Fin k)) := heq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> [exact hab rfl; exact hea rfl]
    · have := hM₀S' _ h (Finset.mem_insert_self a {c}); simp [S'] at this
  have hS_er : (S \ {a, c}) \ {b, e} = S' \ {c, e} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, S']
    tauto
  have hterm : ∀ i : Fin d,
      matchingTermR S (insert {a, c} (insert {b, e} M₀)) u
          (Function.update (Function.update α a i) b i) =
        ((if i = α c then (1 : ℝ) else 0) * (if i = α e then (1 : ℝ) else 0)) *
          matchingTermR (S' \ {c, e}) M₀ u α := fun i ↦ by
    have hrest := matchingTermR_update_of_subset (S := S' \ {c, e}) (a := a) (b := b)
      (fun q hq x hx ↦ by
        have h1 := hM₀ q hq hx; have h2 := hM₀S' q hq hx
        simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, S']
          at h1 h2 ⊢
        exact ⟨h2.1, h2.2.1, h2, fun h' ↦ h'.elim h1.2.1 h1.1⟩)
      (fun x hx ↦ by
        have := Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1
        exact Finset.mem_erase.mpr ⟨this.1, Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp this.2).1, Finset.mem_univ _⟩⟩)
      (u : Fin d → ℝ) α i
    rw [matchingTermR_insert hac_not, matchingTermR_insert hbe_not, hS_er, hrest,
      Finset.image_insert, Finset.image_singleton, Finset.image_insert, Finset.image_singleton,
      Function.update_of_ne hab, Function.update_self, Function.update_self,
      Function.update_of_ne hcb, Function.update_of_ne hca,
      Function.update_of_ne heb, Function.update_of_ne hea]
    have hi1 : (({i, α c} : Finset (Fin d)).card = 1) ↔ i = α c := by
      by_cases h : i = α c <;> simp [h]
    have hi2 : (({i, α e} : Finset (Fin d)).card = 1) ↔ i = α e := by
      by_cases h : i = α e <;> simp [h]
    simp only [hi1, hi2]; ring
  have hsum_ite : ∑ i : Fin d, (if i = α c then (1 : ℝ) else 0) *
      (if i = α e then (1 : ℝ) else 0) = if α c = α e then 1 else 0 := by
    have hpt : ∀ i : Fin d, (if i = α c then (1 : ℝ) else 0) *
        (if i = α e then (1 : ℝ) else 0) = if i = α c then (if α c = α e then 1 else 0) else 0 :=
      fun i ↦ by split_ifs with h1 <;> simp_all
    simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ]; simp only [↓reduceIte]
  have hce_ite : (if (({c, e} : Finset (Fin k)).image α).card = 1 then (1 : ℝ) else 0) =
      if α c = α e then 1 else 0 := by
    rw [Finset.image_insert, Finset.image_singleton]
    by_cases h : α c = α e <;> simp [h]
  simp_rw [hterm, ← Finset.sum_mul, hsum_ite, ← hce_ite]
  change _ = matchingTermR S' (insert {c, e} M₀) u α
  rw [matchingTermR_insert hce_not]

private theorem sum_erase_notMem_biUnion {d k : ℕ} {S' : Finset (Fin k)} {s : ℕ}
    (hS' : S'.card = k - 2) (u : EuclideanSpace ℝ (Fin d)) (α : Fin k → Fin d) :
    ∑ c ∈ S', ∑ M' ∈ partialMatchings (S'.erase c) s, matchingTermR S' M' u α =
      ((k - 2 - 2 * s : ℕ) : ℝ) * ∑ M' ∈ partialMatchings S' s, matchingTermR S' M' u α := by
  have hc_eq : ∀ c ∈ S', ∑ M' ∈ partialMatchings (S'.erase c) s, matchingTermR S' M' u α =
      ∑ M' ∈ (partialMatchings S' s).filter (fun M' ↦ c ∉ M'.biUnion id),
        matchingTermR S' M' u α := fun c _ ↦ by rw [partialMatchings_filter_notMem]
  rw [Finset.sum_congr rfl hc_eq]; simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M' hM' ↦ ?_
  have hsub : M'.biUnion id ⊆ S' := Finset.biUnion_subset.mpr fun p hp ↦
    ((mem_partialMatchings_iff.mp hM').2.1 p hp).1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1; exact congrArg Nat.cast (by
    rw [show S'.filter (fun c ↦ c ∉ M'.biUnion id) = S' \ M'.biUnion id by ext x; simp,
      Finset.card_sdiff_of_subset hsub, hS', card_biUnion_of_mem_partialMatchings hM'])

/-- Trace-freeness of `traceFreeTensor`: contracting any two distinct coordinates `a ≠ b` of
`traceFreeTensor k u` yields `0` whenever `1 ≤ d` and `‖u‖ = 1`. -/
theorem sum_traceFreeTensor_update_eq_zero {d k : ℕ} (hd : 1 ≤ d)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (α : Fin k → Fin d)
    {a b : Fin k} (hab : a ≠ b) :
    ∑ i : Fin d, traceFreeTensor k u (Function.update (Function.update α a i) b i) = 0 := by
  let S : Finset (Fin k) := Finset.univ
  let S' : Finset (Fin k) := (S.erase a).erase b
  have hk2 : 2 ≤ k := by
    have := Finset.card_le_univ ({a, b} : Finset (Fin k))
    rw [Finset.card_pair hab, Fintype.card_fin] at this; exact this
  have hS'_card : S'.card = k - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]; omega
  let G (r : ℕ) : ℝ := ∑ M' ∈ partialMatchings S' r, matchingTermR S' M' u α
  let T (r : ℕ) : ℝ := ∑ M ∈ partialMatchings S r, ∑ i : Fin d,
    matchingTermR S M u (Function.update (Function.update α a i) b i)
  have hT_zero : T 0 = G 0 := by
    simp only [T, partialMatchings_zero, Finset.sum_singleton, G]
    exact sum_matchingTerm_free (fun _ hp ↦ absurd hp (Finset.notMem_empty _)) hu α hab
      (Finset.mem_univ a) (Finset.mem_univ b)
  have hT_succ : ∀ s : ℕ, 2 * (s + 1) ≤ k →
      T (s + 1) = ((d : ℝ) + 2 * (k : ℝ) - 4 - 2 * (s : ℝ)) * G s + G (s + 1) := fun s hs ↦ by
    dsimp only [T]
    rw [← Finset.sum_filter_add_sum_filter_not (partialMatchings S (s + 1))
        (fun M ↦ a ∈ M.biUnion id),
      partialMatchings_filter_notMem, sum_partialMatchings_cover S (Finset.mem_univ a)]
    have hb_in : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    have h1 : ∑ y ∈ S.erase a, ∑ M' ∈ partialMatchings ((S.erase a).erase y) s, ∑ i : Fin d,
          matchingTermR S (insert {a, y} M') u (Function.update (Function.update α a i) b i) =
        (∑ M' ∈ partialMatchings S' s, ∑ i : Fin d,
          matchingTermR S (insert {a, b} M') u (Function.update (Function.update α a i) b i)) +
        ∑ c ∈ S', ∑ M' ∈ partialMatchings ((S.erase a).erase c) s, ∑ i : Fin d,
          matchingTermR S (insert {a, c} M') u (Function.update (Function.update α a i) b i) := by
      rw [← Finset.add_sum_erase (S.erase a) _ hb_in]
    have h_tog : ∑ M' ∈ partialMatchings S' s, ∑ i : Fin d,
          matchingTermR S (insert {a, b} M') u (Function.update (Function.update α a i) b i) =
        (d : ℝ) * G s := by
      dsimp only [G]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun M' hM' ↦ sum_matchingTerm_together
        (fun p hp ↦ ((mem_partialMatchings_iff.mp hM').2.1 p hp).1) u α hab
    have h_free_part : ∑ M ∈ partialMatchings (S.erase a) (s + 1), ∑ i : Fin d,
          matchingTermR S M u (Function.update (Function.update α a i) b i) =
        ((k - 2 - 2 * s : ℕ) : ℝ) * G s + G (s + 1) := by
      rw [← Finset.sum_filter_add_sum_filter_not (partialMatchings (S.erase a) (s + 1))
          (fun M ↦ b ∈ M.biUnion id),
        partialMatchings_filter_notMem, finset_erase_comm,
        sum_partialMatchings_cover (S.erase a) hb_in]
      have h_right : ∑ c ∈ S', ∑ M' ∈ partialMatchings (S'.erase c) s, ∑ i : Fin d,
            matchingTermR S (insert {b, c} M') u (Function.update (Function.update α a i) b i) =
          ((k - 2 - 2 * s : ℕ) : ℝ) * G s := by
        have hc_eq : ∀ c ∈ S', ∑ M' ∈ partialMatchings (S'.erase c) s, ∑ i : Fin d,
              matchingTermR S (insert {b, c} M') u (Function.update (Function.update α a i) b i) =
            ∑ M' ∈ partialMatchings (S'.erase c) s, matchingTermR S' M' u α := fun c hc ↦
          Finset.sum_congr rfl fun M' hM' ↦ by
            have hcomm : ∀ i : Fin d, Function.update (Function.update α a i) b i =
                Function.update (Function.update α b i) a i :=
              fun i ↦ Function.update_comm hab i i α
            simp_rw [hcomm]
            have hL := sum_matchingTerm_left (S := S) (a := b) (b := a) (c := c)
              (fun p hp ↦ by
                rw [finset_erase_comm S b a]
                exact ((mem_partialMatchings_iff.mp hM').2.1 p hp).1)
              u α hab.symm (Finset.mem_univ a) (finset_erase_comm S a b ▸ hc)
            rwa [finset_erase_comm S b a] at hL
        rw [Finset.sum_congr rfl hc_eq]; exact sum_erase_notMem_biUnion hS'_card u α
      have h_stay : ∑ M' ∈ partialMatchings S' (s + 1), ∑ i : Fin d,
            matchingTermR S M' u (Function.update (Function.update α a i) b i) = G (s + 1) :=
        Finset.sum_congr rfl fun M' hM' ↦ sum_matchingTerm_free
          (fun p hp ↦ ((mem_partialMatchings_iff.mp hM').2.1 p hp).1) hu α hab
          (Finset.mem_univ a) (Finset.mem_univ b)
      rw [finset_erase_comm S b a, h_right, h_stay]
    have h_left_both : ∑ c ∈ S', ∑ M' ∈ partialMatchings ((S.erase a).erase c) s, ∑ i : Fin d,
          matchingTermR S (insert {a, c} M') u (Function.update (Function.update α a i) b i) =
        ((k - 2 - 2 * s : ℕ) : ℝ) * G s + (2 * (s : ℝ)) * G s := by
      have hsplit_c : ∀ c ∈ S', ∑ M' ∈ partialMatchings ((S.erase a).erase c) s, ∑ i : Fin d,
            matchingTermR S (insert {a, c} M') u (Function.update (Function.update α a i) b i) =
          (∑ M' ∈ partialMatchings (S'.erase c) s, ∑ i : Fin d,
            matchingTermR S (insert {a, c} M') u (Function.update (Function.update α a i) b i)) +
          ∑ M' ∈ (partialMatchings ((S.erase a).erase c) s).filter (fun M' ↦ b ∈ M'.biUnion id),
            ∑ i : Fin d, matchingTermR S (insert {a, c} M') u
              (Function.update (Function.update α a i) b i) := fun c _ ↦ by
        rw [add_comm, ← Finset.sum_filter_add_sum_filter_not
          (partialMatchings ((S.erase a).erase c) s)
          (fun M' ↦ b ∈ M'.biUnion id), partialMatchings_filter_notMem,
          finset_erase_comm (S.erase a) c b]
      rw [Finset.sum_congr rfl hsplit_c, Finset.sum_add_distrib]
      congr 1
      · have hc_eq : ∀ c ∈ S', ∑ M' ∈ partialMatchings (S'.erase c) s, ∑ i : Fin d,
              matchingTermR S (insert {a, c} M') u (Function.update (Function.update α a i) b i) =
            ∑ M' ∈ partialMatchings (S'.erase c) s, matchingTermR S' M' u α := fun c hc ↦
          Finset.sum_congr rfl fun M' hM' ↦ sum_matchingTerm_left
            (fun p hp ↦ ((mem_partialMatchings_iff.mp hM').2.1 p hp).1) u α hab
            (Finset.mem_univ b) hc
        rw [Finset.sum_congr rfl hc_eq]; exact sum_erase_notMem_biUnion hS'_card u α
      · rcases s with _ | t
        · have h0 : ∀ c ∈ S', (partialMatchings ((S.erase a).erase c) 0).filter
              (fun M' ↦ b ∈ M'.biUnion id) = ∅ := fun c _ ↦ by
            ext M'
            simp only [partialMatchings_zero, Finset.mem_filter, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro rfl; simp
          have hsum0 : ∑ c ∈ S',
              ∑ M' ∈ (partialMatchings ((S.erase a).erase c) 0).filter
                  (fun M' ↦ b ∈ M'.biUnion id),
                ∑ i : Fin d, matchingTermR S (insert {a, c} M') u
                  (Function.update (Function.update α a i) b i) = 0 :=
            Finset.sum_eq_zero fun c hc ↦ by rw [h0 c hc, Finset.sum_empty]
          rw [hsum0]; simp
        · have hc_eq : ∀ c ∈ S',
              ∑ M' ∈ (partialMatchings ((S.erase a).erase c) (t + 1)).filter
                  (fun M' ↦ b ∈ M'.biUnion id), ∑ i : Fin d,
                matchingTermR S (insert {a, c} M') u (Function.update (Function.update α a i) b i) =
              ∑ M' ∈ (partialMatchings S' (t + 1)).filter (fun M' ↦ c ∈ M'.biUnion id),
                matchingTermR S' M' u α := fun c hc ↦ by
            have hb_in' : b ∈ (S.erase a).erase c := by
              have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
              exact Finset.mem_erase.mpr
                ⟨hcb.symm, Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩⟩
            rw [sum_partialMatchings_cover ((S.erase a).erase c) hb_in',
              sum_partialMatchings_cover S' hc, finset_erase_comm (S.erase a) c b]
            refine Finset.sum_congr rfl fun e he ↦ ?_
            exact Finset.sum_congr rfl fun M₀ hM₀ ↦ sum_matchingTerm_both
              (fun p hp ↦ ((mem_partialMatchings_iff.mp hM₀).2.1 p hp).1) u α hab hc he
          rw [Finset.sum_congr rfl hc_eq]; simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]; dsimp only [G]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun M' hM' ↦ ?_
          have hsub : M'.biUnion id ⊆ S' := Finset.biUnion_subset.mpr fun p hp ↦
            ((mem_partialMatchings_iff.mp hM').2.1 p hp).1
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
            show S'.filter (fun c ↦ c ∈ M'.biUnion id) = M'.biUnion id by
              ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hx ↦ hsub hx,
            card_biUnion_of_mem_partialMatchings hM']
          push_cast; ring
    rw [h1, h_tog, h_left_both, h_free_part]
    have hcast : ((k - 2 - 2 * s : ℕ) : ℝ) = (k : ℝ) - 2 - 2 * (s : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast]; ring
  have hG_last : G (k / 2) = 0 := by
    simp only [G, partialMatchings_eq_empty_of_lt (by omega : S'.card < 2 * (k / 2)),
      Finset.sum_empty]
  have hmain : ∑ r ∈ Finset.range (k / 2 + 1), traceFreeCoeff d k r * T r = 0 := by
    rw [Finset.sum_range_succ']
    have hsum_succ : ∑ s ∈ Finset.range (k / 2), traceFreeCoeff d k (s + 1) * T (s + 1) =
        ∑ s ∈ Finset.range (k / 2),
          (-(traceFreeCoeff d k s * G s) + traceFreeCoeff d k (s + 1) * G (s + 1)) :=
      Finset.sum_congr rfl fun s hs ↦ by
        have hs_lt : s < k / 2 := Finset.mem_range.mp hs
        rw [hT_succ s (by omega), mul_add, ← mul_assoc, traceFreeCoeff_succ_mul hd (by omega)]; ring
    rw [hsum_succ, Finset.sum_add_distrib, traceFreeCoeff_zero, one_mul, hT_zero]
    have hsum1 : ∑ s ∈ Finset.range (k / 2), -(traceFreeCoeff d k s * G s) =
        - ∑ s ∈ Finset.range (k / 2), traceFreeCoeff d k s * G s :=
      Finset.sum_neg_distrib (f := fun s ↦ traceFreeCoeff d k s * G s)
    have hsum2 : ∑ s ∈ Finset.range (k / 2), traceFreeCoeff d k (s + 1) * G (s + 1) + G 0 =
        ∑ s ∈ Finset.range (k / 2 + 1), traceFreeCoeff d k s * G s := by
      rw [Finset.sum_range_succ', traceFreeCoeff_zero, one_mul]
    linarith [show ∑ s ∈ Finset.range (k / 2 + 1), traceFreeCoeff d k s * G s =
        ∑ s ∈ Finset.range (k / 2), traceFreeCoeff d k s * G s by
      rw [Finset.sum_range_succ, hG_last, mul_zero, add_zero]]
  calc ∑ i : Fin d, traceFreeTensor k u (Function.update (Function.update α a i) b i)
      = ∑ r ∈ Finset.range (k / 2 + 1), traceFreeCoeff d k r * T r := by
        simp only [traceFreeTensor_def]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp_rw [← Finset.mul_sum]; exact congrArg _ Finset.sum_comm
    _ = 0 := hmain

private theorem sum_ite_eq_mul_sq {d k : ℕ} (a b : Fin k) (hab : a ≠ b)
    (F : (Fin k → Fin d) → ℝ) :
    (d : ℝ) ^ 2 * ∑ α : Fin k → Fin d, (if α a = α b then F α else 0) =
      ∑ α : Fin k → Fin d, ∑ i : Fin d, F (Function.update (Function.update α a i) b i) := by
  let φ : (Fin k → Fin d) × Fin d → (Fin k → Fin d) :=
    fun p ↦ Function.update (Function.update p.1 a p.2) b p.2
  rw [← Fintype.sum_prod_type',
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := φ)
      (fun _ _ ↦ Finset.mem_univ _) (fun p ↦ F (φ p)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hconst : ∀ p ∈ Finset.univ.filter (fun p ↦ φ p = β), F (φ p) = F β :=
    fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  by_cases hβ : β a = β b
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hβ h)]
    have hcard : (Finset.univ.filter (fun p : (Fin k → Fin d) × Fin d ↦ φ p = β)).card = d ^ 2 := by
      rw [show d ^ 2 = (Finset.univ : Finset (Fin d × Fin d)).card by simp [sq]]; symm
      refine Finset.card_bij (fun xy _ ↦ (Function.update (Function.update β a xy.1) b xy.2, β a))
        ?_ ?_ ?_
      · rintro ⟨x, y⟩ _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ]
        funext c; by_cases hcb : c = b
        · subst hcb; simp [hβ]
        · by_cases hca : c = a
          · subst hca; simp [Function.update_of_ne hab]
          · simp [Function.update_of_ne hcb, Function.update_of_ne hca]
      · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
        have hfst := congrArg Prod.fst h
        exact Prod.ext (by simpa [Function.update_of_ne hab] using congrFun hfst a)
          (by simpa using congrFun hfst b)
      · rintro ⟨α, i⟩ hmem; have heq := (Finset.mem_filter.mp hmem).2
        have hbi : i = β b := by simpa [φ] using congrFun heq b
        refine ⟨(α a, α b), Finset.mem_univ _, Prod.ext ?_ (hβ.trans hbi.symm)⟩
        dsimp only; funext c; by_cases hcb : c = b
        · subst hcb; simp
        · by_cases hca : c = a
          · subst hca; simp [Function.update_of_ne hab]
          · have hc := congrFun heq c; dsimp only [φ] at hc
            rw [Function.update_of_ne hcb, Function.update_of_ne hca] at hc ⊢
            exact hc.symm
    rw [hcard]; push_cast; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hβ), mul_zero]
    have hempty : Finset.univ.filter (fun p : (Fin k → Fin d) × Fin d ↦ φ p = β) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; rintro ⟨α, i⟩ hmem
      have heq := (Finset.mem_filter.mp hmem).2
      have ha := congrFun heq a; have hb := congrFun heq b
      simp only [φ, Function.update_of_ne hab, Function.update_self] at ha hb
      exact hβ (ha.symm.trans hb)
    simp [hempty]

private theorem sum_matchingTerm_mul_traceFreeTensor_eq_zero {d k : ℕ} (hd : 1 ≤ d)
    (u : EuclideanSpace ℝ (Fin d)) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    {r : ℕ} (hr : 1 ≤ r) {M : Finset (Finset (Fin k))}
    (hM : M ∈ partialMatchings Finset.univ r) :
    ∑ α : Fin k → Fin d, matchingTermR Finset.univ M u α * traceFreeTensor k v α = 0 := by
  rcases mem_partialMatchings_iff.mp hM with ⟨hcard, hp, hdisj⟩
  obtain ⟨p, hpM⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
  rcases Finset.card_eq_two.mp (hp p hpM).2 with ⟨a, b, hab, rfl⟩
  let rest : (Fin k → Fin d) → ℝ :=
    fun α ↦ matchingTermR (Finset.univ \ {a, b}) (M.erase {a, b}) u α
  have hterm : ∀ α : Fin k → Fin d,
      matchingTermR Finset.univ M u α * traceFreeTensor k v α =
        if α a = α b then rest α * traceFreeTensor k v α else 0 := fun α ↦ by
    rw [← Finset.insert_erase hpM, matchingTermR_insert (Finset.notMem_erase _ _),
      Finset.image_insert, Finset.image_singleton]
    by_cases heq : α a = α b
    · rw [heq, Finset.pair_eq_singleton, Finset.card_singleton]; simp [rest]
    · simp [Finset.card_pair heq, heq]
  have hrest_upd : ∀ (α : Fin k → Fin d) (i : Fin d),
      rest (Function.update (Function.update α a i) b i) = rest α := fun α i ↦
    matchingTermR_update_of_subset (S := Finset.univ \ {a, b}) (a := a) (b := b) (fun q hq ↦ by
      have hqd := Finset.disjoint_left.mp (hdisj (Finset.mem_of_mem_erase hq) hpM
        (Finset.mem_erase.mp hq).1)
      intro x hx
      refine Finset.mem_erase.mpr ⟨fun h ↦ hqd hx (by simp [h]),
        Finset.mem_erase.mpr ⟨fun h ↦ hqd hx (by simp [h]), Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
          fun h ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at h
                     rcases h with rfl | rfl <;> exact hqd hx (by simp)⟩⟩⟩)
      (fun c hc ↦ by
        have hc1 := Finset.mem_sdiff.mp hc
        exact Finset.mem_erase.mpr ⟨fun h ↦ hc1.2 (by simp [h]),
          Finset.mem_erase.mpr ⟨fun h ↦ hc1.2 (by simp [h]), hc1.1⟩⟩)
      (u : Fin d → ℝ) α i
  have hd_ne : ((d : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  apply mul_left_cancel₀ hd_ne
  rw [mul_zero, Finset.sum_congr rfl (fun α _ ↦ hterm α), sum_ite_eq_mul_sq a b hab]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  rw [Finset.sum_congr rfl (fun i _ ↦ by rw [hrest_upd α i]), ← Finset.mul_sum,
    sum_traceFreeTensor_update_eq_zero hd hv α hab, mul_zero]

private def restrictPi {d k : ℕ} (d0 : Fin d) (S : Finset (Fin k)) :
    Finset (Fin k → Fin d) :=
  Fintype.piFinset fun c ↦ if c ∈ S then Finset.univ else {d0}

private theorem sum_restrictPi_insert {d k : ℕ} {R : Type*} [AddCommMonoid R] (d0 : Fin d)
    {T : Finset (Fin k)} {a : Fin k} (ha : a ∉ T) (F : (Fin k → Fin d) → R) :
    ∑ α ∈ restrictPi d0 (insert a T), F α =
      ∑ i : Fin d, ∑ α ∈ restrictPi d0 T, F (Function.update α a i) := by
  rw [← Finset.sum_product']; symm
  refine Finset.sum_bij (fun p _ ↦ Function.update p.2 a p.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨i, α⟩ hp; have hα := (Finset.mem_product.mp hp).2
    simp only [restrictPi, Fintype.mem_piFinset] at hα ⊢; intro c; by_cases hca : c = a
    · subst hca; simp
    · simp only [Finset.mem_insert, hca, false_or, Function.update_of_ne hca]; exact hα c
  · rintro ⟨i₁, α₁⟩ h1 ⟨i₂, α₂⟩ h2 heq
    have ha1 := (Finset.mem_product.mp h1).2; have ha2 := (Finset.mem_product.mp h2).2
    simp only [restrictPi, Fintype.mem_piFinset] at ha1 ha2
    have hi : i₁ = i₂ := by simpa using congrFun heq a
    have hα : α₁ = α₂ := by
      funext c; by_cases hca : c = a
      · subst hca; have hc1 := ha1 c; have hc2 := ha2 c
        simp only [ha, ↓reduceIte, Finset.mem_singleton] at hc1 hc2; exact hc1.trans hc2.symm
      · have hc := congrFun heq c
        simp only [Function.update_of_ne hca] at hc; exact hc
    rw [hi, hα]
  · intro β hβ; simp only [restrictPi, Fintype.mem_piFinset] at hβ
    refine ⟨(β a, Function.update β a d0), Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simp only [restrictPi, Fintype.mem_piFinset]; intro c; by_cases hca : c = a
      · subst hca; simp [ha]
      · simpa [Finset.mem_insert, hca, Function.update_of_ne hca] using hβ c
    · funext c; by_cases hca : c = a
      · subst hca; simp
      · simp [Function.update_of_ne hca]

private theorem sum_restrictPi_empty_gen {d k : ℕ} {R : Type*} [CommSemiring R] (d0 : Fin d)
    (v u : Fin d → R) (S : Finset (Fin k)) :
    ∑ α ∈ restrictPi d0 S, (∏ c ∈ S, v (α c)) * ∏ c ∈ S, u (α c) =
      (∑ i : Fin d, v i * u i) ^ S.card := by
  induction S using Finset.induction_on with
  | empty =>
    rcases Finset.card_eq_one.mp (by simp [restrictPi] :
      (restrictPi d0 (∅ : Finset (Fin k))).card = 1) with ⟨α₀, hα⟩; simp [hα]
  | insert a T ha ih =>
    rw [sum_restrictPi_insert d0 ha, Finset.card_insert_of_notMem ha, pow_succ']
    have hpt : ∀ (i : Fin d) (α : Fin k → Fin d),
        (∏ c ∈ insert a T, v (Function.update α a i c)) *
          ∏ c ∈ insert a T, u (Function.update α a i c) =
        (v i * u i) * ((∏ c ∈ T, v (α c)) * ∏ c ∈ T, u (α c)) := fun i α ↦ by
      have hv : ∏ c ∈ T, v (Function.update α a i c) = ∏ c ∈ T, v (α c) :=
        Finset.prod_congr rfl fun c hc ↦ by rw [Function.update_of_ne (by rintro rfl; exact ha hc)]
      have hu : ∏ c ∈ T, u (Function.update α a i c) = ∏ c ∈ T, u (α c) :=
        Finset.prod_congr rfl fun c hc ↦ by rw [Function.update_of_ne (by rintro rfl; exact ha hc)]
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Function.update_self, hv, hu]; ring
    simp_rw [hpt, ← Finset.mul_sum, ih, ← Finset.sum_mul]

private theorem sum_restrictPi_matching_gen {d k : ℕ} {R : Type*} [CommSemiring R] (d0 : Fin d)
    (v u : Fin d → R) (M : Finset (Finset (Fin k))) :
    ∀ S : Finset (Fin k),
      (∀ p ∈ M, p ⊆ S ∧ p.card = 2) → (M : Set (Finset (Fin k))).Pairwise Disjoint →
      ∑ α ∈ restrictPi d0 S, (∏ c ∈ S, v (α c)) * matchingTermR S M u α =
        (∑ i : Fin d, v i * v i) ^ M.card * (∑ i : Fin d, v i * u i) ^ (S.card - 2 * M.card) := by
  induction M using Finset.induction_on with
  | empty => intro S _ _; simpa [matchingTermR] using sum_restrictPi_empty_gen d0 v u S
  | insert p M' hpM' ih =>
    intro S hp hdisj
    have hpS := (hp p (Finset.mem_insert_self p M')).1
    have hp2 := (hp p (Finset.mem_insert_self p M')).2
    rcases Finset.card_eq_two.mp hp2 with ⟨a, b, hab, rfl⟩
    have haS : a ∈ S := hpS (Finset.mem_insert_self a {b})
    have hbS : b ∈ S := hpS (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    let S' : Finset (Fin k) := (S.erase a).erase b
    have hS_eq : S = insert a (insert b S') := by
      ext c; simp only [Finset.mem_insert, Finset.mem_erase, S']
      exact ⟨fun hc ↦ by
        by_cases hca : c = a
        · exact Or.inl hca
        · by_cases hcb : c = b
          · exact Or.inr (Or.inl hcb)
          · exact Or.inr (Or.inr ⟨hcb, hca, hc⟩),
        fun h ↦ h.elim (fun h1 ↦ h1 ▸ haS) (fun h1 ↦ h1.elim (fun h2 ↦ h2 ▸ hbS) (·.2.2))⟩
    have ha_not : a ∉ insert b S' := by simp [S', hab]
    have hb_not : b ∉ S' := by simp [S']
    have hS_er : S \ {a, b} = S' := by ext c; simp [S', Finset.mem_erase]; tauto
    have hM'_prop : ∀ q ∈ M', q ⊆ S' ∧ q.card = 2 := fun q hq ↦ by
      have hq' := hp q (Finset.mem_insert_of_mem hq)
      have hqd := Finset.disjoint_left.mp
        (hdisj (Finset.mem_insert_of_mem hq) (Finset.mem_insert_self _ _) (fun h ↦ hpM' (h ▸ hq)))
      exact ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hqd hx (by simp [h]),
        Finset.mem_erase.mpr ⟨fun h ↦ hqd hx (by simp [h]), hq'.1 hx⟩⟩, hq'.2⟩
    have hdisj' := hdisj.mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))
    simp_rw [matchingTermR_insert hpM', hS_er]
    have hpi_eq : restrictPi d0 S = restrictPi d0 (insert a (insert b S')) := by rw [hS_eq]
    rw [hpi_eq, sum_restrictPi_insert d0 ha_not]
    have hcomm : ∀ (i j : Fin d) (α : Fin k → Fin d),
        Function.update (Function.update α a i) b j =
          Function.update (Function.update α b j) a i :=
      fun i j α ↦ Function.update_comm hab i j α
    have hinner_i : ∀ i : Fin d,
        ∑ α ∈ restrictPi d0 (insert b S'), (∏ c ∈ S, v (Function.update α a i c)) *
          ((if (({a, b} : Finset (Fin k)).image (Function.update α a i)).card = 1
              then (1 : R) else 0) *
            matchingTermR S' M' u (Function.update α a i)) =
        (v i * v i) * ((∑ k : Fin d, v k * v k) ^ M'.card *
          (∑ k : Fin d, v k * u k) ^ (S'.card - 2 * M'.card)) := fun i ↦ by
      rw [sum_restrictPi_insert d0 hb_not]
      have hinner_j : ∀ j : Fin d,
          ∑ α ∈ restrictPi d0 S',
            (∏ c ∈ S, v (Function.update (Function.update α b j) a i c)) *
              ((if (({a, b} : Finset (Fin k)).image
                  (Function.update (Function.update α b j) a i)).card = 1
                  then (1 : R) else 0) *
                matchingTermR S' M' u (Function.update (Function.update α b j) a i)) =
          (if i = j then v i * v i else 0) * ((∑ k : Fin d, v k * v k) ^ M'.card *
            (∑ k : Fin d, v k * u k) ^ (S'.card - 2 * M'.card)) := fun j ↦ by
        have hpt : ∀ α ∈ restrictPi d0 S',
            (∏ c ∈ S, v (Function.update (Function.update α b j) a i c)) *
              ((if (({a, b} : Finset (Fin k)).image
                  (Function.update (Function.update α b j) a i)).card = 1
                  then (1 : R) else 0) *
                matchingTermR S' M' u (Function.update (Function.update α b j) a i)) =
            (if i = j then v i * v i else 0) * ((∏ c ∈ S', v (α c)) * matchingTermR S' M' u α) :=
          fun α _ ↦ by
            have hβa : Function.update (Function.update α b j) a i a = i :=
              Function.update_self _ _ _
            have hβb : Function.update (Function.update α b j) a i b = j := by
              rw [Function.update_of_ne hab.symm, Function.update_self]
            have hv' : ∏ c ∈ S', v (Function.update (Function.update α b j) a i c) =
                ∏ c ∈ S', v (α c) := Finset.prod_congr rfl fun c hc ↦ by
              simp only [Finset.mem_erase, S'] at hc
              rw [Function.update_of_ne hc.2.1, Function.update_of_ne hc.1]
            have hm' : matchingTermR S' M' u (Function.update (Function.update α b j) a i) =
                matchingTermR S' M' u α := by
              rw [matchingTermR, matchingTermR]; congr 1
              · exact Finset.prod_congr rfl fun q hq ↦ by
                  rw [Finset.image_congr fun c hc ↦ by
                    have hc' := (hM'_prop q hq).1 hc; simp only [Finset.mem_erase, S'] at hc'
                    rw [Function.update_of_ne hc'.2.1, Function.update_of_ne hc'.1]]
              · exact Finset.prod_congr rfl fun c hc ↦ by
                  have hc' := (Finset.mem_sdiff.mp hc).1; simp only [Finset.mem_erase, S'] at hc'
                  rw [Function.update_of_ne hc'.2.1, Function.update_of_ne hc'.1]
            conv_lhs => arg 1; rw [hS_eq, Finset.prod_insert ha_not, Finset.prod_insert hb_not]
            rw [hβa, hβb, hv', hm', Finset.image_insert, Finset.image_singleton, hβa, hβb]
            by_cases hij : i = j
            · subst hij; simp; ring
            · simp [Finset.card_pair hij, hij]
        rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, ih S' hM'_prop hdisj']
      rw [Finset.sum_congr rfl (fun j _ ↦ hinner_j j), ← Finset.sum_mul]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_congr rfl (fun i _ ↦ hinner_i i), ← Finset.sum_mul]
    have h1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨a, haS⟩
    have h2 : 1 ≤ (S.erase a).card := Finset.card_pos.mpr ⟨b, Finset.mem_erase.mpr ⟨hab.symm, hbS⟩⟩
    have hS'_card : S'.card = S.card - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hbS⟩),
        Finset.card_erase_of_mem haS]; omega
    rw [Finset.card_insert_of_notMem hpM', hS'_card, pow_succ',
      show S.card - 2 - 2 * M'.card = S.card - 2 * (M'.card + 1) by omega]; ring

/-- Inner product of trace-free symmetric `k`-tensors equals `traceFreePoly d k` evaluated at
`⟪u, v⟫_ℝ`: `∑ α, traceFreeTensor k u α * traceFreeTensor k v α = (traceFreePoly d k).eval ⟪u, v⟫_ℝ`
whenever `1 ≤ d`, `‖u‖ = 1`, and `‖v‖ = 1`. -/
theorem sum_traceFreeTensor_mul_traceFreeTensor {d k : ℕ} (hd : 1 ≤ d)
    {u v : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∑ α : Fin k → Fin d, traceFreeTensor k u α * traceFreeTensor k v α =
      (traceFreePoly d k).eval ⟪u, v⟫_ℝ := by
  have hL : ∑ α : Fin k → Fin d, traceFreeTensor k u α * traceFreeTensor k v α =
      ∑ r ∈ Finset.range (k / 2 + 1), traceFreeCoeff d k r *
        ∑ M ∈ partialMatchings Finset.univ r,
          ∑ α : Fin k → Fin d, matchingTermR Finset.univ M u α * traceFreeTensor k v α := by
    conv_lhs => arg 2; ext α; rw [traceFreeTensor_def, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h_inner : ∀ α : Fin k → Fin d,
        (traceFreeCoeff d k r *
            ∑ M ∈ partialMatchings Finset.univ r, matchingTermR Finset.univ M u α) *
          traceFreeTensor k v α =
        traceFreeCoeff d k r * ∑ M ∈ partialMatchings Finset.univ r,
          matchingTermR Finset.univ M u α * traceFreeTensor k v α := fun α ↦ by
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    have hmt : ∀ α : Fin k → Fin d,
        (traceFreeCoeff d k r *
            ∑ M ∈ partialMatchings Finset.univ r,
              (∏ p ∈ M, if (p.image α).card = 1 then (1 : ℝ) else 0) *
                ∏ c ∈ Finset.univ \ M.biUnion id, u (α c)) * traceFreeTensor k v α =
        traceFreeCoeff d k r * ∑ M ∈ partialMatchings Finset.univ r,
          matchingTermR Finset.univ M u α * traceFreeTensor k v α := fun α ↦ h_inner α
    rw [Finset.sum_congr rfl (fun α _ ↦ hmt α), ← Finset.mul_sum]
    exact congrArg (traceFreeCoeff d k r * ·) Finset.sum_comm
  rw [hL, Finset.sum_range_succ']
  have hkill : ∑ r ∈ Finset.range (k / 2), traceFreeCoeff d k (r + 1) *
      ∑ M ∈ partialMatchings Finset.univ (r + 1),
        ∑ α : Fin k → Fin d, matchingTermR Finset.univ M u α * traceFreeTensor k v α = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      rw [Finset.sum_eq_zero (fun M hM ↦
        sum_matchingTerm_mul_traceFreeTensor_eq_zero hd u hv (Nat.succ_pos r) hM), mul_zero]
  rw [hkill, zero_add, traceFreeCoeff_zero, one_mul, partialMatchings_zero, Finset.sum_singleton]
  have hr0 : ∑ α : Fin k → Fin d, matchingTermR Finset.univ ∅ u α * traceFreeTensor k v α =
      ∑ r ∈ Finset.range (k / 2 + 1), traceFreeCoeff d k r *
        ∑ M ∈ partialMatchings Finset.univ r,
          ∑ α : Fin k → Fin d, (∏ c : Fin k, u (α c)) * matchingTermR Finset.univ M v α := by
    have h0 : ∀ α : Fin k → Fin d, matchingTermR Finset.univ ∅ u α = ∏ c : Fin k, u (α c) :=
      fun α ↦ by simp [matchingTermR]
    simp_rw [h0, traceFreeTensor_def]
    conv_lhs => arg 2; ext α; rw [Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hmt2 : ∀ α : Fin k → Fin d,
        (∏ c : Fin k, u (α c)) * (traceFreeCoeff d k r *
          ∑ M ∈ partialMatchings Finset.univ r,
            (∏ p ∈ M, if (p.image α).card = 1 then (1 : ℝ) else 0) *
              ∏ c ∈ Finset.univ \ M.biUnion id, v (α c)) =
        traceFreeCoeff d k r * ∑ M ∈ partialMatchings Finset.univ r,
          (∏ c : Fin k, u (α c)) * matchingTermR Finset.univ M v α := fun α ↦ by
      rw [mul_left_comm, Finset.mul_sum]; rfl
    rw [Finset.sum_congr rfl (fun α _ ↦ hmt2 α), ← Finset.mul_sum]
    exact congrArg (traceFreeCoeff d k r * ·) Finset.sum_comm
  rw [hr0]
  have hpi : restrictPi (⟨0, hd⟩ : Fin d) (Finset.univ : Finset (Fin k)) = Finset.univ := by
    ext α; simp [restrictPi]
  have hu2 : ∑ i : Fin d, u i * u i = 1 := by
    have := congrArg (· ^ 2) hu; rw [EuclideanSpace.real_norm_sq_eq] at this; simpa [sq] using this
  have huv : ∑ i : Fin d, u i * v i = ⟪u, v⟫_ℝ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]
  have heval : ∀ r ∈ Finset.range (k / 2 + 1),
      ∑ M ∈ partialMatchings Finset.univ r,
        ∑ α : Fin k → Fin d, (∏ c : Fin k, u (α c)) * matchingTermR Finset.univ M v α =
      ((partialMatchings (Finset.univ : Finset (Fin k)) r).card : ℝ) * ⟪u, v⟫_ℝ ^ (k - 2 * r) :=
    fun r _ ↦ by
      have hpt : ∀ M ∈ partialMatchings (Finset.univ : Finset (Fin k)) r,
          ∑ α : Fin k → Fin d, (∏ c : Fin k, u (α c)) * matchingTermR Finset.univ M v α =
            ⟪u, v⟫_ℝ ^ (k - 2 * r) := fun M hM ↦ by
        have hM_prop := mem_partialMatchings_iff.mp hM
        rw [← hpi]
        have hres := sum_restrictPi_matching_gen (⟨0, hd⟩ : Fin d) (fun i ↦ u i) (fun i ↦ v i) M
          Finset.univ hM_prop.2.1 hM_prop.2.2
        simpa [hu2, huv, Finset.card_univ, Fintype.card_fin, hM_prop.1] using hres
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl (fun r hr ↦ by rw [heval r hr]), traceFreePoly_def,
    ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]; ring

/-- **Delsarte--Schoenberg Positive Semidefiniteness Theorem**: for any ambient dimension `1 ≤ d`,
degree `k : ℕ`, finite family of unit vectors `u : ι → EuclideanSpace ℝ (Fin d)`, and real weights
`a : ι → ℝ`, the quadratic form of `traceFreePoly d k` is nonnegative. -/
theorem sum_traceFreePoly_nonneg {d : ℕ} (hd : 1 ≤ d) (k : ℕ) {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (u : ι → EuclideanSpace ℝ (Fin d)) (hu : ∀ i ∈ s, ‖u i‖ = 1) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, a i * a j * (traceFreePoly d k).eval ⟪u i, u j⟫_ℝ := by
  have hsum : ∑ i ∈ s, ∑ j ∈ s, a i * a j * (traceFreePoly d k).eval ⟪u i, u j⟫_ℝ =
      ∑ α : Fin k → Fin d, (∑ i ∈ s, a i * traceFreeTensor k (u i) α) ^ 2 := by
    have hpt : ∀ i ∈ s, ∀ j ∈ s, a i * a j * (traceFreePoly d k).eval ⟪u i, u j⟫_ℝ =
        ∑ α : Fin k → Fin d, (a i * traceFreeTensor k (u i) α) *
          (a j * traceFreeTensor k (u j) α) := fun i hi j hj ↦ by
      rw [← sum_traceFreeTensor_mul_traceFreeTensor hd (hu i hi) (hu j hj), Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ ↦ by ring
    calc ∑ i ∈ s, ∑ j ∈ s, a i * a j * (traceFreePoly d k).eval ⟪u i, u j⟫_ℝ
        = ∑ i ∈ s, ∑ j ∈ s, ∑ α : Fin k → Fin d,
            (a i * traceFreeTensor k (u i) α) * (a j * traceFreeTensor k (u j) α) :=
          Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hpt i hi j hj
      _ = ∑ α : Fin k → Fin d, ∑ i ∈ s, ∑ j ∈ s,
            (a i * traceFreeTensor k (u i) α) * (a j * traceFreeTensor k (u j) α) := by
          conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = ∑ α : Fin k → Fin d, (∑ i ∈ s, a i * traceFreeTensor k (u i) α) ^ 2 := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hsum]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- For `2 ≤ d` and any `k : ℕ`, `(traceFreePoly d k).eval 1` is strictly positive. -/
theorem traceFreePoly_eval_one_pos {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    0 < (traceFreePoly d k).eval 1 := by
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  have hge : 0 ≤ (traceFreePoly d k).eval 1 := by
    have := sum_traceFreeTensor_mul_traceFreeTensor (d := d) (k := k) (by omega) he0 he0
    rw [real_inner_self_eq_norm_sq, he0, one_pow] at this; rw [← this]
    exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  refine lt_of_le_of_ne hge (fun h0 ↦ ?_)
  have hsum0 : ∑ α : Fin k → Fin d, traceFreeTensor k e0 α ^ 2 = 0 := by
    have := sum_traceFreeTensor_mul_traceFreeTensor (d := d) (k := k) (by omega) he0 he0
    rw [real_inner_self_eq_norm_sq, he0, one_pow, ← h0] at this; simpa [sq] using this
  have hall0 : ∀ α : Fin k → Fin d, traceFreeTensor k e0 α = 0 := fun α ↦ by
    have hle := Finset.single_le_sum (f := fun β : Fin k → Fin d ↦ traceFreeTensor k e0 β ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ α)
    rw [hsum0] at hle; exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  let w : Fin d → ℂ := fun j ↦
    if j = ⟨0, by omega⟩ then 1 else if j = ⟨1, by omega⟩ then Complex.I else 0
  have hw_sq : ∑ j : Fin d, w j * w j = 0 := by
    let i0 : Fin d := ⟨0, by omega⟩; let i1 : Fin d := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase (Finset.univ.erase i0) _
        (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase i0).erase i1, w j * w j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp [w, i0, i1, (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1,
          (Finset.mem_erase.mp hj).1]
    rw [hrest, add_zero]; simp [w, i0, i1, h01.symm, Complex.I_mul_I]
  have hw_e0 : ∑ j : Fin d, w j * (e0 j : ℂ) = 1 := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj ↦ by simp [e0, hj.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [w, e0]
  have hpi : restrictPi (⟨0, by omega⟩ : Fin d) (Finset.univ : Finset (Fin k)) = Finset.univ := by
    ext α; simp [restrictPi]
  have hsum_w : ∑ α : Fin k → Fin d, (traceFreeTensor k e0 α : ℂ) * ∏ c : Fin k, w (α c) = 1 := by
    have hcast : ∀ α : Fin k → Fin d, (traceFreeTensor k e0 α : ℂ) * ∏ c : Fin k, w (α c) =
        ∑ r ∈ Finset.range (k / 2 + 1), (traceFreeCoeff d k r : ℂ) *
          ∑ M ∈ partialMatchings Finset.univ r,
            (∏ c : Fin k, w (α c)) * matchingTermR Finset.univ M (fun j ↦ (e0 j : ℂ)) α :=
      fun α ↦ by
        rw [traceFreeTensor_def]; push_cast
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, ← Finset.mul_sum]
        refine congrArg ((traceFreeCoeff d k r : ℂ) * ·)
          (Finset.sum_congr rfl fun M _ ↦ ?_)
        have hp1 : (∏ p ∈ M, ((if (p.image α).card = 1 then (1 : ℝ) else 0 : ℝ) : ℂ)) =
            ∏ p ∈ M, if (p.image α).card = 1 then (1 : ℂ) else 0 :=
          Finset.prod_congr rfl fun p _ ↦ by split_ifs <;> simp
        rw [matchingTermR, hp1]; ring
    simp_rw [hcast]; rw [Finset.sum_comm]
    have hterm_r : ∀ r ∈ Finset.range (k / 2 + 1),
        ∑ α : Fin k → Fin d, (traceFreeCoeff d k r : ℂ) *
          ∑ M ∈ partialMatchings Finset.univ r,
            (∏ c : Fin k, w (α c)) * matchingTermR Finset.univ M (fun j ↦ (e0 j : ℂ)) α =
        if r = 0 then 1 else 0 := fun r _ ↦ by
      rw [← Finset.mul_sum, Finset.sum_comm]
      rcases r with _ | s
      · simp only [traceFreeCoeff_zero, Complex.ofReal_one, one_mul, partialMatchings_zero,
          Finset.sum_singleton, matchingTermR, Finset.prod_empty, Finset.biUnion_empty,
          Finset.sdiff_empty, ↓reduceIte]
        rw [← hpi]
        simpa [hw_e0] using sum_restrictPi_empty_gen (⟨0, by omega⟩ : Fin d) w
          (fun j ↦ (e0 j : ℂ)) Finset.univ
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero s))]
        have hM0 : ∀ M ∈ partialMatchings (Finset.univ : Finset (Fin k)) (s + 1),
            ∑ α : Fin k → Fin d, (∏ c : Fin k, w (α c)) *
              matchingTermR Finset.univ M (fun j ↦ (e0 j : ℂ)) α = 0 := fun M hM ↦ by
          have hMp := mem_partialMatchings_iff.mp hM; rw [← hpi]
          have hres := sum_restrictPi_matching_gen (⟨0, by omega⟩ : Fin d) w
            (fun j ↦ (e0 j : ℂ)) M Finset.univ hMp.2.1 hMp.2.2
          rw [hw_sq, hMp.1, zero_pow (Nat.succ_ne_zero s), zero_mul] at hres; exact hres
        rw [Finset.sum_eq_zero hM0, mul_zero]
    rw [Finset.sum_congr rfl hterm_r]; simp
  have h0 : ∑ α : Fin k → Fin d, (traceFreeTensor k e0 α : ℂ) * ∏ c : Fin k, w (α c) = 0 :=
    Finset.sum_eq_zero fun α _ ↦ by rw [hall0 α, Complex.ofReal_zero, zero_mul]
  rw [h0] at hsum_w; exact zero_ne_one hsum_w

/-- **Normalized Delsarte--Schoenberg Positive Semidefiniteness Theorem**: for `2 ≤ d` and any
`k : ℕ`, the quadratic form of `normalizedTraceFreePoly d k` on unit vectors is nonnegative. -/
theorem sum_normalizedTraceFreePoly_nonneg {d : ℕ} (hd : 2 ≤ d) (k : ℕ) {ι : Type*}
    (s : Finset ι) (a : ι → ℝ) (u : ι → EuclideanSpace ℝ (Fin d)) (hu : ∀ i ∈ s, ‖u i‖ = 1) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, a i * a j * (normalizedTraceFreePoly d k).eval ⟪u i, u j⟫_ℝ := by
  have hpos : 0 < (traceFreePoly d k).eval 1 := traceFreePoly_eval_one_pos hd k
  have hfac : ∑ i ∈ s, ∑ j ∈ s, a i * a j * (normalizedTraceFreePoly d k).eval ⟪u i, u j⟫_ℝ =
      ((traceFreePoly d k).eval 1)⁻¹ *
        ∑ i ∈ s, ∑ j ∈ s, a i * a j * (traceFreePoly d k).eval ⟪u i, u j⟫_ℝ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [normalizedTraceFreePoly_def, Polynomial.eval_mul, Polynomial.eval_C]; ring
  rw [hfac]
  exact mul_nonneg (inv_nonneg.mpr hpos.le) (sum_traceFreePoly_nonneg (by omega) k s a u hu)

/-- **Delsarte Linear Programming Upper Bound**: if `f(t) = ∑ k, c k * P_k^{(d)}(t)` with
`0 < c 0`, `0 ≤ c k`, and `f(t) ≤ 0` on `[-1, 1/2]`, then any finite family `F` of unit vectors in
`ℝ^d` (`2 ≤ d`) with pairwise inner products `≤ 1/2` has cardinality at most `f 1 / c 0`. -/
theorem card_le_of_delsarte_poly {d m : ℕ} (hd : 2 ≤ d)
    (c : Fin (m + 1) → ℝ) (hc0 : 0 < c 0) (hc : ∀ k, 0 ≤ c k)
    (f : ℝ → ℝ) (hf_eq : ∀ t : ℝ, ∑ k : Fin (m + 1), c k *
      (normalizedTraceFreePoly d k.val).eval t = f t)
    (hf_le : ∀ t ∈ Set.Icc (-1 : ℝ) (1 / 2), f t ≤ 0)
    (F : Finset (EuclideanSpace ℝ (Fin d))) (hnorm : ∀ u ∈ F, ‖u‖ = 1)
    (hinner : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → ⟪u, v⟫_ℝ ≤ 1 / 2) :
    (F.card : ℝ) ≤ f 1 / c 0 := by
  by_cases hF : F.card = 0
  · rw [hF, Nat.cast_zero]
    have h0_val : (normalizedTraceFreePoly d 0).eval 1 = 1 := by
      have hq : (traceFreePoly d 0).eval 1 = 1 := by simp [traceFreePoly_def]
      rw [normalizedTraceFreePoly_def, Polynomial.eval_mul, Polynomial.eval_C, hq, inv_one, one_mul]
    have hge : c 0 ≤ f 1 := by
      rw [← hf_eq 1, Fin.sum_univ_succ]; simp only [Fin.val_zero, h0_val, mul_one]
      refine le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ ?_)
      have hpk1 : (normalizedTraceFreePoly d k.succ.val).eval 1 = 1 := by
        rw [normalizedTraceFreePoly_def, Polynomial.eval_mul, Polynomial.eval_C,
          inv_mul_cancel₀ (traceFreePoly_eval_one_pos hd k.succ.val).ne']
      rw [hpk1, mul_one]; exact hc k.succ
    exact div_nonneg (hc0.le.trans hge) hc0.le
  · have hF_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hF)
    have hlow : c 0 * (F.card : ℝ) ^ 2 ≤ ∑ u ∈ F, ∑ v ∈ F, f ⟪u, v⟫_ℝ := by
      have hsplit := Finset.sum_le_sum (s := Finset.univ)
        (f := fun k : Fin (m + 1) ↦ if k = 0 then c 0 * ∑ u ∈ F, ∑ v ∈ F,
          (normalizedTraceFreePoly d 0).eval ⟪u, v⟫_ℝ else 0)
        (g := fun k : Fin (m + 1) ↦ c k * ∑ u ∈ F, ∑ v ∈ F,
          (normalizedTraceFreePoly d k.val).eval ⟪u, v⟫_ℝ)
        (fun k _ ↦ by
          by_cases hk : k = 0
          · subst hk; simp
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
            exact mul_nonneg (hc k)
              (by simpa using sum_normalizedTraceFreePoly_nonneg hd k.val F (fun _ ↦ 1) id hnorm))
      have h0_const : ∀ t : ℝ, (normalizedTraceFreePoly d 0).eval t = 1 := fun t ↦ by
        simp [normalizedTraceFreePoly_def, traceFreePoly_def]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h0_const, Finset.sum_const,
        nsmul_eq_mul, mul_one, ← sq] at hsplit
      refine hsplit.trans_eq ?_
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ ↦ hf_eq ⟪u, v⟫_ℝ
    have hhigh : ∑ u ∈ F, ∑ v ∈ F, f ⟪u, v⟫_ℝ ≤ (F.card : ℝ) * f 1 := by
      have hpt : ∀ u ∈ F, ∑ v ∈ F, f ⟪u, v⟫_ℝ ≤ f 1 := fun u hu ↦ by
        rw [← Finset.add_sum_erase F (fun v ↦ f ⟪u, v⟫_ℝ) hu,
          show ⟪u, u⟫_ℝ = 1 by rw [real_inner_self_eq_norm_sq, hnorm u hu, one_pow]]
        have hoff : ∑ v ∈ F.erase u, f ⟪u, v⟫_ℝ ≤ 0 := Finset.sum_nonpos fun v hv ↦ by
          have hvF := Finset.mem_of_mem_erase hv
          have habs := abs_real_inner_le_norm u v
          rw [hnorm u hu, hnorm v hvF, mul_one] at habs
          exact hf_le ⟪u, v⟫_ℝ ⟨(abs_le.mp habs).1,
            hinner u hu v hvF (Finset.mem_erase.mp hv).1.symm⟩
        linarith
      calc ∑ u ∈ F, ∑ v ∈ F, f ⟪u, v⟫_ℝ ≤ ∑ _u ∈ F, f 1 := Finset.sum_le_sum hpt
        _ = (F.card : ℝ) * f 1 := by simp
    have hmul : c 0 * (F.card : ℝ) ^ 2 ≤ (F.card : ℝ) * f 1 := hlow.trans hhigh
    rw [le_div_iff₀ hc0]; nlinarith

end TraceFreeTensors

end EuclideanGeometry
