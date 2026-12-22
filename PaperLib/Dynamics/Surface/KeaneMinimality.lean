module

public import PaperLib.Dynamics.Surface.IntervalExchange
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Keane's Minimality Theorem for Interval Exchange Transformations

This module formalizes irreducible permutations, Keane's infinite distinct orbit condition (IDOC),
and Keane's minimality theorem for interval exchange transformations on $I = [0, |\lambda|)$:

1. **Irreducible permutations (`Dynamics.IsIrreduciblePerm`)**: permutations
   $\pi \in \mathrm{Sym}(\mathrm{Fin}\,d)$ admitting no nontrivial invariant prefix
   $\{0, \dots, k - 1\}$ ($1 \le k < d$).
2. **Keane's infinite distinct orbit condition (`Dynamics.IntervalExchange.SatisfiesKeaneIDOC`)**:
   for $d \ge 2$, every interior discontinuity forward orbit
   $\mathcal{O}_+(\beta_i) = \{T^n(\beta_i) \mid n \in \mathbb{N}\}$ ($1 \le i < d$) is infinite
   and distinct interior discontinuities have disjoint forward orbits.
3. **Keane's minimality theorem**: under `SatisfiesKeaneIDOC`, $\pi$ is irreducible
   (`SatisfiesKeaneIDOC.isIrreduciblePerm`), $T$ admits no periodic points in $I$
   (`SatisfiesKeaneIDOC.iterate_ne_self`), and every forward orbit in $I$ visits every nonempty
   half-open subinterval $[a, b) \subseteq I$ (`SatisfiesKeaneIDOC.exists_iterate_mem_Ico`), hence
   is dense in $I$ (`SatisfiesKeaneIDOC.domain_subset_closure_orbit`).
4. **Irrational rotation witness and rational counterexample**: for every irrational
   $\alpha \in (0, 1) \setminus \mathbb{Q}$, the two-interval exchange
   `irrationalRotationIET α hα0 hα1` on $[0, 1)$ satisfies Keane's condition and is minimal, while
   for $\alpha = 1 / 2$ it fails Keane's condition and consists entirely of period-$2$ points on
   $[0, 1)$.

## Main declarations

- `Dynamics.IsIrreduciblePerm`: irreducibility of a permutation of $\mathrm{Fin}\,d$.
- `Dynamics.IntervalExchange.forwardOrbit`, `Dynamics.IntervalExchange.SatisfiesKeaneIDOC`:
  forward orbits and Keane's infinite distinct orbit condition.
- `Dynamics.IntervalExchange.SatisfiesKeaneIDOC.isIrreduciblePerm`: Keane's condition implies
  irreducibility of $\pi$.
- `Dynamics.IntervalExchange.SatisfiesKeaneIDOC.iterate_ne_self`: Keane's condition rules out
  periodic points in $I$.
- `Dynamics.IntervalExchange.SatisfiesKeaneIDOC.exists_iterate_mem_Ico`,
  `Dynamics.IntervalExchange.SatisfiesKeaneIDOC.domain_subset_closure_orbit`: Keane's minimality
  theorem.
- `Dynamics.irrationalRotationIET`, `Dynamics.satisfiesKeaneIDOC_irrationalRotationIET`,
  `Dynamics.exists_iterate_irrationalRotationIET_mem_Ico`,
  `Dynamics.not_satisfiesKeaneIDOC_irrationalRotationIET_half`,
  `Dynamics.exists_periodicPt_irrationalRotationIET_half`,
  `Dynamics.exists_nontrivial_satisfiesKeaneIDOC_and_not`: irrational 2-IET minimality witness and
  rational period-2 counterexample.

## References

* Daniel Chen, Sebastian Ohlig, *Associated Permutations of Complete Non-Ambiguous Trees*,
  arXiv:2210.11117 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Function Set

/-- A permutation $\pi \in \mathrm{Sym}(\mathrm{Fin}\,d)$ is irreducible if it preserves no proper
nonempty prefix $\{0, \dots, k - 1\}$ ($1 \le k < d$). -/
def IsIrreduciblePerm {d : ℕ} (π : Equiv.Perm (Fin d)) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k < d → π '' {i : Fin d | i.val < k} ≠ {i : Fin d | i.val < k}

/-- Definitional unfolding of `IsIrreduciblePerm`. -/
theorem isIrreduciblePerm_def {d : ℕ} (π : Equiv.Perm (Fin d)) :
    IsIrreduciblePerm π =
      (∀ k : ℕ, 1 ≤ k → k < d → π '' {i : Fin d | i.val < k} ≠ {i : Fin d | i.val < k}) := rfl

/-- Unfolding equivalence for `IsIrreduciblePerm`. -/
@[simp, grind =]
theorem isIrreduciblePerm_iff {d : ℕ} {π : Equiv.Perm (Fin d)} :
    IsIrreduciblePerm π ↔
      ∀ k : ℕ, 1 ≤ k → k < d → π '' {i : Fin d | i.val < k} ≠ {i : Fin d | i.val < k} := Iff.rfl

/-- Negative non-tautology witness for `IsIrreduciblePerm`: the identity permutation on `Fin 2`
preserves the proper nonempty prefix `{0}`. -/
theorem not_isIrreduciblePerm_one : ¬ IsIrreduciblePerm (1 : Equiv.Perm (Fin 2)) := fun h ↦
  h 1 le_rfl one_lt_two (by simp)

namespace IntervalExchange

variable {d : ℕ}

/-- Forward orbit $\mathcal{O}_+(x) = \{T^n(x) \mid n \in \mathbb{N}\}$ of $x \in \mathbb{R}$
under an interval exchange transformation $T$. -/
noncomputable def forwardOrbit (T : IntervalExchange d) (x : ℝ) : Set ℝ :=
  range fun n : ℕ ↦ (T : ℝ → ℝ)^[n] x

/-- Definitional unfolding of `forwardOrbit`. -/
theorem forwardOrbit_def (T : IntervalExchange d) (x : ℝ) :
    T.forwardOrbit x = range fun n : ℕ ↦ (T : ℝ → ℝ)^[n] x := rfl

/-- Membership characterization of `IntervalExchange.forwardOrbit`. -/
@[simp, grind =]
theorem mem_forwardOrbit_iff {T : IntervalExchange d} {x y : ℝ} :
    y ∈ T.forwardOrbit x ↔ ∃ n : ℕ, (T : ℝ → ℝ)^[n] x = y := Iff.rfl

/-- Keane's infinite distinct orbit condition (IDOC): $d \ge 2$, every interior discontinuity
$\beta_i$ ($1 \le i < d$) has infinite forward orbit, and distinct interior discontinuities have
disjoint forward orbits. -/
def SatisfiesKeaneIDOC (T : IntervalExchange d) : Prop :=
  2 ≤ d ∧
    (∀ i : Fin d, 1 ≤ i.val → (T.forwardOrbit (T.partEndpoint i.castSucc)).Infinite) ∧
    (∀ i j : Fin d, 1 ≤ i.val → 1 ≤ j.val → i ≠ j →
      Disjoint (T.forwardOrbit (T.partEndpoint i.castSucc))
        (T.forwardOrbit (T.partEndpoint j.castSucc)))

/-- Definitional unfolding of `SatisfiesKeaneIDOC`. -/
theorem satisfiesKeaneIDOC_def (T : IntervalExchange d) :
    T.SatisfiesKeaneIDOC = (2 ≤ d ∧
      (∀ i : Fin d, 1 ≤ i.val → (T.forwardOrbit (T.partEndpoint i.castSucc)).Infinite) ∧
      (∀ i j : Fin d, 1 ≤ i.val → 1 ≤ j.val → i ≠ j →
        Disjoint (T.forwardOrbit (T.partEndpoint i.castSucc))
          (T.forwardOrbit (T.partEndpoint j.castSucc)))) := rfl

/-- Unfolding equivalence for `IntervalExchange.SatisfiesKeaneIDOC`. -/
@[simp, grind =]
theorem satisfiesKeaneIDOC_iff {T : IntervalExchange d} :
    T.SatisfiesKeaneIDOC ↔
      2 ≤ d ∧
        (∀ i : Fin d, 1 ≤ i.val → (T.forwardOrbit (T.partEndpoint i.castSucc)).Infinite) ∧
        (∀ i j : Fin d, 1 ≤ i.val → 1 ≤ j.val → i ≠ j →
          Disjoint (T.forwardOrbit (T.partEndpoint i.castSucc))
            (T.forwardOrbit (T.partEndpoint j.castSucc))) := Iff.rfl

private lemma local_translate_of_mem_Ioo_notMem_discontinuities (T : IntervalExchange d) {x : ℝ}
    (hx : x ∈ Ioo 0 T.totalLength) (hxD : x ∉ T.discontinuities) :
    ∃ (δ : ℝ) (c : ℝ), 0 < δ ∧ Ioo (x - δ) (x + δ) ⊆ Ioo 0 T.totalLength ∧
      ∀ y ∈ Ioo (x - δ) (x + δ), T y = y + c := by
  obtain ⟨i, hxi⟩ := T.exists_mem_subinterval_of_mem_domain
    (T.domain_def ▸ Ioo_subset_Ico_self hx)
  rw [T.mem_subinterval_iff] at hxi
  have hlt_left : T.partEndpoint i.castSucc < x := by
    refine lt_of_le_of_ne hxi.1 fun heq ↦ ?_
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have hi_eq : i.castSucc = 0 := Fin.ext (by simp [Fin.val_castSucc, hi0])
      rw [hi_eq, T.partEndpoint_zero] at heq
      linarith [hx.1]
    · exact hxD (T.mem_discontinuities_iff.mpr ⟨i, hipos, heq.symm⟩)
  let δ := min (x - T.partEndpoint i.castSucc) (T.partEndpoint i.succ - x)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hlt_left) (sub_pos.mpr hxi.2)
  have hδ1 : δ ≤ x - T.partEndpoint i.castSucc := min_le_left _ _
  have hδ2 : δ ≤ T.partEndpoint i.succ - x := min_le_right _ _
  have h0_le := T.partEndpoint_nonneg i.castSucc
  have hL_ge := T.partEndpoint_le_totalLength i.succ
  refine ⟨δ, T.translation i, hδ, fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩,
    fun y hy ↦ T.apply_of_mem_subinterval ?_⟩
  rw [T.mem_subinterval_iff]
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- Under Keane's IDOC, no positive iterate of an interior discontinuity $\beta_p$ lands on an
interior discontinuity $\beta_q$. -/
theorem SatisfiesKeaneIDOC.partEndpoint_ne_iterate {T : IntervalExchange d}
    (hK : T.SatisfiesKeaneIDOC) {p q : Fin d} (hp : 1 ≤ p.val) (hq : 1 ≤ q.val)
    {m : ℕ} (hm : 1 ≤ m) :
    (T : ℝ → ℝ)^[m] (T.partEndpoint p.castSucc) ≠ T.partEndpoint q.castSucc := by
  intro heq
  rcases eq_or_ne p q with rfl | hpq
  · refine hK.2.1 p hp (((finite_Iio m).image
      (fun r : ℕ ↦ (T : ℝ → ℝ)^[r] (T.partEndpoint p.castSucc))).subset ?_)
    rintro _ ⟨n, rfl⟩
    have hmod : ∀ q_div : ℕ, (T : ℝ → ℝ)^[m * q_div + n % m] (T.partEndpoint p.castSucc) =
        (T : ℝ → ℝ)^[n % m] (T.partEndpoint p.castSucc) := by
      intro q_div
      induction q_div with
      | zero => simp
      | succ k ih =>
        have hmul : m * (k + 1) + n % m = (m * k + n % m) + m := by ring
        rw [hmul, Function.iterate_add_apply, heq, ih]
    refine ⟨n % m, Nat.mod_lt n hm, ?_⟩
    dsimp only
    rw [← hmod (n / m), Nat.div_add_mod]
  · exact disjoint_left.mp (hK.2.2 p q hp hq hpq) ⟨m, heq⟩ ⟨0, rfl⟩

/-- Keane's infinite distinct orbit condition implies irreducibility of the permutation $\pi$. -/
theorem SatisfiesKeaneIDOC.isIrreduciblePerm {T : IntervalExchange d}
    (hK : T.SatisfiesKeaneIDOC) : IsIrreduciblePerm T.perm := by
  intro k hk1 hkd hinv
  have hS_inv : ∀ j : Fin d, (T.perm j).val < k ↔ j.val < k := fun j ↦
    ⟨fun hlt ↦ by
      have hmem : T.perm j ∈ T.perm '' {i : Fin d | i.val < k} := by
        rw [hinv]; exact hlt
      rcases hmem with ⟨i, hi, hij⟩
      exact T.perm.injective hij ▸ hi,
     fun hlt ↦ by
      have hmem : T.perm j ∈ T.perm '' {i : Fin d | i.val < k} := ⟨j, hlt, rfl⟩
      rwa [hinv] at hmem⟩
  let p : Fin d := T.perm.symm ⟨k, hkd⟩
  have hp_perm : T.perm p = ⟨k, hkd⟩ := T.perm.apply_symm_apply _
  have hp_ge : k ≤ p.val := le_of_not_gt fun hlt ↦ by
    have h := (hS_inv p).mpr hlt
    rw [hp_perm] at h
    exact lt_irrefl k h
  let q : Fin d := ⟨k, hkd⟩
  have hTp : T (T.partEndpoint p.castSucc) = T.partEndpoint q.castSucc := by
    rw [T.apply_partEndpoint_castSucc_eq_add, T.partEndpoint_add_translation, hp_perm,
      T.partEndpoint_def]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_castSucc, q]
    exact hS_inv j
  exact hK.partEndpoint_ne_iterate (hk1.trans hp_ge) hk1 (le_refl 1) hTp

/-- Under Keane's IDOC, some interior discontinuity $\beta_{i_0}$ maps to $0$ under $T$. -/
theorem SatisfiesKeaneIDOC.exists_discontinuity_apply_eq_zero {T : IntervalExchange d}
    (hK : T.SatisfiesKeaneIDOC) :
    ∃ i₀ : Fin d, 1 ≤ i₀.val ∧ T (T.partEndpoint i₀.castSucc) = 0 := by
  let z : Fin d := ⟨0, T.one_le⟩
  let i₀ : Fin d := T.perm.symm z
  have hi₀_ne : i₀ ≠ z := by
    intro heq
    have hperm_z : T.perm z = z := by
      have h1 : T.perm i₀ = z := T.perm.apply_symm_apply z
      rwa [heq] at h1
    refine hK.isIrreduciblePerm 1 (le_refl 1) hK.1 ?_
    ext j
    simp only [mem_image, mem_ofPred_eq]
    refine ⟨?_, fun hj ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩
      have hx_eq : x = z := Fin.ext (by dsimp [z]; omega)
      rw [hx_eq, hperm_z]
      dsimp [z]; omega
    · have hj_eq : j = z := Fin.ext (by dsimp [z]; omega)
      exact ⟨z, by dsimp [z]; omega, hj_eq ▸ hperm_z⟩
  have hi₀_pos : 1 ≤ i₀.val := by
    by_contra! hlt
    exact hi₀_ne (Fin.ext (by dsimp [z]; omega))
  refine ⟨i₀, hi₀_pos, ?_⟩
  rw [T.apply_partEndpoint_castSucc, show T.perm i₀ = z from T.perm.apply_symm_apply z,
    show z.castSucc = (0 : Fin (d + 1)) from rfl, T.symm.partEndpoint_zero]

/-- Under Keane's IDOC, $T$ has no periodic points in $I = [0, |\lambda|)$. -/
theorem SatisfiesKeaneIDOC.iterate_ne_self {T : IntervalExchange d}
    (hK : T.SatisfiesKeaneIDOC) {x : ℝ} (hx : x ∈ T.domain) {p : ℕ} (hp : 1 ≤ p) :
    (T : ℝ → ℝ)^[p] x ≠ x := by
  classical
  intro hfix
  obtain ⟨i₀, hi₀1, hTi₀⟩ := hK.exists_discontinuity_apply_eq_zero
  have hno_per_D0 : ∀ z, (z ∈ T.discontinuities ∨ z = 0) → (T : ℝ → ℝ)^[p] z ≠ z := by
    rintro z (⟨i, hi1, rfl⟩ | rfl) hper
    · exact hK.partEndpoint_ne_iterate hi1 hi1 hp hper
    · have hp1 : T ((T : ℝ → ℝ)^[p] (T.partEndpoint i₀.castSucc)) =
          T (T.partEndpoint i₀.castSucc) := by
        rw [← Function.iterate_succ_apply' (T : ℝ → ℝ), Function.iterate_succ_apply, hTi₀, hper]
      exact hK.partEndpoint_ne_iterate hi₀1 hi₀1 hp (T.injective_coe hp1)
  let D0 : Finset ℝ := insert 0 T.finite_discontinuities.toFinset
  let B : Finset ℝ := (Finset.range p).biUnion fun j ↦ D0.image (fun s ↦ (T.symm : ℝ → ℝ)^[j] s)
  have hx_not_B : x ∉ B := by
    intro hxB
    rcases Finset.mem_biUnion.mp hxB with ⟨j, _, hj_im⟩
    rcases Finset.mem_image.mp hj_im with ⟨s, hsD0, hs_eq⟩
    have hTx : (T : ℝ → ℝ)^[j] x = s := by rw [← hs_eq, T.iterate_apply_symm_iterate]
    have hs_per : (T : ℝ → ℝ)^[p] s = s := by
      rw [← hTx, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hfix]
    have hs_or : s ∈ T.discontinuities ∨ s = 0 := by
      rcases Finset.mem_insert.mp hsD0 with rfl | hsD
      · exact Or.inr rfl
      · exact Or.inl (T.finite_discontinuities.mem_toFinset.mp hsD)
    exact hno_per_D0 s hs_or hs_per
  have h0_mem_B : (0 : ℝ) ∈ B :=
    Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr hp,
      Finset.mem_image.mpr ⟨0, Finset.mem_insert_self 0 _, rfl⟩⟩
  let B_le : Finset ℝ := B.filter (fun b ↦ b ≤ x)
  have h0_le : (0 : ℝ) ∈ B_le := Finset.mem_filter.mpr ⟨h0_mem_B, (T.mem_domain_iff.mp hx).1⟩
  let u := B_le.max' ⟨0, h0_le⟩
  have hu_B : u ∈ B := (Finset.mem_filter.mp (B_le.max'_mem _)).1
  have hu_lt_x : u < x := lt_of_le_of_ne (Finset.mem_filter.mp (B_le.max'_mem _)).2
    (fun heq ↦ hx_not_B (heq ▸ hu_B))
  have hu_nonneg : 0 ≤ u := B_le.le_max' 0 h0_le
  have hx_lt_L : x < T.totalLength := (T.mem_domain_iff.mp hx).2
  have hstep_p : ∀ j : ℕ, j ≤ p →
      ∃ c_j : ℝ, (∀ y ∈ Ico u x, (T : ℝ → ℝ)^[j] y = y + c_j) ∧
        u + c_j ∈ Ico 0 T.totalLength ∧ x + c_j ≤ T.totalLength := by
    intro j hj
    induction j with
    | zero => exact ⟨0, fun y _ ↦ by simp, ⟨by linarith, by linarith⟩, by linarith⟩
    | succ k ih =>
      obtain ⟨c_k, hk_eq, hu_dom, hx_dom⟩ := ih (Nat.le_of_succ_le hj)
      have h_no_D : ∀ z ∈ T.discontinuities, z ∉ Ioo (u + c_k) (x + c_k) := by
        intro z hzD hz_in
        let y := z - c_k
        have hy_ux : y ∈ Ioo u x := ⟨by linarith [hz_in.1], by linarith [hz_in.2]⟩
        have hTy : (T : ℝ → ℝ)^[k] y = z := by
          rw [hk_eq y (Ioo_subset_Ico_self hy_ux)]; dsimp [y]; ring
        have hy_symm : (T.symm : ℝ → ℝ)^[k] z = y := by rw [← hTy, T.iterate_symm_iterate]
        have hy_B : y ∈ B := Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hj,
          Finset.mem_image.mpr ⟨z,
            Finset.mem_insert_of_mem (T.finite_discontinuities.mem_toFinset.mpr hzD), hy_symm⟩⟩
        linarith [B_le.le_max' y (Finset.mem_filter.mpr ⟨hy_B, hy_ux.2.le⟩), hy_ux.1]
      have hk_Ioo : Ioo (u + c_k) (x + c_k) ⊆ Ioo 0 T.totalLength :=
        fun w hw ↦ ⟨by linarith [hw.1, hu_dom.1], by linarith [hw.2]⟩
      obtain ⟨i, hi_eq, huc_dom, hxc_dom⟩ :=
        T.step_translate_of_disjoint_discontinuities (by linarith) hk_Ioo h_no_D
      refine ⟨c_k + T.translation i, fun y hy ↦ ?_,
        by simpa [add_assoc] using huc_dom, by simpa [add_assoc] using hxc_dom⟩
      rw [Function.iterate_succ_apply', hk_eq y hy,
        hi_eq _ ⟨by linarith [hy.1], by linarith [hy.2]⟩]
      ring
  have hloc_iter : ∀ j : ℕ, j ≤ p →
      ∃ δ > 0, ∃ c : ℝ, ∀ y ∈ Ico (x - δ) (x + δ), (T : ℝ → ℝ)^[j] y = y + c := by
    intro j hj
    induction j with
    | zero => exact ⟨1, one_pos, 0, fun y _ ↦ by simp⟩
    | succ k ih =>
      obtain ⟨δ_k, hδk, c_k, hk_eq⟩ := ih (Nat.le_of_succ_le hj)
      have hxk : (T : ℝ → ℝ)^[k] x = x + c_k := hk_eq x ⟨by linarith, by linarith⟩
      have hxk_dom : x + c_k ∈ T.domain := hxk ▸ T.mapsTo_iterate_domain k hx
      have hxk_ne_0 : x + c_k ≠ 0 := fun h0 ↦ hx_not_B (Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_range.mpr hj, Finset.mem_image.mpr ⟨0, Finset.mem_insert_self 0 _,
          by rw [← h0, ← hxk, T.iterate_symm_iterate]⟩⟩)
      have hxk_not_D : x + c_k ∉ T.discontinuities := fun hD ↦ hx_not_B
        (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hj, Finset.mem_image.mpr
          ⟨x + c_k, Finset.mem_insert_of_mem (T.finite_discontinuities.mem_toFinset.mpr hD),
            by rw [← hxk, T.iterate_symm_iterate]⟩⟩)
      have hxk_Ioo : x + c_k ∈ Ioo 0 T.totalLength :=
        ⟨lt_of_le_of_ne (T.mem_domain_iff.mp hxk_dom).1 hxk_ne_0.symm,
          (T.mem_domain_iff.mp hxk_dom).2⟩
      obtain ⟨δ_1, c_1, hδ1, _, h1_eq⟩ :=
        T.local_translate_of_mem_Ioo_notMem_discontinuities hxk_Ioo hxk_not_D
      have hmin1 : min δ_k (δ_1 / 2) ≤ δ_k := min_le_left _ _
      have hmin2 : min δ_k (δ_1 / 2) ≤ δ_1 / 2 := min_le_right _ _
      refine ⟨min δ_k (δ_1 / 2), lt_min hδk (half_pos hδ1), c_k + c_1, fun y hy ↦ ?_⟩
      rw [Function.iterate_succ_apply', hk_eq y ⟨by linarith [hy.1], by linarith [hy.2]⟩,
        h1_eq (y + c_k) ⟨by linarith [hy.1], by linarith [hy.2]⟩]
      ring
  obtain ⟨c_p, hp_eq, _, _⟩ := hstep_p p (le_refl p)
  obtain ⟨δ_x, hδ_pos, c_x, hx_eq⟩ := hloc_iter p (le_refl p)
  have hcp_zero : c_p = 0 := by
    obtain ⟨w, hw1, hw2⟩ := exists_between (max_lt hu_lt_x (sub_lt_self x hδ_pos))
    have hw_ux : w ∈ Ico u x := ⟨((le_max_left u (x - δ_x)).trans_lt hw1).le, hw2⟩
    have hw_loc : w ∈ Ico (x - δ_x) (x + δ_x) :=
      ⟨((le_max_right u (x - δ_x)).trans_lt hw1).le, by linarith⟩
    have hcx0 : c_x = 0 := by
      have h := hx_eq x ⟨by linarith, by linarith⟩
      linarith [hfix]
    have h1 := hp_eq w hw_ux
    have h2 := hx_eq w hw_loc
    linarith
  have hu_fix : (T : ℝ → ℝ)^[p] u = u := by
    rw [hp_eq u ⟨le_rfl, hu_lt_x⟩, hcp_zero, add_zero]
  rcases Finset.mem_biUnion.mp hu_B with ⟨j, _, hj_im⟩
  rcases Finset.mem_image.mp hj_im with ⟨s, hsD0, hs_eq⟩
  have hTu : (T : ℝ → ℝ)^[j] u = s := by rw [← hs_eq, T.iterate_apply_symm_iterate]
  have hs_per : (T : ℝ → ℝ)^[p] s = s := by
    rw [← hTu, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hu_fix]
  have hs_or : s ∈ T.discontinuities ∨ s = 0 := by
    rcases Finset.mem_insert.mp hsD0 with rfl | hsD
    · exact Or.inr rfl
    · exact Or.inl (T.finite_discontinuities.mem_toFinset.mp hsD)
  exact hno_per_D0 s hs_or hs_per

private lemma symm_discontinuities_subset (T : IntervalExchange d)
    (hK : T.SatisfiesKeaneIDOC) :
    T.symm.discontinuities ⊆ T '' T.discontinuities ∪ (T : ℝ → ℝ)^[2] '' T.discontinuities := by
  rintro y hy
  rcases T.symm.mem_discontinuities_iff.mp hy with ⟨m, _, rfl⟩
  let i := T.perm.symm m
  have hTi : T (T.partEndpoint i.castSucc) = T.symm.partEndpoint m.castSucc := by
    rw [← T.perm.apply_symm_apply m, T.apply_partEndpoint_castSucc]
  rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
  · have hi_eq : i.castSucc = 0 := Fin.ext (by simp [Fin.val_castSucc, hi0])
    rw [hi_eq, T.partEndpoint_zero] at hTi
    obtain ⟨i₀, hi₀1, hTi₀⟩ := hK.exists_discontinuity_apply_eq_zero
    refine Or.inr ⟨T.partEndpoint i₀.castSucc, T.mem_discontinuities_iff.mpr ⟨i₀, hi₀1, rfl⟩, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_one, hTi₀, hTi]
  · exact Or.inl ⟨T.partEndpoint i.castSucc, T.mem_discontinuities_iff.mpr ⟨i, hipos, rfl⟩, hTi⟩

private lemma right_const_of_fin_iUnion_Ico {ι : Type*} [Finite ι]
    (u v : ι → ℝ) (W : Set ℝ) (hW : W = ⋃ α : ι, Ico (u α) (v α)) (x : ℝ) :
    ∃ δ > 0, (Ico x (x + δ) ⊆ W) ∨ Disjoint (Ico x (x + δ)) W := by
  classical
  cases nonempty_fintype ι
  by_cases hxW : x ∈ W
  · rw [hW, mem_iUnion] at hxW
    obtain ⟨α, hx1, hx2⟩ := hxW
    refine ⟨v α - x, sub_pos.mpr hx2, Or.inl fun z hz ↦ ?_⟩
    rw [hW, mem_iUnion]
    exact ⟨α, hx1.trans hz.1, by linarith [hz.2]⟩
  · let S : Finset ι := Finset.univ.filter (fun α ↦ u α < v α ∧ x < u α)
    by_cases hne : S.Nonempty
    · let δ := S.inf' hne (fun α ↦ u α - x)
      have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr fun α hα ↦
        sub_pos.mpr (Finset.mem_filter.mp hα).2.2
      refine ⟨δ, hδ, Or.inr (disjoint_left.mpr fun z hz hzW ↦ ?_)⟩
      rw [hW, mem_iUnion] at hzW
      obtain ⟨α, hz1, hz2⟩ := hzW
      by_cases hxu : x < u α
      · have hαS : α ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ α, hz1.trans_lt hz2, hxu⟩
        have hle : δ ≤ u α - x := Finset.inf'_le (fun β ↦ u β - x) hαS
        linarith [hz.2]
      · exact hxW (hW ▸ mem_iUnion.mpr ⟨α, le_of_not_gt hxu, hz.1.trans_lt hz2⟩)
    · refine ⟨1, one_pos, Or.inr (disjoint_left.mpr fun z hz hzW ↦ ?_)⟩
      rw [hW, mem_iUnion] at hzW
      obtain ⟨α, hz1, hz2⟩ := hzW
      by_cases hxu : x < u α
      · exact hne ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ α, hz1.trans_lt hz2, hxu⟩⟩
      · exact hxW (hW ▸ mem_iUnion.mpr ⟨α, le_of_not_gt hxu, hz.1.trans_lt hz2⟩)

private lemma front_step_of_mapsTo {f : ℝ → ℝ} {W D : Set ℝ} {L : ℝ}
    (hfW : ∀ z : ℝ, f z ∈ W ↔ z ∈ W)
    (hfDom : MapsTo f (Ico 0 L) (Ico 0 L))
    (hloc : ∀ w ∈ Ioo 0 L, w ∉ D →
      ∃ (δ : ℝ) (c : ℝ), 0 < δ ∧ Ioo (w - δ) (w + δ) ⊆ Ioo 0 L ∧
        ∀ y ∈ Ioo (w - δ) (w + δ), f y = y + c)
    {w : ℝ}
    (hw : w ∈ Ioo 0 L ∧ ¬ ∃ δ > 0, Ioo (w - δ) (w + δ) ⊆ W ∨ Disjoint (Ioo (w - δ) (w + δ)) W)
    (hwD : w ∉ D) :
    f w ∈ Ioo 0 L ∧
      ¬ ∃ δ > 0, Ioo (f w - δ) (f w + δ) ⊆ W ∨ Disjoint (Ioo (f w - δ) (f w + δ)) W := by
  obtain ⟨δ, c, hδ, hsub_dom, hloc_eq⟩ := hloc w hw.1 hwD
  have hfw_eq : f w = w + c := hloc_eq w ⟨by linarith, by linarith⟩
  have hfw_Ioo : f w ∈ Ioo 0 L := by
    have hl_in : w - δ / 2 ∈ Ioo (w - δ) (w + δ) := ⟨by linarith, by linarith⟩
    have hr_in : w + δ / 2 ∈ Ioo (w - δ) (w + δ) := ⟨by linarith, by linarith⟩
    have hfl := hfDom (Ioo_subset_Ico_self (hsub_dom hl_in))
    have hfr := hfDom (Ioo_subset_Ico_self (hsub_dom hr_in))
    rw [hloc_eq _ hl_in] at hfl
    rw [hloc_eq _ hr_in] at hfr
    exact ⟨by linarith [hfl.1, hfw_eq], by linarith [hfr.2, hfw_eq]⟩
  refine ⟨hfw_Ioo, fun ⟨ε, hε, hor⟩ ↦ hw.2 ⟨min δ ε, lt_min hδ hε, ?_⟩⟩
  have hm1 : min δ ε ≤ δ := min_le_left δ ε
  have hm2 : min δ ε ≤ ε := min_le_right δ ε
  rcases hor with hsub | hdisj
  · refine Or.inl fun z hz ↦ (hfW z).mp ?_
    rw [hloc_eq z ⟨by linarith [hz.1], by linarith [hz.2]⟩]
    exact hsub ⟨by linarith [hz.1, hfw_eq], by linarith [hz.2, hfw_eq]⟩
  · refine Or.inr (disjoint_left.mpr fun z hz hzW ↦ ?_)
    have hfzW : f z ∈ W := (hfW z).mpr hzW
    rw [hloc_eq z ⟨by linarith [hz.1], by linarith [hz.2]⟩] at hfzW
    exact disjoint_left.mp hdisj ⟨by linarith [hz.1, hfw_eq], by linarith [hz.2, hfw_eq]⟩ hfzW

/-- **Keane's minimality theorem**: if $T$ satisfies Keane's infinite distinct orbit condition,
then every forward orbit in $I = [0, |\lambda|)$ visits every nonempty half-open subinterval
$[a, b) \subseteq I$. -/
theorem SatisfiesKeaneIDOC.exists_iterate_mem_Ico {T : IntervalExchange d}
    (hK : T.SatisfiesKeaneIDOC) {x : ℝ} (hx : x ∈ T.domain)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hbL : b ≤ T.totalLength) :
    ∃ n : ℕ, (T : ℝ → ℝ)^[n] x ∈ Ico a b := by
  classical
  obtain ⟨M, γ, r, v, hM1, _, hγ0, hγM, hγ_mono, hunion_J, _, hconst, hsteps, hbij_J⟩ :=
    T.exists_firstReturn_partition_with_steps ha0 hab hbL
  let Idx := Σ ℓ : Fin M, Fin (r ℓ)
  have hstep_c : ∀ α : Idx, ∃ c : ℝ,
      ∀ y ∈ Ico (γ α.1.castSucc) (γ α.1.succ), (T : ℝ → ℝ)^[α.2.val] y = y + c :=
    fun α ↦ hsteps α.1 α.2.val α.2.isLt
  let u_α : Idx → ℝ := fun α ↦ γ α.1.castSucc + (hstep_c α).choose
  let v_α : Idx → ℝ := fun α ↦ γ α.1.succ + (hstep_c α).choose
  let W : Set ℝ := ⋃ α : Idx, Ico (u_α α) (v_α α)
  have hα_im : ∀ α : Idx,
      (T : ℝ → ℝ)^[α.2.val] '' Ico (γ α.1.castSucc) (γ α.1.succ) = Ico (u_α α) (v_α α) :=
    fun α ↦ (EqOn.image_eq (hstep_c α).choose_spec).trans (image_add_const_Ico _ _ _)
  have hJ_sub_W : Ico a b ⊆ W := fun y hy ↦ by
    rcases mem_iUnion.mp (hunion_J.symm ▸ hy) with ⟨ℓ, hyℓ⟩
    let α : Idx := ⟨ℓ, ⟨0, (hconst ℓ).1⟩⟩
    exact mem_iUnion.mpr ⟨α, hα_im α ▸ ⟨y, hyℓ, rfl⟩⟩
  have hW_sub_dom : W ⊆ T.domain := by
    rintro z hz
    rcases mem_iUnion.mp hz with ⟨α, hzα⟩
    rcases (hα_im α).symm ▸ hzα with ⟨y, hyℓ, rfl⟩
    have hyJ : y ∈ Ico a b := hunion_J ▸ mem_iUnion.mpr ⟨α.1, hyℓ⟩
    exact T.mapsTo_iterate_domain α.2.val
      (T.domain_def ▸ ⟨ha0.trans hyJ.1, hyJ.2.trans_le hbL⟩)
  have hTW_sub : T '' W ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    rcases mem_iUnion.mp hz with ⟨⟨ℓ, j, hj⟩, hzα⟩
    rcases (hα_im ⟨ℓ, j, hj⟩).symm ▸ hzα with ⟨y, hyℓ, rfl⟩
    dsimp only
    rw [← Function.iterate_succ_apply' (T : ℝ → ℝ)]
    by_cases hj1 : j + 1 < r ℓ
    · exact mem_iUnion.mpr ⟨⟨ℓ, j + 1, hj1⟩, hα_im ⟨ℓ, j + 1, hj1⟩ ▸ ⟨y, hyℓ, rfl⟩⟩
    · have hj_eq : j.succ = r ℓ := by omega
      have hyJ : y ∈ Ico a b := hunion_J ▸ mem_iUnion.mpr ⟨ℓ, hyℓ⟩
      have hret : (T : ℝ → ℝ)^[r ℓ] y ∈ Ico a b := by
        rw [← ((hconst ℓ).2 y hyℓ).1, ← T.firstReturnMap_apply]
        exact hbij_J.mapsTo hyJ
      rw [hj_eq]
      exact hJ_sub_W hret
  have hW_sub_TW : W ⊆ T '' W := by
    rintro z hz
    rcases mem_iUnion.mp hz with ⟨⟨ℓ, j, hj⟩, hzα⟩
    rcases (hα_im ⟨ℓ, j, hj⟩).symm ▸ hzα with ⟨y, hyℓ, rfl⟩
    dsimp only
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · simp only [Function.iterate_zero, id_eq]
      have hyJ : y ∈ Ico a b := hunion_J ▸ mem_iUnion.mpr ⟨ℓ, hyℓ⟩
      obtain ⟨w, hwJ, hTw⟩ := hbij_J.surjOn hyJ
      rcases mem_iUnion.mp (hunion_J.symm ▸ hwJ) with ⟨ℓ', hwℓ'⟩
      have hr' := ((hconst ℓ').2 w hwℓ').1
      have hr'_pos : 1 ≤ r ℓ' := (hconst ℓ').1
      rw [T.firstReturnMap_apply, hr'] at hTw
      have hw_prev : (T : ℝ → ℝ)^[r ℓ' - 1] w ∈ W :=
        mem_iUnion.mpr ⟨⟨ℓ', r ℓ' - 1, Nat.sub_lt hr'_pos Nat.one_pos⟩,
          hα_im ⟨ℓ', r ℓ' - 1, Nat.sub_lt hr'_pos Nat.one_pos⟩ ▸ ⟨w, hwℓ', rfl⟩⟩
      refine ⟨(T : ℝ → ℝ)^[r ℓ' - 1] w, hw_prev, ?_⟩
      have hsucc : (r ℓ' - 1).succ = r ℓ' := Nat.sub_add_cancel hr'_pos
      rw [← Function.iterate_succ_apply' (T : ℝ → ℝ), hsucc, hTw]
    · have hj_sub : j - 1 < r ℓ := by omega
      have hprev : (T : ℝ → ℝ)^[j - 1] y ∈ W := by
        refine mem_iUnion.mpr ⟨⟨ℓ, j - 1, hj_sub⟩, ?_⟩
        rw [← hα_im ⟨ℓ, j - 1, hj_sub⟩]
        exact ⟨y, hyℓ, rfl⟩
      refine ⟨(T : ℝ → ℝ)^[j - 1] y, hprev, ?_⟩
      have hsucc : (j - 1).succ = j := Nat.sub_add_cancel hj_pos
      rw [← Function.iterate_succ_apply' (T : ℝ → ℝ), hsucc]
  have hTW_eq : T '' W = W := Subset.antisymm hTW_sub hW_sub_TW
  have hmem_W_iff_T : ∀ z : ℝ, T z ∈ W ↔ z ∈ W := fun z ↦
    ⟨fun hTz ↦ by
      rcases hTW_eq ▸ hTz with ⟨w, hw, hwz⟩
      exact T.injective_coe hwz ▸ hw,
     fun hz ↦ hTW_eq ▸ mem_image_of_mem T hz⟩
  have hmem_W_iff_symm : ∀ z : ℝ, T.symm z ∈ W ↔ z ∈ W := fun z ↦ by
    have h := (hmem_W_iff_T (T.symm z)).symm
    rwa [T.apply_symm_apply] at h
  have hW_eq_dom : W = T.domain := by
    refine Subset.antisymm hW_sub_dom ?_
    by_contra hnot_sub
    obtain ⟨z₀, hz₀_dom, hz₀_not⟩ := not_subset.mp hnot_sub
    have hy₀_W : a ∈ W := hJ_sub_W ⟨le_rfl, hab⟩
    have hy₀_dom : a ∈ T.domain := hW_sub_dom hy₀_W
    let F_set : Set ℝ :=
      {w ∈ Ioo 0 T.totalLength |
        ¬ ∃ δ > 0, Ioo (w - δ) (w + δ) ⊆ W ∨ Disjoint (Ioo (w - δ) (w + δ)) W}
    let Ends : Finset ℝ := Finset.univ.image u_α ∪ Finset.univ.image v_α
    have hF_sub_Ends : F_set ⊆ (Ends : Set ℝ) := by
      intro w ⟨_, hw_not⟩
      by_contra hw_not_E
      let S_dist : Finset ℝ := Ends.filter (fun e ↦ e ≠ w)
      by_cases hS_ne : S_dist.Nonempty
      · let δ := S_dist.inf' hS_ne (fun e ↦ |e - w|)
        have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr fun e he ↦
          abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp he).2)
        have hδ_le : ∀ e ∈ Ends, e ≠ w → δ ≤ |e - w| := fun e he hne ↦
          Finset.inf'_le (fun e' ↦ |e' - w|) (Finset.mem_filter.mpr ⟨he, hne⟩)
        refine hw_not ⟨δ, hδ, ?_⟩
        by_cases hwW : w ∈ W
        · refine Or.inl fun z hz ↦ ?_
          rcases mem_iUnion.mp hwW with ⟨α, hw1, hw2⟩
          have huE : u_α α ∈ Ends :=
            Finset.mem_union_left _ (Finset.mem_image_of_mem u_α (Finset.mem_univ α))
          have hvE : v_α α ∈ Ends :=
            Finset.mem_union_right _ (Finset.mem_image_of_mem v_α (Finset.mem_univ α))
          have hu_le : u_α α ≤ w - δ := by
            rcases eq_or_lt_of_le hw1 with heq | hlt
            · exact (hw_not_E (heq ▸ huE)).elim
            · have hle := hδ_le (u_α α) huE hlt.ne
              rw [abs_of_neg (by linarith)] at hle
              linarith
          have hv_ge : w + δ ≤ v_α α := by
            have hle := hδ_le (v_α α) hvE hw2.ne'
            rw [abs_of_pos (by linarith)] at hle
            linarith
          exact mem_iUnion.mpr ⟨α, by linarith [hz.1], by linarith [hz.2]⟩
        · refine Or.inr (disjoint_left.mpr fun z hz hzW ↦ ?_)
          rcases mem_iUnion.mp hzW with ⟨α, hz1, hz2⟩
          have huE : u_α α ∈ Ends :=
            Finset.mem_union_left _ (Finset.mem_image_of_mem u_α (Finset.mem_univ α))
          have hvE : v_α α ∈ Ends :=
            Finset.mem_union_right _ (Finset.mem_image_of_mem v_α (Finset.mem_univ α))
          by_cases hwu : u_α α ≤ w
          · have hvw : v_α α ≤ w := le_of_not_gt fun hlt ↦ hwW (mem_iUnion.mpr ⟨α, hwu, hlt⟩)
            rcases eq_or_lt_of_le hvw with heq | hlt
            · exact hw_not_E (heq ▸ hvE)
            · have hle := hδ_le (v_α α) hvE hlt.ne
              rw [abs_of_neg (by linarith)] at hle
              linarith [hz.1]
          · push Not at hwu
            have hle := hδ_le (u_α α) huE hwu.ne'
            rw [abs_of_pos (by linarith)] at hle
            linarith [hz.2]
      · refine hw_not ⟨1, one_pos, Or.inr (disjoint_left.mpr fun z _ hzW ↦ ?_)⟩
        rcases mem_iUnion.mp hzW with ⟨α, hz1, hz2⟩
        have hu_eq : u_α α = w := by
          by_contra hne
          exact hS_ne ⟨u_α α, Finset.mem_filter.mpr ⟨Finset.mem_union_left _
            (Finset.mem_image_of_mem u_α (Finset.mem_univ α)), hne⟩⟩
        have hv_eq : v_α α = w := by
          by_contra hne
          exact hS_ne ⟨v_α α, Finset.mem_filter.mpr ⟨Finset.mem_union_right _
            (Finset.mem_image_of_mem v_α (Finset.mem_univ α)), hne⟩⟩
        linarith
    have hF_fin : F_set.Finite := Ends.finite_toSet.subset hF_sub_Ends
    have hF_nonempty : F_set.Nonempty := by
      have hex_in_Ioo : (∃ u ∈ Ioo 0 T.totalLength, u ∈ W) ∧
          (∃ v ∈ Ioo 0 T.totalLength, v ∉ W) := by
        refine ⟨?_, ?_⟩
        · obtain ⟨δy, hδy, hor_y⟩ := right_const_of_fin_iUnion_Ico u_α v_α W rfl a
          have hy_sub : Ico a (a + δy) ⊆ W :=
            hor_y.resolve_right fun hd ↦ disjoint_left.mp hd ⟨le_rfl, by linarith⟩ hy₀_W
          have hy_dom := T.mem_domain_iff.mp hy₀_dom
          let d_y := min (δy / 2) ((T.totalLength - a) / 2)
          have hdy_pos : 0 < d_y := lt_min (half_pos hδy) (half_pos (sub_pos.mpr hy_dom.2))
          have hdy1 : d_y ≤ δy / 2 := min_le_left _ _
          have hdy2 : d_y ≤ (T.totalLength - a) / 2 := min_le_right _ _
          exact ⟨a + d_y, ⟨by linarith [hy_dom.1], by linarith⟩,
            hy_sub ⟨by linarith, by linarith⟩⟩
        · obtain ⟨δz, hδz, hor_z⟩ := right_const_of_fin_iUnion_Ico u_α v_α W rfl z₀
          have hz_disj : Disjoint (Ico z₀ (z₀ + δz)) W :=
            hor_z.resolve_left fun hs ↦ hz₀_not (hs ⟨le_rfl, by linarith⟩)
          have hz_dom := T.mem_domain_iff.mp hz₀_dom
          let d_z := min (δz / 2) ((T.totalLength - z₀) / 2)
          have hdz_pos : 0 < d_z := lt_min (half_pos hδz) (half_pos (sub_pos.mpr hz_dom.2))
          have hdz1 : d_z ≤ δz / 2 := min_le_left _ _
          have hdz2 : d_z ≤ (T.totalLength - z₀) / 2 := min_le_right _ _
          exact ⟨z₀ + d_z, ⟨by linarith [hz_dom.1], by linarith⟩,
            fun hmW ↦ disjoint_left.mp hz_disj ⟨by linarith, by linarith⟩ hmW⟩
      obtain ⟨⟨p1, hp1_Ioo, hp1_W⟩, ⟨p2, hp2_Ioo, hp2_notW⟩⟩ := hex_in_Ioo
      by_contra hF_emp
      have hF_eq : F_set = ∅ := not_nonempty_iff_eq_empty.mp hF_emp
      have hopen_W : IsOpen {w ∈ Ioo 0 T.totalLength | w ∈ W} := by
        rw [Metric.isOpen_iff]
        intro w ⟨hw_Ioo, hw_W⟩
        have hex_loc : ∃ δ > 0, Ioo (w - δ) (w + δ) ⊆ W ∨ Disjoint (Ioo (w - δ) (w + δ)) W := by
          by_contra hno
          exact (hF_eq ▸ notMem_empty w) ⟨hw_Ioo, hno⟩
        obtain ⟨δ, hδ, hor⟩ := hex_loc
        have hsub : Ioo (w - δ) (w + δ) ⊆ W := hor.resolve_right fun hdisj ↦
          disjoint_left.mp hdisj ⟨by linarith, by linarith⟩ hw_W
        let rb := min δ (min w (T.totalLength - w))
        have hrb1 : rb ≤ δ := min_le_left _ _
        have hrb2 : rb ≤ w := (min_le_right _ _).trans (min_le_left _ _)
        have hrb3 : rb ≤ T.totalLength - w := (min_le_right _ _).trans (min_le_right _ _)
        refine ⟨rb, lt_min hδ (lt_min hw_Ioo.1 (sub_pos.mpr hw_Ioo.2)), fun z hz ↦ ?_⟩
        rw [Metric.mem_ball, Real.dist_eq] at hz
        have habs := abs_lt.mp hz
        exact ⟨⟨by linarith, by linarith⟩, hsub ⟨by linarith, by linarith⟩⟩
      have hopen_c : IsOpen {w ∈ Ioo 0 T.totalLength | w ∉ W} := by
        rw [Metric.isOpen_iff]
        intro w ⟨hw_Ioo, hw_notW⟩
        have hex_loc : ∃ δ > 0, Ioo (w - δ) (w + δ) ⊆ W ∨ Disjoint (Ioo (w - δ) (w + δ)) W := by
          by_contra hno
          exact (hF_eq ▸ notMem_empty w) ⟨hw_Ioo, hno⟩
        obtain ⟨δ, hδ, hor⟩ := hex_loc
        have hdisj : Disjoint (Ioo (w - δ) (w + δ)) W := hor.resolve_left fun hsub ↦
          hw_notW (hsub ⟨by linarith, by linarith⟩)
        let rb := min δ (min w (T.totalLength - w))
        have hrb1 : rb ≤ δ := min_le_left _ _
        have hrb2 : rb ≤ w := (min_le_right _ _).trans (min_le_left _ _)
        have hrb3 : rb ≤ T.totalLength - w := (min_le_right _ _).trans (min_le_right _ _)
        refine ⟨rb, lt_min hδ (lt_min hw_Ioo.1 (sub_pos.mpr hw_Ioo.2)), fun z hz ↦ ?_⟩
        rw [Metric.mem_ball, Real.dist_eq] at hz
        have habs := abs_lt.mp hz
        exact ⟨⟨by linarith, by linarith⟩, disjoint_left.mp hdisj ⟨by linarith, by linarith⟩⟩
      rcases isPreconnected_Ioo _ _ hopen_W hopen_c (fun z hz ↦ by
        by_cases hzW : z ∈ W
        · exact Or.inl ⟨hz, hzW⟩
        · exact Or.inr ⟨hz, hzW⟩)
        ⟨p1, hp1_Ioo, ⟨hp1_Ioo, hp1_W⟩⟩ ⟨p2, hp2_Ioo, ⟨hp2_Ioo, hp2_notW⟩⟩ with
        ⟨z, _, ⟨_, hzW⟩, ⟨_, hznotW⟩⟩
      exact hznotW hzW
    have hstep_F : ∀ w ∈ F_set, w ∉ T.discontinuities → T w ∈ F_set := fun w hw hwD ↦
      front_step_of_mapsTo hmem_W_iff_T (T.domain_def ▸ T.mapsTo_domain)
        (fun _ ↦ T.local_translate_of_mem_Ioo_notMem_discontinuities) hw hwD
    have hstep_F_symm : ∀ w ∈ F_set, w ∉ T.symm.discontinuities → T.symm w ∈ F_set :=
      fun w hw hwDs ↦ front_step_of_mapsTo hmem_W_iff_symm
        (by simpa only [T.symm_domain, T.domain_def] using T.symm.mapsTo_domain)
        (fun z hz hzD ↦ by
          simpa only [T.symm_totalLength] using
            T.symm.local_translate_of_mem_Ioo_notMem_discontinuities
              (by simpa only [T.symm_totalLength] using hz) hzD)
        hw hwDs
    obtain ⟨w₀, hw₀F⟩ := hF_nonempty
    have hex_fwd : ∃ n : ℕ, (T : ℝ → ℝ)^[n] w₀ ∈ T.discontinuities := by
      by_contra! hno_D
      have hall_F : ∀ n : ℕ, (T : ℝ → ℝ)^[n] w₀ ∈ F_set := by
        intro n
        induction n with
        | zero => exact hw₀F
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact hstep_F _ ih (hno_D k)
      have : Finite F_set := hF_fin
      obtain ⟨n1, n2, hne, heq_sub⟩ :=
        Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ (⟨(T : ℝ → ℝ)^[n] w₀, hall_F n⟩ : F_set))
      have heq : (T : ℝ → ℝ)^[n1] w₀ = (T : ℝ → ℝ)^[n2] w₀ := congrArg Subtype.val heq_sub
      wlog hlt : n1 < n2 generalizing n1 n2
      · exact this n2 n1 hne.symm heq_sub.symm heq.symm
          (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
      have hw_dom : (T : ℝ → ℝ)^[n1] w₀ ∈ T.domain :=
        T.domain_def ▸ Ioo_subset_Ico_self (hall_F n1).1
      have hper : (T : ℝ → ℝ)^[n2 - n1] ((T : ℝ → ℝ)^[n1] w₀) = (T : ℝ → ℝ)^[n1] w₀ := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, heq]
      exact hK.iterate_ne_self hw_dom (Nat.sub_pos_of_lt hlt) hper
    have hex_bwd : ∃ m : ℕ, (T.symm : ℝ → ℝ)^[m] w₀ ∈ T.symm.discontinuities := by
      by_contra! hno_Ds
      have hall_F : ∀ m : ℕ, (T.symm : ℝ → ℝ)^[m] w₀ ∈ F_set := by
        intro m
        induction m with
        | zero => exact hw₀F
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact hstep_F_symm _ ih (hno_Ds k)
      have : Finite F_set := hF_fin
      obtain ⟨m1, m2, hne, heq_sub⟩ :=
        Finite.exists_ne_map_eq_of_infinite
          (fun m : ℕ ↦ (⟨(T.symm : ℝ → ℝ)^[m] w₀, hall_F m⟩ : F_set))
      have heq : (T.symm : ℝ → ℝ)^[m1] w₀ = (T.symm : ℝ → ℝ)^[m2] w₀ :=
        congrArg Subtype.val heq_sub
      wlog hlt : m1 < m2 generalizing m1 m2
      · exact this m2 m1 hne.symm heq_sub.symm heq.symm
          (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
      have hw_dom : (T.symm : ℝ → ℝ)^[m2] w₀ ∈ T.domain :=
        T.domain_def ▸ Ioo_subset_Ico_self (hall_F m2).1
      have hper : (T : ℝ → ℝ)^[m2 - m1] ((T.symm : ℝ → ℝ)^[m2] w₀) =
          (T.symm : ℝ → ℝ)^[m2] w₀ := by
        have h1 : (T.symm : ℝ → ℝ)^[m2] w₀ =
            (T.symm : ℝ → ℝ)^[m2 - m1] ((T.symm : ℝ → ℝ)^[m1] w₀) := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
        conv_lhs => rw [h1]
        rw [T.iterate_apply_symm_iterate, heq]
      exact hK.iterate_ne_self hw_dom (Nat.sub_pos_of_lt hlt) hper
    obtain ⟨n, hnD⟩ := hex_fwd
    obtain ⟨m, hmDs⟩ := hex_bwd
    rcases T.mem_discontinuities_iff.mp hnD with ⟨q, hq1, hq_eq⟩
    rcases T.symm_discontinuities_subset hK hmDs with ⟨s, hsD, hs_eq⟩ | ⟨s, hsD, hs_eq⟩
    · rcases T.mem_discontinuities_iff.mp hsD with ⟨p, hp1, rfl⟩
      have hw_eq : w₀ = (T : ℝ → ℝ)^[m + 1] (T.partEndpoint p.castSucc) := by
        have h1 := T.iterate_apply_symm_iterate m w₀
        rw [← hs_eq, ← Function.iterate_succ_apply] at h1
        exact h1.symm
      have hrel : (T : ℝ → ℝ)^[n + (m + 1)] (T.partEndpoint p.castSucc) =
          T.partEndpoint q.castSucc := by
        rw [Function.iterate_add_apply, ← hw_eq, ← hq_eq]
      exact hK.partEndpoint_ne_iterate hp1 hq1 (by omega) hrel
    · rcases T.mem_discontinuities_iff.mp hsD with ⟨p, hp1, rfl⟩
      have hw_eq : w₀ = (T : ℝ → ℝ)^[m + 2] (T.partEndpoint p.castSucc) := by
        have h1 := T.iterate_apply_symm_iterate m w₀
        rw [← hs_eq, ← Function.iterate_add_apply] at h1
        exact h1.symm
      have hrel : (T : ℝ → ℝ)^[n + (m + 2)] (T.partEndpoint p.castSucc) =
          T.partEndpoint q.castSucc := by
        rw [Function.iterate_add_apply, ← hw_eq, ← hq_eq]
      exact hK.partEndpoint_ne_iterate hp1 hq1 (by omega) hrel
  have hxW : x ∈ W := hW_eq_dom.symm ▸ hx
  rcases mem_iUnion.mp hxW with ⟨⟨ℓ, j, hj⟩, hxα⟩
  rcases (hα_im ⟨ℓ, j, hj⟩).symm ▸ hxα with ⟨y, hyℓ, hxy⟩
  dsimp only at hxy
  refine ⟨r ℓ - j, ?_⟩
  have heq : (T : ℝ → ℝ)^[r ℓ - j] x = (T : ℝ → ℝ)^[r ℓ] y := by
    rw [← hxy, ← Function.iterate_add_apply, Nat.sub_add_cancel hj.le]
  rw [heq, ← ((hconst ℓ).2 y hyℓ).1, ← T.firstReturnMap_apply]
  exact hbij_J.mapsTo (hunion_J ▸ mem_iUnion.mpr ⟨ℓ, hyℓ⟩)

/-- Under Keane's IDOC, every forward orbit in $I = [0, |\lambda|)$ is dense in $I$. -/
theorem SatisfiesKeaneIDOC.domain_subset_closure_orbit {T : IntervalExchange d}
    (hK : T.SatisfiesKeaneIDOC) {x : ℝ} (hx : x ∈ T.domain) :
    T.domain ⊆ closure (T.forwardOrbit x) := by
  intro y hy
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hy_dom := T.mem_domain_iff.mp hy
  let b := min T.totalLength (y + ε)
  have hb2 : b ≤ y + ε := min_le_right T.totalLength (y + ε)
  have hyb : y < b := lt_min hy_dom.2 (lt_add_of_pos_right y hε)
  obtain ⟨n, hn⟩ := hK.exists_iterate_mem_Ico hx hy_dom.1 hyb (min_le_left _ _)
  rcases hn with ⟨hn1, hn2⟩
  refine ⟨(T : ℝ → ℝ)^[n] x, ⟨n, rfl⟩, ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end IntervalExchange

/-! ### Two-Interval Exchange Rotation Witness and Rational Counterexample -/

/-- Two-interval exchange transformation $R_\alpha = T_{((1 - \alpha, \alpha), (1\; 0))}$ on
$[0, 1)$ representing rotation by $\alpha \in (0, 1)$ modulo $1$. -/
def irrationalRotationIET (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) : IntervalExchange 2 where
  one_le := by decide
  length := ![1 - α, α]
  length_pos i := by
    fin_cases i <;> simp <;> linarith
  perm := Equiv.swap 0 1

/-- Definitional unfolding of `irrationalRotationIET`. -/
theorem irrationalRotationIET_def (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    irrationalRotationIET α hα0 hα1 =
      ⟨by decide, ![1 - α, α], fun i ↦ by fin_cases i <;> simp <;> linarith,
        Equiv.swap 0 1⟩ := rfl

/-- The total length of `irrationalRotationIET α hα0 hα1` is $1$. -/
@[simp, grind =]
theorem totalLength_irrationalRotationIET (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    (irrationalRotationIET α hα0 hα1).totalLength = 1 := by
  rw [IntervalExchange.totalLength_def, Fin.sum_univ_two]
  dsimp [irrationalRotationIET]
  ring

/-- The domain of `irrationalRotationIET α hα0 hα1` is $[0, 1)$. -/
@[simp, grind =]
theorem domain_irrationalRotationIET (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    (irrationalRotationIET α hα0 hα1).domain = Ico 0 1 := by
  rw [IntervalExchange.domain_def, totalLength_irrationalRotationIET]

/-- The interior partition endpoint $\beta_1$ of `irrationalRotationIET α hα0 hα1` is $1 - \alpha$.
-/
@[simp, grind =]
theorem partEndpoint_one_irrationalRotationIET (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    (irrationalRotationIET α hα0 hα1).partEndpoint 1 = 1 - α := by
  have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
  rw [h1, IntervalExchange.partEndpoint_succ,
    show (0 : Fin 2).castSucc = 0 from rfl, IntervalExchange.partEndpoint_zero, zero_add]
  rfl

/-- Evaluation of $R_\alpha(x) = x + \alpha$ on $[0, 1 - \alpha)$. -/
theorem apply_irrationalRotationIET_of_lt {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {x : ℝ}
    (hx0 : 0 ≤ x) (hx : x < 1 - α) :
    irrationalRotationIET α hα0 hα1 x = x + α := by
  let R := irrationalRotationIET α hα0 hα1
  have hmem : x ∈ R.subinterval 0 := by
    rw [R.mem_subinterval_iff, show (0 : Fin 2).castSucc = 0 from rfl, R.partEndpoint_zero]
    have hsucc : (0 : Fin 2).succ = 1 := rfl
    rw [hsucc, partEndpoint_one_irrationalRotationIET]
    exact ⟨hx0, hx⟩
  rw [R.apply_of_mem_subinterval hmem, R.translation_def]
  have h1 : (∑ j : Fin 2 with R.perm j < R.perm 0, R.length j) = α := by
    rw [Finset.sum_filter, Fin.sum_univ_two]
    simp [R, irrationalRotationIET]
  have h2 : (∑ j : Fin 2 with j < 0, R.length j) = 0 := by simp
  rw [h1, h2, sub_zero]

/-- Evaluation of $R_\alpha(x) = x + \alpha - 1$ on $[1 - \alpha, 1)$. -/
theorem apply_irrationalRotationIET_of_ge {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {x : ℝ}
    (hx : 1 - α ≤ x) (hx1 : x < 1) :
    irrationalRotationIET α hα0 hα1 x = x + α - 1 := by
  let R := irrationalRotationIET α hα0 hα1
  have hmem : x ∈ R.subinterval 1 := by
    rw [R.mem_subinterval_iff, Fin.castSucc_one, partEndpoint_one_irrationalRotationIET]
    have hsucc : (1 : Fin 2).succ = Fin.last 2 := rfl
    rw [hsucc, R.partEndpoint_last, totalLength_irrationalRotationIET]
    exact ⟨hx, hx1⟩
  rw [R.apply_of_mem_subinterval hmem, R.translation_def]
  have h1 : (∑ j : Fin 2 with R.perm j < R.perm 1, R.length j) = 0 := by
    have hp1 : R.perm 1 = 0 := rfl
    simp [hp1]
  have h2 : (∑ j : Fin 2 with j < 1, R.length j) = 1 - α := by
    rw [Finset.sum_filter, Fin.sum_univ_two]
    simp [R, irrationalRotationIET]
  rw [h1, h2]
  ring

private lemma exists_int_iterate_irrationalRotationIET {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    ∃ k : ℤ, ((irrationalRotationIET α hα0 hα1 : ℝ → ℝ)^[n] x = x + (n : ℝ) * α - (k : ℝ)) ∧
      (irrationalRotationIET α hα0 hα1 : ℝ → ℝ)^[n] x ∈ Ico (0 : ℝ) 1 := by
  let R := irrationalRotationIET α hα0 hα1
  induction n with
  | zero => exact ⟨0, by simp, hx⟩
  | succ m ih =>
    obtain ⟨k, hk_eq, hk_mem⟩ := ih
    rw [Function.iterate_succ_apply']
    by_cases hlt : (R : ℝ → ℝ)^[m] x < 1 - α
    · have hstep := apply_irrationalRotationIET_of_lt hα0 hα1 hk_mem.1 hlt
      refine ⟨k, ?_, ?_⟩
      · rw [hstep, hk_eq]; push_cast; ring
      · rw [hstep]; exact ⟨by linarith [hk_mem.1], by linarith⟩
    · push Not at hlt
      have hstep := apply_irrationalRotationIET_of_ge hα0 hα1 hlt hk_mem.2
      refine ⟨k + 1, ?_, ?_⟩
      · rw [hstep, hk_eq]; push_cast; ring
      · rw [hstep]; exact ⟨by linarith, by linarith [hk_mem.2]⟩

/-- For every irrational $\alpha \in (0, 1)$, the two-interval exchange $R_\alpha$ satisfies
Keane's infinite distinct orbit condition. -/
theorem satisfiesKeaneIDOC_irrationalRotationIET {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hα_irr : Irrational α) :
    (irrationalRotationIET α hα0 hα1).SatisfiesKeaneIDOC := by
  refine ⟨le_rfl, fun i hi ↦ ?_, fun i j hi hj hij ↦ ?_⟩
  · have hi_eq : i = 1 := Fin.ext (by omega)
    subst hi_eq
    rw [Fin.castSucc_one, partEndpoint_one_irrationalRotationIET, IntervalExchange.forwardOrbit_def]
    refine infinite_range_of_injective fun m n hmn ↦ ?_
    by_contra hne
    have hmem0 : 1 - α ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    obtain ⟨km, hkm, _⟩ := exists_int_iterate_irrationalRotationIET hα0 hα1 hmem0 m
    obtain ⟨kn, hkn, _⟩ := exists_int_iterate_irrationalRotationIET hα0 hα1 hmem0 n
    change (irrationalRotationIET α hα0 hα1 : ℝ → ℝ)^[m] (1 - α) =
      (irrationalRotationIET α hα0 hα1 : ℝ → ℝ)^[n] (1 - α) at hmn
    have hdiff : ((m : ℝ) - (n : ℝ)) * α = (km : ℝ) - (kn : ℝ) := by linarith
    have hmn_ne : (m : ℝ) - (n : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hne)
    have hrat : α = (((km - kn : ℤ) : ℚ) / ((m : ℤ) - (n : ℤ) : ℚ) : ℚ) := by
      push_cast
      exact (eq_div_iff hmn_ne).mpr (by linarith)
    exact hα_irr ⟨((km - kn : ℤ) : ℚ) / ((m : ℤ) - (n : ℤ) : ℚ), hrat.symm⟩
  · have hi_eq : i = 1 := Fin.ext (by omega)
    have hj_eq : j = 1 := Fin.ext (by omega)
    exact (hij (hi_eq.trans hj_eq.symm)).elim

/-- For every irrational $\alpha \in (0, 1)$, the two-interval exchange $R_\alpha$ on $[0, 1)$ is
minimal: every forward orbit in $[0, 1)$ visits every nonempty half-open subinterval
$[a, b) \subseteq [0, 1)$. -/
theorem exists_iterate_irrationalRotationIET_mem_Ico {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hα_irr : Irrational α) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) :
    ∃ n : ℕ, (irrationalRotationIET α hα0 hα1 : ℝ → ℝ)^[n] x ∈ Ico a b := by
  have hdom : x ∈ (irrationalRotationIET α hα0 hα1).domain := by
    rwa [domain_irrationalRotationIET]
  have hbL : b ≤ (irrationalRotationIET α hα0 hα1).totalLength := by
    rwa [totalLength_irrationalRotationIET]
  exact (satisfiesKeaneIDOC_irrationalRotationIET hα0 hα1 hα_irr).exists_iterate_mem_Ico
    hdom ha0 hab hbL

/-- Rational counterexample: for $\alpha = 1 / 2$, the two-interval exchange $R_{1/2}$ on $[0, 1)$
has an irreducible swap permutation yet fails Keane's infinite distinct orbit condition. -/
theorem not_satisfiesKeaneIDOC_irrationalRotationIET_half :
    IsIrreduciblePerm (irrationalRotationIET (1 / 2) (by norm_num) (by norm_num)).perm ∧
      ¬ (irrationalRotationIET (1 / 2) (by norm_num) (by norm_num)).SatisfiesKeaneIDOC := by
  let R := irrationalRotationIET (1 / 2) (by norm_num) (by norm_num)
  refine ⟨?_, fun hK ↦ ?_⟩
  · intro k hk1 hk2
    have hk_eq : k = 1 := by omega
    subst hk_eq
    intro heq
    have h0 : R.perm 0 ∈ R.perm '' {i : Fin 2 | i.val < 1} := ⟨0, by decide, rfl⟩
    rw [heq] at h0
    change (Equiv.swap (0 : Fin 2) 1 0).val < 1 at h0
    revert h0
    decide
  · have hβ : R.partEndpoint (1 : Fin 2).castSucc = 1 / 2 := by
      rw [Fin.castSucc_one, partEndpoint_one_irrationalRotationIET]; norm_num
    have h1 : R (1 / 2) = 0 := by
      rw [apply_irrationalRotationIET_of_ge (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)]
      norm_num
    have h2 : R 0 = 1 / 2 := by
      rw [apply_irrationalRotationIET_of_lt (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)]
      norm_num
    have hper : (R : ℝ → ℝ)^[2] (R.partEndpoint (1 : Fin 2).castSucc) =
        R.partEndpoint (1 : Fin 2).castSucc := by
      rw [hβ, Function.iterate_succ_apply', Function.iterate_one, h1, h2]
    exact hK.partEndpoint_ne_iterate (p := 1) (q := 1) (le_refl 1) (le_refl 1) (by decide) hper

/-- For rational $\alpha = 1 / 2$, every point of $[0, 1)$ is periodic of period $2$ under
$R_{1/2}$, showing the necessity of Keane's condition in Keane's minimality theorem. -/
theorem exists_periodicPt_irrationalRotationIET_half :
    ∀ x ∈ (irrationalRotationIET (1 / 2) (by norm_num) (by norm_num)).domain,
      (irrationalRotationIET (1 / 2) (by norm_num) (by norm_num) : ℝ → ℝ)^[2] x = x := by
  let R := irrationalRotationIET (1 / 2) (by norm_num) (by norm_num)
  intro x hx
  rw [domain_irrationalRotationIET] at hx
  by_cases hlt : x < 1 - 1 / 2
  · have hstep1 : R x = x + 1 / 2 :=
      apply_irrationalRotationIET_of_lt (by norm_num) (by norm_num) hx.1 hlt
    have hstep2 : R (x + 1 / 2) = (x + 1 / 2) + 1 / 2 - 1 :=
      apply_irrationalRotationIET_of_ge (by norm_num) (by norm_num) (by linarith [hx.1])
        (by linarith)
    rw [Function.iterate_succ_apply', Function.iterate_one, hstep1, hstep2]
    ring
  · push Not at hlt
    have hstep1 : R x = x + 1 / 2 - 1 :=
      apply_irrationalRotationIET_of_ge (by norm_num) (by norm_num) hlt hx.2
    have hstep2 : R (x + 1 / 2 - 1) = (x + 1 / 2 - 1) + 1 / 2 :=
      apply_irrationalRotationIET_of_lt (by norm_num) (by norm_num) (by linarith)
        (by linarith [hx.2])
    rw [Function.iterate_succ_apply', Function.iterate_one, hstep1, hstep2]
    ring

/-- Nontriviality witness: `IntervalExchange 2` admits both minimal transformations satisfying
Keane's IDOC ($R_{\sqrt{2}-1}$) and non-minimal periodic transformations failing Keane's IDOC
($R_{1/2}$). -/
theorem exists_nontrivial_satisfiesKeaneIDOC_and_not :
    (∃ T : IntervalExchange 2, T.SatisfiesKeaneIDOC) ∧
      (∃ T : IntervalExchange 2, IsIrreduciblePerm T.perm ∧ ¬ T.SatisfiesKeaneIDOC) := by
  have hsqrt_gt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hsqrt_lt : Real.sqrt 2 < 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hirr : Irrational (Real.sqrt 2 - 1) :=
    fun ⟨q, hq⟩ ↦ irrational_sqrt_two ⟨q + 1, by push_cast; linarith⟩
  exact ⟨⟨irrationalRotationIET (Real.sqrt 2 - 1) (by linarith) (by linarith),
    satisfiesKeaneIDOC_irrationalRotationIET _ _ hirr⟩,
    ⟨irrationalRotationIET (1 / 2) (by norm_num) (by norm_num),
      not_satisfiesKeaneIDOC_irrationalRotationIET_half⟩⟩

end Dynamics
