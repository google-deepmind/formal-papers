module

public import PaperLib.AlgebraicTopology.PersistentHomology.OneDimSublevel.IntervalDiagram
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRight

/-!
# Minimax Elder Pairing on Continuous 1D Local Minima

This module develops canonical piecewise strictly monotone extremum partitions for continuous
functions on compact intervals with finitely many local extrema, defines the local minimum set
`AlgebraicTopology.LocalMinSet` and canonical Elder death value `AlgebraicTopology.deathOfLocalMin`,
proves slot bijections to `AlgebraicTopology.sublevelDiagram`, and establishes consecutive-minimum
barrier and prominent basin-capture estimates under standard Lean axioms.

## Main declarations

- `AlgebraicTopology.not_const_Icc_of_finite_localExtrema`
- `AlgebraicTopology.finite_localExtrema_of_strictMono_partition`,
  `AlgebraicTopology.exists_strictMono_partition_of_finite_localExtrema`
- `AlgebraicTopology.LocalMinSet`, `AlgebraicTopology.deathOfLocalMin`,
  `AlgebraicTopology.lt_deathOfLocalMin`
- `AlgebraicTopology.card_localMin_eq_mult_sublevelDiagram`,
  `AlgebraicTopology.localMin_mem_supp_sublevelDiagram`,
  `AlgebraicTopology.exists_bijection_localMin_slots`
- `AlgebraicTopology.max_ge_add_two_mul_of_consecutive_localMin`,
  `AlgebraicTopology.exists_localMin_Ioo_lt_deathOfLocalMin`

## References

* Thomas Bonis, Frédéric Chazal, Bertrand Michel, Wojciech Reise, *Topological phase estimation
  method for reparameterized periodic functions*, arXiv:2205.14390 (2022) (source licensed under
  CC BY 4.0).
-/

public section

namespace AlgebraicTopology

private lemma exists_seg_of_mem_Icc :
    ∀ {n : ℕ} {z : Fin (n + 1) → ℝ} (_ : StrictMono z) (_ : 0 < n) {x : ℝ}
      (_ : x ∈ Set.Icc (z 0) (z (Fin.last n))),
      ∃ j : Fin n, x ∈ Set.Icc (z j.castSucc) (z j.succ)
  | 0, _, _, hn, _, _ => absurd hn (lt_irrefl 0)
  | n + 1, z, hz, _, x, hx => by
    by_cases hle : x ≤ z ⟨n, by omega⟩
    · rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact ⟨0, hx.1, hle.trans (hz.monotone (Fin.zero_le _))⟩
      · obtain ⟨q, hq⟩ := exists_seg_of_mem_Icc
          (hz.comp fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.mpr h) hpos ⟨hx.1, hle⟩
        exact ⟨q.castSucc, hq⟩
    · push Not at hle; exact ⟨Fin.last n, hle.le, hx.2⟩

private lemma exists_sorted_finset_grid {a b : ℝ} (hab : a < b) (S : Finset ℝ)
    (ha : a ∈ S) (hb : b ∈ S) (hIcc : ∀ x ∈ S, x ∈ Set.Icc a b) :
    ∃ (m : ℕ) (u : Fin (m + 1) → ℝ), 0 < m ∧ u 0 = a ∧ u (Fin.last m) = b ∧ StrictMono u ∧
      ∀ x : ℝ, x ∈ S ↔ ∃ p : Fin (m + 1), u p = x := by
  classical
  have hsub : ({a, b} : Finset ℝ) ⊆ S := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hxb
    · exact ha
    · exact Finset.mem_singleton.mp hxb ▸ hb
  have hcard_ge : 2 ≤ S.card := Finset.card_pair hab.ne ▸ Finset.card_le_card hsub
  let m := S.card - 1; have hcard : S.card = m + 1 := by omega
  have hz : 0 < m + 1 := by omega
  let emb := S.orderEmbOfFin hcard
  refine ⟨m, emb, by omega, ?_, ?_, emb.strictMono, fun x ↦ ?_⟩
  · change emb ⟨0, hz⟩ = a; rw [Finset.orderEmbOfFin_zero hcard hz]
    exact le_antisymm (Finset.min'_le _ a ha) (Finset.le_min' _ _ a fun y hy ↦ (hIcc y hy).1)
  · change emb ⟨m + 1 - 1, Nat.sub_lt hz Nat.one_pos⟩ = b; rw [Finset.orderEmbOfFin_last hcard hz]
    exact le_antisymm (Finset.max'_le _ _ b fun y hy ↦ (hIcc y hy).2) (Finset.le_max' _ b hb)
  · exact ⟨fun hx ↦ ⟨(S.orderIsoOfFin hcard).symm ⟨x, hx⟩,
      congrArg Subtype.val ((S.orderIsoOfFin hcard).apply_symm_apply ⟨x, hx⟩)⟩,
      fun ⟨p, hp⟩ ↦ hp ▸ Finset.orderEmbOfFin_mem S hcard p⟩

/-! ### Finite local extrema, minimax Elder pairing, barrier, and basin capture -/

/-- A function with finitely many local extrema on $[a, b]$ cannot be constant on any nondegenerate
subinterval $[u, v] \subseteq [a, b]$. -/
theorem not_const_Icc_of_finite_localExtrema {a b : ℝ} {f : ℝ → ℝ}
    (hfin : {x ∈ Set.Icc a b |
      IsLocalMinOn f (Set.Icc a b) x ∨ IsLocalMaxOn f (Set.Icc a b) x}.Finite)
    {u v : ℝ} (hu : a ≤ u) (huv : u < v) (hv : v ≤ b) :
    ¬ ∀ x ∈ Set.Icc u v, f x = f u := fun hconst ↦
  Set.Ioo_infinite huv (hfin.subset fun x hx ↦ ⟨⟨hu.trans hx.1.le, hx.2.le.trans hv⟩, Or.inl
    ((show IsLocalMin f x from Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
      le_of_eq ((hconst x ⟨hx.1.le, hx.2.le⟩).trans
        (hconst y ⟨hy.1.le, hy.2.le⟩).symm)).isLocalMinOn (Set.Icc a b))⟩)

/-- If $z_0 = a < z_1 < \dots < z_n = b$ and $f$ is strictly monotone or strictly antitone on each
subinterval $[z_j, z_{j + 1}]$, then $f$ has finitely many local extrema on $[a, b]$. -/
theorem finite_localExtrema_of_strictMono_partition {a b : ℝ} {f : ℝ → ℝ} {n : ℕ}
    {z : Fin (n + 1) → ℝ} (hz0 : z 0 = a) (hzn : z (Fin.last n) = b) (hz : StrictMono z)
    (hf_seg : ∀ j : Fin n,
      StrictMonoOn f (Set.Icc (z j.castSucc) (z j.succ)) ∨
        StrictAntiOn f (Set.Icc (z j.castSucc) (z j.succ))) :
    {x ∈ Set.Icc a b |
      IsLocalMinOn f (Set.Icc a b) x ∨ IsLocalMaxOn f (Set.Icc a b) x}.Finite := by
  refine (Set.finite_range z).subset fun x ⟨hx, hextr⟩ ↦ ?_; by_contra hx_not
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hx_not ⟨0, by linarith [hx.1, hx.2, hz0, hzn, show z (Fin.last 0) = z 0 from rfl]⟩
  · obtain ⟨j, hj⟩ := exists_seg_of_mem_Icc hz hn ⟨hz0 ▸ hx.1, hzn ▸ hx.2⟩
    have hjL : z j.castSucc < x := lt_of_le_of_ne hj.1 fun h ↦ hx_not ⟨j.castSucc, h⟩
    have hjR : x < z j.succ := lt_of_le_of_ne hj.2 fun h ↦ hx_not ⟨j.succ, h.symm⟩
    have hnhds : nhdsWithin x (Set.Icc a b) = nhds x := nhdsWithin_eq_nhds.mpr
      (Icc_mem_nhds ((hz0 ▸ hz.monotone (Fin.zero_le j.castSucc)).trans_lt hjL)
        (hjR.trans_le (hzn ▸ hz.monotone (Fin.le_last j.succ))))
    have hcontra : ∀ U ∈ nhds x, ∃ y₁ ∈ Set.Icc (z j.castSucc) (z j.succ),
        ∃ y₂ ∈ Set.Icc (z j.castSucc) (z j.succ), y₁ ∈ U ∧ y₂ ∈ U ∧ f y₁ < f x ∧ f x < f y₂ := by
      intro U hU; obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
      let r := min (ε / 2) (min ((x - z j.castSucc) / 2) ((z j.succ - x) / 2))
      have hr : 0 < r := lt_min (half_pos hε) (lt_min (by linarith) (by linarith))
      have hr1 : r ≤ ε / 2 := min_le_left _ _
      have hr2 : r ≤ (x - z j.castSucc) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hr3 : r ≤ (z j.succ - x) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have hL : x - r ∈ Set.Icc (z j.castSucc) (z j.succ) := ⟨by linarith, by linarith⟩
      have hR : x + r ∈ Set.Icc (z j.castSucc) (z j.succ) := ⟨by linarith, by linarith⟩
      have hLU : x - r ∈ U :=
        hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      have hRU : x + r ∈ U :=
        hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      rcases hf_seg j with hinc | hdec
      · exact ⟨x - r, hL, x + r, hR, hLU, hRU, hinc hL hj (by linarith), hinc hj hR (by linarith)⟩
      · exact ⟨x + r, hR, x - r, hL, hRU, hLU, hdec hj hR (by linarith), hdec hL hj (by linarith)⟩
    rcases hextr with hmin | hmax
    · have hmin' : ∀ᶠ y in nhds x, f x ≤ f y := by
        simpa [IsLocalMinOn, IsMinFilter, hnhds] using hmin
      obtain ⟨y₁, _, _, _, hy₁, _, hlt, _⟩ := hcontra _ hmin'
      have h : f x ≤ f y₁ := hy₁; linarith
    · have hmax' : ∀ᶠ y in nhds x, f y ≤ f x := by
        simpa [IsLocalMaxOn, IsMaxFilter, hnhds] using hmax
      obtain ⟨_, _, y₂, _, _, hy₂, _, hgt⟩ := hcontra _ hmax'
      have h : f y₂ ≤ f x := hy₂; linarith

/-- Every continuous function $f$ on $[a, b]$ ($a < b$) with finitely many local extrema admits a
canonical strictly increasing extremum partition on each step of which $f$ is strictly monotone or
strictly antitone. -/
theorem exists_strictMono_partition_of_finite_localExtrema {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hfin : {x ∈ Set.Icc a b |
      IsLocalMinOn f (Set.Icc a b) x ∨ IsLocalMaxOn f (Set.Icc a b) x}.Finite) :
    ∃ (n : ℕ) (z : Fin (n + 1) → ℝ), 0 < n ∧ z 0 = a ∧ z (Fin.last n) = b ∧ StrictMono z ∧
      (∀ x ∈ Set.Icc a b,
        (IsLocalMinOn f (Set.Icc a b) x ∨ IsLocalMaxOn f (Set.Icc a b) x) → ∃ p, z p = x) ∧
      ∀ j : Fin n, StrictMonoOn f (Set.Icc (z j.castSucc) (z j.succ)) ∨
        StrictAntiOn f (Set.Icc (z j.castSucc) (z j.succ)) := by
  classical
  let S : Finset ℝ := insert a (insert b hfin.toFinset)
  obtain ⟨n, z, hn, hz0, hzn, hz, hz_mem⟩ := exists_sorted_finset_grid hab S
    (Finset.mem_insert_self a _) (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
    fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact ⟨le_rfl, hab.le⟩
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact ⟨hab.le, le_rfl⟩
        · exact (hfin.mem_toFinset.mp hx2).1
  refine ⟨n, z, hn, hz0, hzn, hz, fun x hx hextr ↦ (hz_mem x).mp
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr ⟨hx, hextr⟩))),
    fun j ↦ ?_⟩
  have hj_sub : Set.Icc (z j.castSucc) (z j.succ) ⊆ Set.Icc a b := fun x hx ↦
    ⟨hz0 ▸ (hz.monotone (Fin.zero_le _)).trans hx.1, hx.2.trans (hzn ▸ hz.monotone (Fin.le_last _))⟩
  refine ContinuousOn.strictMonoOn_of_injOn_Icc' (hz Fin.castSucc_lt_succ).le (hf.mono hj_sub)
    fun s hs t ht hfst ↦ ?_; by_contra hne
  wlog hlt : s < t generalizing s t
  · exact this t ht s hs hfst.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  have hst_sub : Set.Icc s t ⊆ Set.Icc a b := fun y hy ↦ hj_sub ⟨hs.1.trans hy.1, hy.2.trans ht.2⟩
  have hne_st : (Set.Icc s t).Nonempty := Set.nonempty_Icc.mpr hlt.le
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := isCompact_Icc.exists_isMinOn hne_st (hf.mono hst_sub)
  obtain ⟨xmax, hxmax_mem, hxmax⟩ := isCompact_Icc.exists_isMaxOn hne_st (hf.mono hst_sub)
  have hmin_le : f xmin ≤ f s := hxmin ⟨le_rfl, hlt.le⟩
  have hmax_ge : f s ≤ f xmax := hxmax ⟨le_rfl, hlt.le⟩
  rcases eq_or_lt_of_le hmin_le with hmin_eq | hmin_lt
  · rcases eq_or_lt_of_le hmax_ge with hmax_eq | hmax_gt
    · exact not_const_Icc_of_finite_localExtrema hfin (hst_sub ⟨le_rfl, hlt.le⟩).1 hlt
        (hst_sub ⟨hlt.le, le_rfl⟩).2 fun y hy ↦
          le_antisymm ((hxmax hy).trans hmax_eq.symm.le) (hmin_eq ▸ hxmin hy)
    · have hoo : xmax ∈ Set.Ioo s t :=
        ⟨lt_of_le_of_ne hxmax_mem.1 fun h ↦ by linarith [h ▸ hmax_gt],
          lt_of_le_of_ne hxmax_mem.2 fun h ↦ by linarith [h ▸ hmax_gt]⟩
      obtain ⟨p, hp⟩ := (hz_mem xmax).mp (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (hfin.mem_toFinset.mpr ⟨hst_sub hxmax_mem, Or.inr ((show IsLocalMax f xmax from
          Filter.eventually_of_mem (Icc_mem_nhds hoo.1 hoo.2) hxmax).isLocalMaxOn _)⟩)))
      have h1 := hz.lt_iff_lt.mp (hp ▸ hs.1.trans_lt hoo.1)
      have h2 := hz.lt_iff_lt.mp (hp ▸ hoo.2.trans_le ht.2)
      have h1' : j.val < p.val := h1; have h2' : p.val < j.val + 1 := h2; omega
  · have hoo : xmin ∈ Set.Ioo s t := ⟨lt_of_le_of_ne hxmin_mem.1 fun h ↦ by linarith [h ▸ hmin_lt],
      lt_of_le_of_ne hxmin_mem.2 fun h ↦ by linarith [h ▸ hmin_lt]⟩
    obtain ⟨p, hp⟩ := (hz_mem xmin).mp (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (hfin.mem_toFinset.mpr ⟨hst_sub hxmin_mem, Or.inl ((show IsLocalMin f xmin from
        Filter.eventually_of_mem (Icc_mem_nhds hoo.1 hoo.2) hxmin).isLocalMinOn _)⟩)))
    have h1 := hz.lt_iff_lt.mp (hp ▸ hs.1.trans_lt hoo.1)
    have h2 := hz.lt_iff_lt.mp (hp ▸ hoo.2.trans_le ht.2)
    have h1' : j.val < p.val := h1; have h2' : p.val < j.val + 1 := h2; omega

private def finIcc {m : ℕ} (a b : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun k ↦ a ≤ k ∧ k ≤ b

private lemma mem_finIcc {m : ℕ} {a b k : Fin m} :
    k ∈ finIcc a b ↔ a ≤ k ∧ k ≤ b := by simp [finIcc]

private lemma finIcc_nonempty {m : ℕ} {a b : Fin m} (h : a ≤ b) : (finIcc a b).Nonempty :=
  ⟨a, mem_finIcc.mpr ⟨le_rfl, h⟩⟩

private def IsStrictDiscreteMin {n : ℕ} (v : Fin (n + 1) → ℝ) (q : Fin (n + 1)) : Prop :=
  (∀ h : 0 < q.val, v q < v ⟨q.val - 1, by omega⟩) ∧
    (∀ h : q.val < n, v q < v ⟨q.val + 1, by omega⟩)

private noncomputable def segMax {n : ℕ} (v : Fin (n + 1) → ℝ) (p q : Fin (n + 1)) : ℝ :=
  (finIcc (min p q) (max p q)).sup' (finIcc_nonempty min_le_max) v

private noncomputable def elderDeathVal {n : ℕ} (v : Fin (n + 1) → ℝ)
    (σ : Fin (n + 1) ≃ Fin (n + 1)) (q : Fin (n + 1)) : ℝ := by
  classical
  exact if h0 : σ.symm q = 0 then Finset.univ.sup' Finset.univ_nonempty v
    else (Finset.univ.filter fun p ↦ σ.symm p < σ.symm q).inf'
      ⟨σ 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using Fin.pos_iff_ne_zero.mpr h0⟩⟩
      (fun p ↦ segMax v p q)

private lemma lt_elderDeathVal {n : ℕ} {v : Fin (n + 1) → ℝ} (hn : 0 < n)
    (σ : Fin (n + 1) ≃ Fin (n + 1)) {q : Fin (n + 1)} (hq : IsStrictDiscreteMin v q) :
    v q < elderDeathVal v σ q := by
  classical
  dsimp [elderDeathVal]; split_ifs with h0
  · rcases Nat.eq_zero_or_pos q.val with hq0 | hq_pos
    · exact (hq.2 (hq0 ▸ hn)).trans_le (Finset.le_sup' v (Finset.mem_univ _))
    · exact (hq.1 hq_pos).trans_le (Finset.le_sup' v (Finset.mem_univ _))
  · refine (Finset.lt_inf'_iff _).mpr fun p hp ↦ ?_
    have hpq : p ≠ q := fun heq ↦ lt_irrefl _ (heq ▸ (Finset.mem_filter.mp hp).2)
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact (hq.1 (Nat.zero_lt_of_lt hlt)).trans_le (Finset.le_sup' v (mem_finIcc.mpr
        ⟨(min_eq_left hlt.le).le.trans (Fin.mk_le_mk.mpr (by change p.val < q.val at hlt; omega)),
          (Fin.mk_le_mk.mpr (Nat.sub_le q.val 1)).trans (le_max_right p q)⟩))
    · have hq_lt : q.val < n := by have := p.isLt; change q.val < p.val at hgt; omega
      exact (hq.2 hq_lt).trans_le (Finset.le_sup' v (mem_finIcc.mpr
        ⟨(min_le_right p q).trans (Fin.mk_le_mk.mpr (Nat.le_succ q.val)),
          (Fin.mk_le_mk.mpr (by change q.val < p.val at hgt; omega)).trans (le_max_left p q)⟩))

private lemma elderDeathVal_le_of_lt {n : ℕ} {v : Fin (n + 1) → ℝ}
    {σ : Fin (n + 1) ≃ Fin (n + 1)} {p q : Fin (n + 1)} (hp : σ.symm p < σ.symm q) :
    elderDeathVal v σ q ≤ segMax v p q := by
  classical
  have hne : σ.symm q ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hp)
  unfold elderDeathVal; split_ifs with h0
  · exact (hne h0).elim
  · exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)

private lemma elderDeathVal_le_sup {n : ℕ} (v : Fin (n + 1) → ℝ)
    (σ : Fin (n + 1) ≃ Fin (n + 1)) (q : Fin (n + 1)) :
    elderDeathVal v σ q ≤ Finset.univ.sup' Finset.univ_nonempty v := by
  classical
  unfold elderDeathVal; split_ifs with h0
  · exact le_rfl
  · exact (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ (σ 0),
      by simpa using Fin.pos_iff_ne_zero.mpr h0⟩)).trans
      (Finset.sup'_le _ _ fun i _ ↦ Finset.le_sup' v (Finset.mem_univ i))

private lemma gridDiagram_mult_eq_card_strictDiscreteMin {n : ℕ} {v : Fin (n + 1) → ℝ}
    (hn : 0 < n) (hne : ∀ j : Fin n, v j.castSucc ≠ v j.succ) (pt : ℝ × ℝ) :
    (gridDiagram v).mult pt = Nat.card {q : Fin (n + 1) //
      IsStrictDiscreteMin v q ∧ (v q, elderDeathVal v (Tuple.sort v) q) = pt} := by
  classical
  let σ := Tuple.sort v
  have hσ_mono : ∀ a b, σ.symm a ≤ σ.symm b → v a ≤ v b := fun a b h ↦ by
    simpa [σ] using Tuple.monotone_sort v h
  let M_min := Finset.univ.filter (IsStrictDiscreteMin v)
  let D_rhs : LocallyFiniteDiagram := ∑ q ∈ M_min.attach,
    LocallyFiniteDiagram.single (v q.val, elderDeathVal v σ q.val)
      (lt_elderDeathVal hn σ (Finset.mem_filter.mp q.property).2)
  have hgrid_eq : gridDiagram v = D_rhs := by
    apply eq_of_rectCount_eq; intro r s hrs
    have hrc_sum : ∀ T : Finset {q // q ∈ M_min}, (∑ q ∈ T, LocallyFiniteDiagram.single
        (v q.val, elderDeathVal v σ q.val)
        (lt_elderDeathVal hn σ (Finset.mem_filter.mp q.property).2)).rectCount r s =
        ∑ q ∈ T, if v q.val ≤ r ∧ s < elderDeathVal v σ q.val then 1 else 0 := fun T ↦ by
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha,
          LocallyFiniteDiagram.rectCount_add, LocallyFiniteDiagram.rectCount_single _ hrs, ih]
    rw [rectCount_gridDiagram v hrs, gridRectCount_eq, hrc_sum]; split_ifs with hs
    · let Qset := Finset.univ.filter fun q : Fin (n + 1) ↦
        IsStrictDiscreteMin v q ∧ v q ≤ r ∧ s < elderDeathVal v σ q
      have hsum_eq :
          (∑ q ∈ M_min.attach, if v q.val ≤ r ∧ s < elderDeathVal v σ q.val then 1 else 0) =
          Qset.card := by
        rw [Finset.sum_attach M_min fun q ↦ if v q ≤ r ∧ s < elderDeathVal v σ q then 1 else 0,
          ← Finset.card_filter]; congr 1; ext q; simp [M_min, Qset]
      rw [hsum_eq, ← Nat.card_eq_finsetCard]
      let rSet (l : Fin (n + 1)) := Finset.univ.filter fun u ↦ l ≤ u ∧ ∀ k, l ≤ k → k ≤ u → v k ≤ s
      have hrNe : ∀ l, v l ≤ s → (rSet l).Nonempty := fun l hl ↦
        ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, le_rfl, fun k h1 h2 ↦ le_antisymm h2 h1 ▸ hl⟩⟩
      let rEnd (l : Fin (n + 1)) (hl : v l ≤ s) := (rSet l).max' (hrNe l hl)
      have hrP : ∀ l (hl : v l ≤ s), l ≤ rEnd l hl ∧ ∀ k, l ≤ k → k ≤ rEnd l hl → v k ≤ s :=
        fun l hl ↦ (Finset.mem_filter.mp (Finset.max'_mem (rSet l) (hrNe l hl))).2
      let minSeg (l u : Fin (n + 1)) (hlu : l ≤ u) :=
        σ ((finIcc l u).inf' (finIcc_nonempty hlu) σ.symm)
      let lSet (q : Fin (n + 1)) := Finset.univ.filter fun l ↦ l ≤ q ∧ ∀ k, l ≤ k → k ≤ q → v k ≤ s
      have hlNe : ∀ q, v q ≤ s → (lSet q).Nonempty := fun q hq ↦
        ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, le_rfl, fun k h1 h2 ↦ le_antisymm h1 h2 ▸ hq⟩⟩
      let lEnd (q : Fin (n + 1)) (hq : v q ≤ s) := (lSet q).min' (hlNe q hq)
      have hlP : ∀ q (hq : v q ≤ s), lEnd q hq ≤ q ∧ ∀ k, lEnd q hq ≤ k → k ≤ q → v k ≤ s :=
        fun q hq ↦ (Finset.mem_filter.mp (Finset.min'_mem (lSet q) (hlNe q hq))).2
      have hmin_mem : ∀ l u (hlu : l ≤ u), minSeg l u hlu ∈ finIcc l u := fun l u hlu ↦ by
        obtain ⟨k, hk, heq⟩ := Finset.exists_mem_eq_inf' (finIcc_nonempty hlu) σ.symm
        dsimp [minSeg]; rw [heq, σ.apply_symm_apply]; exact hk
      have hmin_le : ∀ l u (hlu : l ≤ u) k, k ∈ finIcc l u →
          σ.symm (minSeg l u hlu) ≤ σ.symm k := fun l u hlu k hk ↦ by
        dsimp [minSeg]; rw [σ.symm_apply_apply]; exact Finset.inf'_le _ hk
      have hto : ∀ l, IsLeftEndMeeting v r s l →
          ∃ hl : v l ≤ s, minSeg l (rEnd l hl) (hrP l hl).1 ∈ Qset := fun l hlM ↦ by
        obtain ⟨hprev, j, hlj, hseg_j, hj_r⟩ := (isLeftEndMeeting_iff v r s l).mp hlM
        have hl_s : v l ≤ s := hseg_j l le_rfl hlj; refine ⟨hl_s, ?_⟩
        let u := rEnd l hl_s; have huP := hrP l hl_s
        have hju : j ≤ u :=
          Finset.le_max' (rSet l) j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlj, hseg_j⟩)
        have hu_next : ∀ hu : u.val < n, s < v ⟨u.val + 1, by omega⟩ := fun hu ↦ by
          by_contra hle; push Not at hle
          have hmem : (⟨u.val + 1, by omega⟩ : Fin (n + 1)) ∈ rSet l :=
            Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, huP.1.trans (Fin.mk_le_mk.mpr (Nat.le_succ u.val)),
                fun k hlk hku ↦ (eq_or_lt_of_le hku).elim (fun h ↦ h ▸ hle)
                  fun h ↦ huP.2 k hlk (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp h))⟩
          exact absurd (Finset.le_max' (rSet l) _ hmem)
            (not_le_of_gt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self u.val)))
        let q := minSeg l u huP.1; have hqI : l ≤ q ∧ q ≤ u := mem_finIcc.mp (hmin_mem l u huP.1)
        have hvq_r : v q ≤ r :=
          (hσ_mono q j (hmin_le l u huP.1 j (mem_finIcc.mpr ⟨hlj, hju⟩))).trans hj_r
        have hq_min : IsStrictDiscreteMin v q := ⟨fun hq0 ↦ by
          rcases eq_or_lt_of_le hqI.1 with hlq | hgt
          · exact (hvq_r.trans_lt hrs).trans (by simpa [hlq] using hprev (hlq.symm ▸ hq0))
          · have hgtv : l.val < q.val := hgt
            have hv_diff : v q ≠ v ⟨q.val - 1, by omega⟩ := fun heq ↦
              hne ⟨q.val - 1, by omega⟩
                (heq.symm.trans (congrArg v (Fin.ext (by dsimp; omega))).symm)
            exact lt_of_le_of_ne (hσ_mono q _ (hmin_le l u huP.1 _ (mem_finIcc.mpr
              ⟨Fin.mk_le_mk.mpr (by omega),
                (Fin.mk_le_mk.mpr (Nat.sub_le q.val 1)).trans hqI.2⟩))) hv_diff,
          fun hqn ↦ by
          rcases eq_or_lt_of_le hqI.2 with hqu | hlt
          · exact (hvq_r.trans_lt hrs).trans (by simpa [hqu] using hu_next (hqu ▸ hqn))
          · exact lt_of_le_of_ne (hσ_mono q _ (hmin_le l u huP.1 _ (mem_finIcc.mpr
              ⟨hqI.1.trans (Fin.mk_le_mk.mpr (Nat.le_succ q.val)),
                Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hlt))⟩))) (hne ⟨q.val, hqn⟩)⟩
        have hs_lt : s < elderDeathVal v σ q := by
          unfold elderDeathVal; split_ifs with h0
          · exact hs
          · refine (Finset.lt_inf'_iff _).mpr fun p hp ↦ ?_
            have hp_not : p ∉ finIcc l u := fun hpI ↦
              not_le_of_gt (Finset.mem_filter.mp hp).2 (hmin_le l u huP.1 p hpI)
            rw [mem_finIcc, not_and_or] at hp_not; rcases hp_not with hpl | hpu
            · push Not at hpl; have hplv : p.val < l.val := hpl
              exact (hprev (Nat.zero_lt_of_lt hplv)).trans_le (Finset.le_sup' v (mem_finIcc.mpr
                ⟨(min_eq_left (hpl.le.trans hqI.1)).le.trans (Fin.mk_le_mk.mpr (by omega)),
                  (Fin.mk_le_mk.mpr (Nat.sub_le l.val 1)).trans (hqI.1.trans (le_max_right p q))⟩))
            · push Not at hpu; have hpuv : u.val < p.val := hpu
              have hun : u.val < n := by have := p.isLt; omega
              exact (hu_next hun).trans_le (Finset.le_sup' v (mem_finIcc.mpr
                ⟨(min_le_right p q).trans (hqI.2.trans (Fin.mk_le_mk.mpr (Nat.le_succ u.val))),
                  (Fin.mk_le_mk.mpr (by omega)).trans (le_max_left p q)⟩))
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq_min, hvq_r, hs_lt⟩
      have hinv : ∀ q (hqQ : q ∈ Qset),
          IsLeftEndMeeting v r s (lEnd q ((Finset.mem_filter.mp hqQ).2.2.1.trans hrs.le)) :=
        fun q hqQ ↦ by
        obtain ⟨_, _, hvq_r, _⟩ := Finset.mem_filter.mp hqQ
        have hqs : v q ≤ s := hvq_r.trans hrs.le
        let l := lEnd q hqs; have hlP := hlP q hqs
        refine (isLeftEndMeeting_iff v r s l).mpr ⟨fun hl0 ↦ ?_, q, hlP.1, hlP.2, hvq_r⟩
        by_contra hle; push Not at hle
        exact absurd (Finset.min'_le (lSet q) (⟨l.val - 1, by omega⟩ : Fin (n + 1))
          (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Fin.mk_le_mk.mpr (Nat.sub_le l.val 1)).trans hlP.1,
              fun k hlk hkq ↦ (eq_or_lt_of_le hlk).elim (fun h ↦ h ▸ hle)
                fun h ↦ hlP.2 k (Fin.le_def.mpr (Nat.le_of_pred_lt (Fin.lt_def.mp h))) hkq⟩))
          (not_le_of_gt (Fin.mk_lt_mk.mpr (Nat.sub_lt hl0 Nat.one_pos)))
      exact Nat.card_congr
        { toFun := fun ⟨l, hl⟩ ↦
            ⟨minSeg l (rEnd l (hto l hl).1) (hrP l (hto l hl).1).1, (hto l hl).2⟩
          invFun := fun ⟨q, hq⟩ ↦
            ⟨lEnd q ((Finset.mem_filter.mp hq).2.2.1.trans hrs.le), hinv q hq⟩
          left_inv := fun ⟨l, hl⟩ ↦ Subtype.ext <| by
            dsimp only; obtain ⟨hprev, _⟩ := (isLeftEndMeeting_iff v r s l).mp hl
            let u := rEnd l (hto l hl).1; have huP := hrP l (hto l hl).1
            have hqI := mem_finIcc.mp (hmin_mem l u huP.1)
            refine le_antisymm (Finset.min'_le (lSet _) l (Finset.mem_filter.mpr
              ⟨Finset.mem_univ l, hqI.1, fun k hlk hkq ↦ huP.2 k hlk (hkq.trans hqI.2)⟩))
              (Finset.le_min' (lSet _) _ _ fun l' hl' ↦ ?_)
            obtain ⟨_, _, hl's⟩ := Finset.mem_filter.mp hl'; by_contra hlt; push Not at hlt
            have hv : l'.val < l.val := hlt
            linarith [hprev (Nat.zero_lt_of_lt hv), hl's ⟨l.val - 1, by omega⟩
              (Fin.mk_le_mk.mpr (by omega)) ((Fin.mk_le_mk.mpr (Nat.sub_le l.val 1)).trans hqI.1)]
          right_inv := fun ⟨q, hq⟩ ↦ Subtype.ext <| by
            dsimp only; obtain ⟨_, _, hvq_r, hs_lt⟩ := Finset.mem_filter.mp hq
            let l := lEnd q (hvq_r.trans hrs.le); have hlP := hlP q (hvq_r.trans hrs.le)
            let u := rEnd l (hto l (hinv q hq)).1; have huP := hrP l (hto l (hinv q hq)).1
            have hqu : q ≤ u :=
              Finset.le_max' (rSet l) q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hlP.1, hlP.2⟩)
            let p := minSeg l u huP.1; have hpI := mem_finIcc.mp (hmin_mem l u huP.1)
            rcases eq_or_lt_of_le (hmin_le l u huP.1 q (mem_finIcc.mpr ⟨hlP.1, hqu⟩)) with heq | hpq
            · exact σ.symm.injective heq
            · have h1 : s < segMax v p q := lt_of_lt_of_le hs_lt (elderDeathVal_le_of_lt hpq)
              have h2 : segMax v p q ≤ s := Finset.sup'_le _ _ fun k hk ↦ by
                obtain ⟨hk1, hk2⟩ := mem_finIcc.mp hk
                exact huP.2 k ((le_min hpI.1 hlP.1).trans hk1) (hk2.trans (max_le hpI.2 hqu))
              linarith }
    · exact (Finset.sum_eq_zero fun q _ ↦ ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦
        (hs (h.trans_le (elderDeathVal_le_sup v σ q.val))).elim).symm
  rw [hgrid_eq]
  have hmult_sum : ∀ T : Finset {q // q ∈ M_min}, (∑ q ∈ T, LocallyFiniteDiagram.single
      (v q.val, elderDeathVal v σ q.val)
      (lt_elderDeathVal hn σ (Finset.mem_filter.mp q.property).2)).mult pt =
      ∑ q ∈ T, if pt = (v q.val, elderDeathVal v σ q.val) then 1 else 0 := fun T ↦ by
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha,
        LocallyFiniteDiagram.add_mult, LocallyFiniteDiagram.single_mult, ih]
  rw [hmult_sum, Finset.sum_attach M_min fun q ↦
      if pt = (v q, elderDeathVal v σ q) then 1 else 0,
    ← Finset.card_filter, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun q ↦ by simp [M_min, σ, eq_comm])

private lemma isLocalMinOn_vertex_iff {a b : ℝ} {f : ℝ → ℝ} {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz0 : z 0 = a) (hzn : z (Fin.last n) = b) (hz : StrictMono z)
    (hf_seg : ∀ j : Fin n, StrictMonoOn f (Set.Icc (z j.castSucc) (z j.succ)) ∨
      StrictAntiOn f (Set.Icc (z j.castSucc) (z j.succ))) (q : Fin (n + 1)) :
    IsLocalMinOn f (Set.Icc a b) (z q) ↔ IsStrictDiscreteMin (f ∘ z) q := by
  refine ⟨fun hmin ↦ ?_, fun hq ↦ ?_⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hmin
    refine ⟨fun hq0 ↦ ?_, fun hqn ↦ ?_⟩
    · let j : Fin n := ⟨q.val - 1, by omega⟩
      have hjs : j.succ = q := Fin.ext (by dsimp [j]; omega)
      rcases hf_seg j with hinc | hdec
      · let y := max (z j.castSucc) (z q - ε / 2)
        have hlt : y < z q := max_lt (hjs ▸ hz (Fin.castSucc_lt_succ (i := j))) (by linarith)
        have hge : z j.castSucc ≤ y := le_max_left _ _
        have h1 : f y < f (z j.succ) := hinc ⟨hge, (hjs.symm ▸ hlt).le⟩
          ⟨(hz (Fin.castSucc_lt_succ (i := j))).le, le_rfl⟩ (hjs.symm ▸ hlt)
        have h2 : f (z q) ≤ f y := hball ⟨by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
          linarith [le_max_right (z j.castSucc) (z q - ε / 2)],
          ⟨hz0 ▸ (hz.monotone (Fin.zero_le _)).trans hge,
            hlt.le.trans (hzn ▸ hz.monotone (Fin.le_last _))⟩⟩
        rw [hjs] at h1; linarith
      · simpa [j, hjs] using hdec ⟨le_rfl, (hz (Fin.castSucc_lt_succ (i := j))).le⟩
          ⟨(hz (Fin.castSucc_lt_succ (i := j))).le, le_rfl⟩ (hz (Fin.castSucc_lt_succ (i := j)))
    · let j : Fin n := ⟨q.val, hqn⟩; have hjc : j.castSucc = q := Fin.ext rfl
      rcases hf_seg j with hinc | hdec
      · simpa [j, hjc] using hinc ⟨le_rfl, (hz (Fin.castSucc_lt_succ (i := j))).le⟩
          ⟨(hz (Fin.castSucc_lt_succ (i := j))).le, le_rfl⟩ (hz (Fin.castSucc_lt_succ (i := j)))
      · let y := min (z j.succ) (z q + ε / 2)
        have hgt : z q < y := lt_min (hjc ▸ hz (Fin.castSucc_lt_succ (i := j))) (by linarith)
        have hle : y ≤ z j.succ := min_le_left _ _
        have h1 : f y < f (z j.castSucc) :=
          hdec ⟨le_rfl, (hjc.symm ▸ hgt).le.trans hle⟩ ⟨(hjc.symm ▸ hgt).le, hle⟩ (hjc.symm ▸ hgt)
        have h2 : f (z q) ≤ f y := hball ⟨by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
          linarith [min_le_right (z j.succ) (z q + ε / 2)],
          ⟨hz0 ▸ (hz.monotone (Fin.zero_le _)).trans hgt.le,
            hle.trans (hzn ▸ hz.monotone (Fin.le_last _))⟩⟩
        rw [hjc] at h1; linarith
  · have hU1 : {y : ℝ | ∀ h : 0 < q.val, z ⟨q.val - 1, by omega⟩ < y} ∈ nhds (z q) := by
      by_cases h0 : 0 < q.val
      · rw [show {y : ℝ | ∀ _ : 0 < q.val, z ⟨q.val - 1, by omega⟩ < y} =
          Set.Ioi (z ⟨q.val - 1, by omega⟩) from by ext; simp [h0]]
        exact Ioi_mem_nhds (hz (Fin.mk_lt_mk.mpr (Nat.sub_lt h0 Nat.one_pos)))
      · simp [h0]
    have hU2 : {y : ℝ | ∀ h : q.val < n, y < z ⟨q.val + 1, by omega⟩} ∈ nhds (z q) := by
      by_cases h1 : q.val < n
      · rw [show {y : ℝ | ∀ _ : q.val < n, y < z ⟨q.val + 1, by omega⟩} =
          Set.Iio (z ⟨q.val + 1, by omega⟩) from by ext; simp [h1]]
        exact Iio_mem_nhds (hz (Fin.mk_lt_mk.mpr (Nat.lt_succ_self q.val)))
      · simp [h1]
    refine eventually_nhdsWithin_iff.mpr
      (Filter.eventually_of_mem (Filter.inter_mem hU1 hU2) fun y ⟨hy1, hy2⟩ hy_ab ↦ ?_)
    rcases lt_trichotomy y (z q) with hlt | rfl | hgt
    · have hq0 : 0 < q.val := by
        by_contra h0; linarith [hy_ab.1, hz0, (Fin.ext (Nat.eq_zero_of_not_pos h0) : q = 0) ▸ hlt]
      let j : Fin n := ⟨q.val - 1, by omega⟩
      have hjs : j.succ = q := Fin.ext (by dsimp [j]; omega)
      have hyL := hy1 hq0
      rcases hf_seg j with hinc | hdec
      · have h1 := hinc ⟨le_rfl, (hz (Fin.castSucc_lt_succ (i := j))).le⟩
          ⟨(hz (Fin.castSucc_lt_succ (i := j))).le, le_rfl⟩ (hz (Fin.castSucc_lt_succ (i := j)))
        have h2 : f (z q) < f (z j.castSucc) := hq.1 hq0
        rw [hjs] at h1; linarith
      · have h1 := hdec ⟨hyL.le, (hjs.symm ▸ hlt).le⟩ ⟨(hyL.trans (hjs.symm ▸ hlt)).le, le_rfl⟩
          (hjs.symm ▸ hlt)
        rw [hjs] at h1; exact h1.le
    · exact le_rfl
    · have hqn : q.val < n := by
        by_contra h1
        have heq : q = Fin.last n := Fin.ext (by have := q.isLt; dsimp [Fin.last]; omega)
        linarith [hy_ab.2, hzn, heq ▸ hgt]
      let j : Fin n := ⟨q.val, hqn⟩; have hjc : j.castSucc = q := Fin.ext rfl
      have hyR := hy2 hqn
      rcases hf_seg j with hinc | hdec
      · have h1 := hinc ⟨le_rfl, ((hjc.symm ▸ hgt).trans hyR).le⟩ ⟨(hjc.symm ▸ hgt).le, hyR.le⟩
          (hjc.symm ▸ hgt)
        rw [hjc] at h1; exact h1.le
      · have h1 := hdec ⟨le_rfl, (hz (Fin.castSucc_lt_succ (i := j))).le⟩
          ⟨(hz (Fin.castSucc_lt_succ (i := j))).le, le_rfl⟩ (hz (Fin.castSucc_lt_succ (i := j)))
        have h2 : f (z q) < f (z j.succ) := hq.2 hqn
        rw [hjc] at h1; linarith

/-- Set of local minima of $f$ relative to $[a, b]$. -/
def LocalMinSet (a b : ℝ) (f : ℝ → ℝ) : Set ℝ := {x ∈ Set.Icc a b | IsLocalMinOn f (Set.Icc a b) x}

/-- Membership characterization for `LocalMinSet a b f`. -/
@[simp, grind =]
lemma mem_localMinSet_iff {a b : ℝ} {f : ℝ → ℝ} {x : ℝ} :
    x ∈ LocalMinSet a b f ↔ x ∈ Set.Icc a b ∧ IsLocalMinOn f (Set.Icc a b) x := Iff.rfl

/-- Canonical Elder-rule death value associated to a local minimum
$c \in \mathrm{LocalMinSet}(a, b, f)$ when $a < b$, $f$ is continuous on $[a, b]$, and $f$ has
finitely many local extrema on $[a, b]$ (defaulting to $f(c)$ outside that regime). -/
noncomputable def deathOfLocalMin (a b : ℝ) (f : ℝ → ℝ) (c : LocalMinSet a b f) : ℝ := by
  classical
  exact if h : a < b ∧ ContinuousOn f (Set.Icc a b) ∧
      {x ∈ Set.Icc a b | IsLocalMinOn f (Set.Icc a b) x ∨ IsLocalMaxOn f (Set.Icc a b) x}.Finite
    then
      let spec := exists_strictMono_partition_of_finite_localExtrema h.1 h.2.1 h.2.2
      let z := Classical.choose (Classical.choose_spec spec)
      let hzs := Classical.choose_spec (Classical.choose_spec spec)
      elderDeathVal (f ∘ z) (Tuple.sort (f ∘ z))
        (Classical.choose (hzs.2.2.2.2.1 c.val c.property.1 (Or.inl c.property.2)))
    else f c.val

private lemma exists_canonical_partition_eq {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hfin : {x ∈ Set.Icc a b |
      IsLocalMinOn f (Set.Icc a b) x ∨ IsLocalMaxOn f (Set.Icc a b) x}.Finite) :
    ∃ (n : ℕ) (z : Fin (n + 1) → ℝ) (_ : 0 < n), z 0 = a ∧ z (Fin.last n) = b ∧ StrictMono z ∧
      (∀ x ∈ Set.Icc a b,
        (IsLocalMinOn f (Set.Icc a b) x ∨ IsLocalMaxOn f (Set.Icc a b) x) → ∃ p, z p = x) ∧
      (∀ j : Fin n, StrictMonoOn f (Set.Icc (z j.castSucc) (z j.succ)) ∨
        StrictAntiOn f (Set.Icc (z j.castSucc) (z j.succ))) ∧
      ∀ (c : LocalMinSet a b f) (q : Fin (n + 1)), z q = c.val →
        deathOfLocalMin a b f c = elderDeathVal (f ∘ z) (Tuple.sort (f ∘ z)) q := by
  classical
  have h : a < b ∧ ContinuousOn f (Set.Icc a b) ∧
      {x ∈ Set.Icc a b | IsLocalMinOn f (Set.Icc a b) x ∨ IsLocalMaxOn f (Set.Icc a b) x}.Finite :=
    ⟨hab, hf, hfin⟩
  let spec := exists_strictMono_partition_of_finite_localExtrema h.1 h.2.1 h.2.2
  let n := Classical.choose spec; let z := Classical.choose (Classical.choose_spec spec)
  have hzs := Classical.choose_spec (Classical.choose_spec spec)
  refine ⟨n, z, hzs.1, hzs.2.1, hzs.2.2.1, hzs.2.2.2.1,
    hzs.2.2.2.2.1, hzs.2.2.2.2.2, fun c q hzq ↦ ?_⟩
  have hdef : deathOfLocalMin a b f c = elderDeathVal (f ∘ z) (Tuple.sort (f ∘ z))
      (Classical.choose (hzs.2.2.2.2.1 c.val c.property.1 (Or.inl c.property.2))) := by
    unfold deathOfLocalMin; split_ifs; rfl
  rw [hdef, hzs.2.2.2.1.injective
    ((Classical.choose_spec
      (hzs.2.2.2.2.1 c.val c.property.1 (Or.inl c.property.2))).trans hzq.symm)]

private noncomputable def strictDiscreteMinEquivLocalMinSet {a b : ℝ} {f : ℝ → ℝ} {n : ℕ}
    {z : Fin (n + 1) → ℝ} (hz0 : z 0 = a) (hzn : z (Fin.last n) = b) (hz : StrictMono z)
    (hz_all : ∀ x ∈ Set.Icc a b,
      (IsLocalMinOn f (Set.Icc a b) x ∨ IsLocalMaxOn f (Set.Icc a b) x) → ∃ p, z p = x)
    (hf_seg : ∀ j : Fin n, StrictMonoOn f (Set.Icc (z j.castSucc) (z j.succ)) ∨
      StrictAntiOn f (Set.Icc (z j.castSucc) (z j.succ))) :
    {q : Fin (n + 1) // IsStrictDiscreteMin (f ∘ z) q} ≃ LocalMinSet a b f where
  toFun q :=
    ⟨z q.val, ⟨hz0 ▸ hz.monotone (Fin.zero_le q.val), hzn ▸ hz.monotone (Fin.le_last q.val)⟩,
      (isLocalMinOn_vertex_iff hz0 hzn hz hf_seg q.val).mpr q.property⟩
  invFun c := by
    classical
    let q := Classical.choose (hz_all c.val c.property.1 (Or.inl c.property.2))
    exact ⟨q, (isLocalMinOn_vertex_iff hz0 hzn hz hf_seg q).mp
      ((Classical.choose_spec (hz_all c.val c.property.1 (Or.inl c.property.2))) ▸ c.property.2)⟩
  left_inv q := Subtype.ext <| hz.injective (Classical.choose_spec (hz_all (z q.val)
    ⟨hz0 ▸ hz.monotone (Fin.zero_le q.val), hzn ▸ hz.monotone (Fin.le_last q.val)⟩
    (Or.inl ((isLocalMinOn_vertex_iff hz0 hzn hz hf_seg q.val).mpr q.property))))
  right_inv c := Subtype.ext <|
    Classical.choose_spec (hz_all c.val c.property.1 (Or.inl c.property.2))

/-- Every local minimum $c \in \mathrm{LocalMinSet}(a, b, f)$ has strictly positive Elder
persistence $f(c) < \mathrm{deathOfLocalMin}(a, b, f, c)$. -/
theorem lt_deathOfLocalMin {a b : ℝ} {f : ℝ → ℝ} (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (hfin : {x ∈ Set.Icc a b |
      IsLocalMinOn f (Set.Icc a b) x ∨ IsLocalMaxOn f (Set.Icc a b) x}.Finite)
    (c : LocalMinSet a b f) : f c.val < deathOfLocalMin a b f c := by
  obtain ⟨n, z, hn, hz0, hzn, hz, hz_all, hf_seg, hdeath⟩ :=
    exists_canonical_partition_eq hab hf hfin
  obtain ⟨q, hzq⟩ := hz_all c.val c.property.1 (Or.inl c.property.2)
  rw [hdeath c q hzq, ← hzq]
  exact lt_elderDeathVal hn _
    ((isLocalMinOn_vertex_iff hz0 hzn hz hf_seg q).mp (hzq ▸ c.property.2))

/-- For every point $p \in \mathbb{R}^2$, the multiplicity of $p$ in `sublevelDiagram a b f` equals
the number of local minima $c \in \mathrm{LocalMinSet}(a, b, f)$ paired with birth-death point
$(f(c), \mathrm{deathOfLocalMin}(a, b, f, c)) = p$. -/
theorem card_localMin_eq_mult_sublevelDiagram {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hfin : {x ∈ Set.Icc a b |
      IsLocalMinOn f (Set.Icc a b) x ∨ IsLocalMaxOn f (Set.Icc a b) x}.Finite) (p : ℝ × ℝ) :
    Nat.card {c : LocalMinSet a b f // (f c.val, deathOfLocalMin a b f c) = p} =
      (sublevelDiagram a b f).mult p := by
  classical
  obtain ⟨n, z, hn, hz0, hzn, hz, hz_all, hf_seg, hdeath⟩ :=
    exists_canonical_partition_eq hab hf hfin
  have hne : ∀ j : Fin n, (f ∘ z) j.castSucc ≠ (f ∘ z) j.succ := fun j ↦ by
    have hlt := hz (Fin.castSucc_lt_succ (i := j))
    rcases hf_seg j with hinc | hdec
    · exact (hinc ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt).ne
    · exact (hdec ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt).ne'
  rw [sublevelDiagram_eq_gridDiagram_of_piecewiseMonotone hab.le hf hz0 hzn hz.monotone
    (fun j ↦ (hf_seg j).imp StrictMonoOn.monotoneOn StrictAntiOn.antitoneOn)]
  change _ = (gridDiagram (f ∘ z)).mult p; rw [gridDiagram_mult_eq_card_strictDiscreteMin hn hne p]
  let e := strictDiscreteMinEquivLocalMinSet hz0 hzn hz hz_all hf_seg
  exact Nat.card_congr
    { toFun := fun ⟨c, hc⟩ ↦ ⟨(e.symm c).val, (e.symm c).property, by
        have hzq : z (e.symm c).val = c.val := congrArg Subtype.val (e.apply_symm_apply c)
        dsimp; rw [hzq, ← hdeath c (e.symm c).val hzq, hc]⟩
      invFun := fun ⟨q, hqM, hqp⟩ ↦ ⟨e ⟨q, hqM⟩, by rw [hdeath (e ⟨q, hqM⟩) q rfl]; exact hqp⟩
      left_inv := fun ⟨c, _⟩ ↦ Subtype.ext (e.apply_symm_apply c)
      right_inv := fun ⟨q, hqM, _⟩ ↦ Subtype.ext <| by simp }

/-- Every local minimum pair $(f(c), \mathrm{deathOfLocalMin}(a, b, f, c))$ lies in the support of
`sublevelDiagram a b f`. -/
theorem localMin_mem_supp_sublevelDiagram {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hfin : {x ∈ Set.Icc a b |
      IsLocalMinOn f (Set.Icc a b) x ∨ IsLocalMaxOn f (Set.Icc a b) x}.Finite)
    (c : LocalMinSet a b f) :
    (f c.val, deathOfLocalMin a b f c) ∈ (sublevelDiagram a b f).supp := by
  classical
  rw [LocallyFiniteDiagram.mem_supp_iff, ← card_localMin_eq_mult_sublevelDiagram hab hf hfin]
  have hfinMin : (LocalMinSet a b f).Finite := hfin.subset fun x hx ↦ ⟨hx.1, Or.inl hx.2⟩
  have _ : Finite (LocalMinSet a b f) := hfinMin.to_subtype
  exact Nat.card_pos_iff.mpr ⟨⟨c, rfl⟩, Subtype.finite⟩

/-- Bijection between `LocalMinSet a b f` and the slot type `(sublevelDiagram a b f).Slot` sending
each local minimum $c$ to its Elder birth-death pair
$(f(c), \mathrm{deathOfLocalMin}(a, b, f, c))$. -/
theorem exists_bijection_localMin_slots {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hfin : {x ∈ Set.Icc a b |
      IsLocalMinOn f (Set.Icc a b) x ∨ IsLocalMaxOn f (Set.Icc a b) x}.Finite) :
    ∃ e : LocalMinSet a b f ≃ (sublevelDiagram a b f).Slot,
      ∀ c : LocalMinSet a b f,
        (sublevelDiagram a b f).point (e c) = (f c.val, deathOfLocalMin a b f c) := by
  classical
  have hfinMin : (LocalMinSet a b f).Finite := hfin.subset fun x hx ↦ ⟨hx.1, Or.inl hx.2⟩
  have _ : Finite (LocalMinSet a b f) := hfinMin.to_subtype
  let _ : Fintype (LocalMinSet a b f) := Fintype.ofFinite (LocalMinSet a b f)
  let pairOf : LocalMinSet a b f → ℝ × ℝ := fun c ↦ (f c.val, deathOfLocalMin a b f c)
  have hcard : ∀ p, Fintype.card {c : LocalMinSet a b f // pairOf c = p} =
      (sublevelDiagram a b f).mult p := fun p ↦ by
    rw [← Nat.card_eq_fintype_card]; exact card_localMin_eq_mult_sublevelDiagram hab hf hfin p
  exact ⟨(Equiv.sigmaFiberEquiv pairOf).symm.trans
    (Equiv.sigmaCongrRight fun p ↦ Fintype.equivFinOfCardEq (hcard p)), fun _ ↦ rfl⟩

/-- **Local-minimum barrier estimate**: if $x_1 < x_2$ are local minima of $f$ on $[a, b]$ and
every point in `(sublevelDiagram a b f).supp` has persistence at least $2 \delta$, then
$f([x_1, x_2])$ contains the entire interval
$[\min(f(x_1), f(x_2)), \max(f(x_1), f(x_2)) + 2 \delta]$. -/
theorem max_ge_add_two_mul_of_consecutive_localMin {a b x₁ x₂ δ : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hfin : {x ∈ Set.Icc a b |
      IsLocalMinOn f (Set.Icc a b) x ∨ IsLocalMaxOn f (Set.Icc a b) x}.Finite)
    (hx₁ : x₁ ∈ Set.Icc a b) (hx₂ : x₂ ∈ Set.Icc a b) (hx₁₂ : x₁ < x₂)
    (hmin₁ : IsLocalMinOn f (Set.Icc a b) x₁) (hmin₂ : IsLocalMinOn f (Set.Icc a b) x₂)
    (hpers : ∀ p ∈ (sublevelDiagram a b f).supp, 2 * δ ≤ p.2 - p.1) :
    Set.Icc (min (f x₁) (f x₂)) (max (f x₁) (f x₂) + 2 * δ) ⊆ f '' Set.Icc x₁ x₂ := by
  classical
  have hab : a < b := (hx₁.1.trans_lt hx₁₂).trans_le hx₂.2
  obtain ⟨n, z, _, _, _, hz, hz_all, _, hdeath⟩ := exists_canonical_partition_eq hab hf hfin
  obtain ⟨q₁, hzq₁⟩ := hz_all x₁ hx₁ (Or.inl hmin₁)
  obtain ⟨q₂, hzq₂⟩ := hz_all x₂ hx₂ (Or.inl hmin₂)
  have hq₁₂ : q₁ < q₂ := hz.lt_iff_lt.mp (by rwa [hzq₁, hzq₂])
  let σ := Tuple.sort (f ∘ z)
  have hσ_mono : ∀ i j, σ.symm i ≤ σ.symm j → (f ∘ z) i ≤ (f ∘ z) j := fun i j h ↦ by
    simpa [σ] using Tuple.monotone_sort (f ∘ z) h
  have hseg_le : segMax (f ∘ z) q₁ q₂ ≤ sSup (f '' Set.Icc x₁ x₂) :=
    Finset.sup'_le _ _ fun k hk ↦ by
      obtain ⟨hk1, hk2⟩ := mem_finIcc.mp hk
      rw [min_eq_left hq₁₂.le] at hk1; rw [max_eq_right hq₁₂.le] at hk2
      exact le_csSup (isCompact_Icc.bddAbove_image (hf.mono (Set.Icc_subset_Icc hx₁.1 hx₂.2)))
        ⟨z k, ⟨hzq₁ ▸ hz.monotone hk1, hzq₂ ▸ hz.monotone hk2⟩, rfl⟩
  have hM_ge : max (f x₁) (f x₂) + 2 * δ ≤ sSup (f '' Set.Icc x₁ x₂) := by
    rcases lt_or_gt_of_ne (σ.symm.injective.ne hq₁₂.ne) with hσ12 | hσ21
    · let c₂ : LocalMinSet a b f := ⟨x₂, hx₂, hmin₂⟩
      have hmax : max (f x₁) (f x₂) = f x₂ := max_eq_right (by
        have := hσ_mono q₁ q₂ hσ12.le; dsimp at this; rwa [hzq₁, hzq₂] at this)
      linarith [hpers _ (localMin_mem_supp_sublevelDiagram hab hf hfin c₂),
        (hdeath c₂ q₂ hzq₂).trans_le (elderDeathVal_le_of_lt hσ12), hseg_le, hmax]
    · let c₁ : LocalMinSet a b f := ⟨x₁, hx₁, hmin₁⟩
      have hsymm : segMax (f ∘ z) q₂ q₁ = segMax (f ∘ z) q₁ q₂ := by
        dsimp [segMax, finIcc]; simp [min_comm, max_comm]
      have hmax : max (f x₁) (f x₂) = f x₁ := max_eq_left (by
        have := hσ_mono q₂ q₁ hσ21.le; dsimp at this; rwa [hzq₁, hzq₂] at this)
      linarith [hpers _ (localMin_mem_supp_sublevelDiagram hab hf hfin c₁),
        (hdeath c₁ q₁ hzq₁).trans_le (hsymm ▸ elderDeathVal_le_of_lt hσ21), hseg_le, hmax]
  obtain ⟨xmax, hxmax_mem, hxmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hx₁₂.le)
    (hf.mono (Set.Icc_subset_Icc hx₁.1 hx₂.2))
  have hmax_eq : f xmax = sSup (f '' Set.Icc x₁ x₂) := le_antisymm
    (le_csSup (isCompact_Icc.bddAbove_image (hf.mono (Set.Icc_subset_Icc hx₁.1 hx₂.2)))
      ⟨xmax, hxmax_mem, rfl⟩)
    (csSup_le ((Set.nonempty_Icc.mpr hx₁₂.le).image f) (by rintro _ ⟨_, hy, rfl⟩; exact hxmax hy))
  intro y hy; rcases le_total (f x₁) (f x₂) with h12 | h21
  · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hxmax_mem.1
      (hf.mono (Set.Icc_subset_Icc hx₁.1 (hxmax_mem.2.trans hx₂.2)))
      ⟨(min_eq_left h12).symm ▸ hy.1, hy.2.trans (hmax_eq.symm ▸ hM_ge)⟩
    exact ⟨t, ⟨ht.1, ht.2.trans hxmax_mem.2⟩, hft⟩
  · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' hxmax_mem.2
      (hf.mono (Set.Icc_subset_Icc (hx₁.1.trans hxmax_mem.1) hx₂.2))
      ⟨(min_eq_right h21).symm ▸ hy.1, hy.2.trans (hmax_eq.symm ▸ hM_ge)⟩
    exact ⟨t, ⟨hxmax_mem.1.trans ht.1, ht.2⟩, hft⟩

/-- **Prominent basin capture**: if $[u, w] \subseteq [a, b]$ ($u < w$) contains $x_0 \in (u, w)$
with $f(x_0) + \tau < \min(f(u), f(w))$ ($\tau \ge 0$), then $f$ admits a local minimum
$c \in \mathrm{LocalMinSet}(a, b, f)$ strictly inside $(u, w)$ whose Elder death satisfies
$f(c) + \tau < \mathrm{deathOfLocalMin}(a, b, f, c)$. -/
theorem exists_localMin_Ioo_lt_deathOfLocalMin {a b u w τ : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hfin : {x ∈ Set.Icc a b |
      IsLocalMinOn f (Set.Icc a b) x ∨ IsLocalMaxOn f (Set.Icc a b) x}.Finite)
    (hu : a ≤ u) (huw : u < w) (hw : w ≤ b) (hτ : 0 ≤ τ)
    (hbasin : ∃ x₀ ∈ Set.Ioo u w, f x₀ + τ < min (f u) (f w)) :
    ∃ c : LocalMinSet a b f, c.val ∈ Set.Ioo u w ∧ f c.val + τ < deathOfLocalMin a b f c := by
  classical
  obtain ⟨x₀, hx₀, hfx₀⟩ := hbasin; have hab : a < b := (hu.trans_lt huw).trans_le hw
  obtain ⟨n, z, _, hz0, hzn, hz, hz_all, hf_seg, hdeath⟩ :=
    exists_canonical_partition_eq hab hf hfin
  have huw_sub := Set.Icc_subset_Icc hu hw
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr huw.le)
    (hf.mono huw_sub)
  have hfxmin_lt : f xmin + τ < min (f u) (f w) := by
    have hx : f xmin ≤ f x₀ := hxmin ⟨hx₀.1.le, hx₀.2.le⟩
    linarith
  have hxmin_oo : xmin ∈ Set.Ioo u w := ⟨lt_of_le_of_ne hxmin_mem.1 fun h ↦ by
    have hle := min_le_left (f u) (f w)
    have hlt := hfxmin_lt
    rw [← h] at hlt
    linarith,
    lt_of_le_of_ne hxmin_mem.2 fun h ↦ by
    have hle := min_le_right (f u) (f w)
    have hlt := hfxmin_lt
    rw [h] at hlt
    linarith⟩
  obtain ⟨q_min, hzq_min⟩ := hz_all xmin (huw_sub hxmin_mem) (Or.inl ((show IsLocalMin f xmin from
    Filter.eventually_of_mem (Icc_mem_nhds hxmin_oo.1 hxmin_oo.2) hxmin).isLocalMinOn _))
  let σ := Tuple.sort (f ∘ z)
  have hσ_mono : ∀ i j, σ.symm i ≤ σ.symm j → (f ∘ z) i ≤ (f ∘ z) j := fun i j h ↦ by
    simpa [σ] using Tuple.monotone_sort (f ∘ z) h
  let Suw := Finset.univ.filter fun q : Fin (n + 1) ↦ u < z q ∧ z q < w
  have hSuw_ne : Suw.Nonempty :=
    ⟨q_min, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzq_min ▸ hxmin_oo⟩⟩
  let qStar := σ (Suw.inf' hSuw_ne σ.symm)
  have hqStar_mem : qStar ∈ Suw := by
    obtain ⟨q, hq, heq⟩ := Finset.exists_mem_eq_inf' hSuw_ne σ.symm
    change σ (Suw.inf' hSuw_ne σ.symm) ∈ Suw; rw [heq, σ.apply_symm_apply]; exact hq
  have hqStar_oo : z qStar ∈ Set.Ioo u w := (Finset.mem_filter.mp hqStar_mem).2
  have hqStar_le_min : f (z qStar) ≤ f xmin := by
    have hle : σ.symm qStar ≤ σ.symm q_min := by
      dsimp [qStar]; rw [σ.symm_apply_apply]
      exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzq_min ▸ hxmin_oo⟩)
    simpa [hzq_min] using hσ_mono qStar q_min hle
  let cStar : LocalMinSet a b f := ⟨z qStar, huw_sub ⟨hqStar_oo.1.le, hqStar_oo.2.le⟩,
    (show IsLocalMin f (z qStar) from
      Filter.eventually_of_mem (Icc_mem_nhds hqStar_oo.1 hqStar_oo.2)
        fun y hy ↦ hqStar_le_min.trans (hxmin hy)).isLocalMinOn _⟩
  refine ⟨cStar, hqStar_oo, ?_⟩; rw [hdeath cStar qStar rfl]
  have hval_le_seg : ∀ (p r : Fin (n + 1)) (y : ℝ), p ≤ r → z p ≤ y → y ≤ z r →
      f y ≤ segMax (f ∘ z) p r := fun p r y hpr hpy hyr ↦ by
    rcases eq_or_lt_of_le hyr with rfl | hyr_lt
    · exact Finset.le_sup' (f := f ∘ z)
        (mem_finIcc.mpr ⟨(min_eq_left hpr).le.trans hpr, le_max_right p r⟩)
    · let S := Finset.univ.filter fun i ↦ z i ≤ y
      let i₀ := S.max' ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpy⟩⟩
      have hi₀_le : z i₀ ≤ y := (Finset.mem_filter.mp (Finset.max'_mem S _)).2
      have hpi₀ : p ≤ i₀ := Finset.le_max' S p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpy⟩)
      have hi₀r : i₀ < r := hz.lt_iff_lt.mp (hi₀_le.trans_lt hyr_lt)
      have hi₀n : i₀.val < n := by have := r.isLt; change i₀.val < r.val at hi₀r; omega
      let j : Fin n := ⟨i₀.val, hi₀n⟩
      have hy_lt : y < z j.succ := by
        by_contra hge; push Not at hge
        exact absurd (Finset.le_max' S j.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩))
          (not_le_of_gt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i₀.val)))
      have hjc : j.castSucc ∈ finIcc (min p r) (max p r) :=
        mem_finIcc.mpr ⟨(min_eq_left hpr).le.trans hpi₀, hi₀r.le.trans (le_max_right p r)⟩
      have hjs : j.succ ∈ finIcc (min p r) (max p r) := mem_finIcc.mpr
        ⟨(min_eq_left hpr).le.trans (hpi₀.trans (Fin.castSucc_le_succ j)),
          (Fin.mk_le_mk.mpr (by change i₀.val < r.val at hi₀r; omega)).trans (le_max_right p r)⟩
      rcases hf_seg j with hinc | hdec
      · exact (hinc.monotoneOn ⟨hi₀_le, hy_lt.le⟩
          ⟨(hi₀_le.trans_lt hy_lt).le, le_rfl⟩ hy_lt.le).trans (Finset.le_sup' (f := f ∘ z) hjs)
      · exact (hdec.antitoneOn ⟨le_rfl, (hi₀_le.trans_lt hy_lt).le⟩ ⟨hi₀_le, hy_lt.le⟩ hi₀_le).trans
          (Finset.le_sup' (f := f ∘ z) hjc)
  dsimp [elderDeathVal]; split_ifs with h0
  · have hsup_seg : segMax (f ∘ z) 0 (Fin.last n) ≤ Finset.univ.sup' Finset.univ_nonempty (f ∘ z) :=
      Finset.sup'_le _ _ fun k _ ↦ Finset.le_sup' (f := f ∘ z) (Finset.mem_univ k)
    linarith [min_le_left (f u) (f w), (hval_le_seg 0 (Fin.last n) u (Fin.zero_le _)
      (hz0.trans_le hu) ((huw.le.trans hw).trans hzn.symm.le)).trans hsup_seg]
  · refine (Finset.lt_inf'_iff _).mpr fun p hp ↦ ?_
    have hp_not : p ∉ Suw := fun hpS ↦ not_le_of_gt (Finset.mem_filter.mp hp).2
      (by dsimp [qStar]; rw [σ.symm_apply_apply]; exact Finset.inf'_le _ hpS)
    simp only [Suw, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hp_not
    rcases hp_not with hpu | hpw
    · linarith [min_le_left (f u) (f w), hval_le_seg p qStar u
        (hz.le_iff_le.mp (hpu.trans hqStar_oo.1.le)) hpu hqStar_oo.1.le]
    · have hsymm : segMax (f ∘ z) p qStar = segMax (f ∘ z) qStar p := by
        dsimp [segMax, finIcc]; simp [min_comm, max_comm]
      linarith [min_le_right (f u) (f w), hsymm ▸ hval_le_seg qStar p w
        (hz.le_iff_le.mp (hqStar_oo.2.le.trans hpw)) hqStar_oo.2.le hpw]

end AlgebraicTopology
