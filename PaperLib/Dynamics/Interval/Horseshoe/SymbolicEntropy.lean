module

public import PaperLib.Dynamics.Interval.Horseshoe.Basic
public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy

import Mathlib.Dynamics.TopologicalEntropy.NetEntropy

/-!
# Symbolic Compactness, Minimal Periods, and Entropy Bounds for Interval Horseshoes

This module develops the symbolic dynamics, periodic-orbit forcing, and Bowen--Dinaburg topological
entropy lower bounds for topological interval horseshoes:

1. **Compactness and continuity of symbolic coding**: when the index type $\iota$ is finite, the
   coding locus `Dynamics.horseshoeCodingSet` is compact
   (`Dynamics.IsIntervalHorseshoe.isCompact_horseshoeCodingSet`) and the itinerary map
   `Dynamics.IsIntervalHorseshoe.itineraryMap` into the product space $\mathbb{N} \to \iota$ is
   continuous (`Dynamics.IsIntervalHorseshoe.continuous_itineraryMap`).
2. **Surjectivity and realization of all minimal periods**: over a densely ordered conditionally
   complete linear order, `Dynamics.IsIntervalHorseshoe.itineraryMap` is surjective
   (`Dynamics.IsIntervalHorseshoe.surjective_itineraryMap`), `Dynamics.horseshoeCodingSet` is
   nonempty whenever $\iota$ is nonempty
   (`Dynamics.IsIntervalHorseshoe.nonempty_horseshoeCodingSet`), and every minimal period $n \ge 1$
   is realized in `Dynamics.horseshoeCodingSet` when `[Nontrivial ι]`
   (`Dynamics.IsIntervalHorseshoe.exists_minimalPeriod`).
3. **Topological entropy lower bounds**: any finite nonempty $\iota$-horseshoe for $f^{[m]}$
   ($m \ge 1$) inside $F$ on a metric space inducing the order topology forces
   $(\log |\iota|) / m \le h_{\mathrm{top}}(f; F)$
   (`Dynamics.IsIntervalHorseshoe.le_coverEntropy_of_iterate`, with $m = 1$ specialization
   `Dynamics.IsIntervalHorseshoe.le_coverEntropy`).

## Main declarations

- `Dynamics.IsIntervalHorseshoe.isCompact_horseshoeCodingSet`,
  `Dynamics.IsIntervalHorseshoe.continuous_itineraryMap`: compactness of the coding locus and
  continuity of the itinerary map for finite index types.
- `Dynamics.IsIntervalHorseshoe.surjective_itineraryMap`,
  `Dynamics.IsIntervalHorseshoe.nonempty_horseshoeCodingSet`,
  `Dynamics.IsIntervalHorseshoe.exists_minimalPeriod`: surjectivity of symbolic coding,
  nonemptiness of the coding locus, and realization of all minimal periods $n \ge 1$.
- `Dynamics.IsIntervalHorseshoe.le_coverEntropy_of_iterate`,
  `Dynamics.IsIntervalHorseshoe.le_coverEntropy`: Bowen--Dinaburg topological entropy lower bounds
  for interval horseshoes of iterates $f^{[m]}$ and of $f$.

## References

* José M. Amigó, Angel Giménez, Oscar Martínez-Bonastre, José Valero, *Internet congestion
  control: from stochastic to dynamical models*, arXiv:2001.08482 (2020) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Set Function
open scoped ENNReal

section SymbolicCompactness

variable {α ι : Type*} [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]

/-- When the index type $\iota$ is finite, the coding locus `Dynamics.horseshoeCodingSet` of an
interval horseshoe is compact. -/
theorem IsIntervalHorseshoe.isCompact_horseshoeCodingSet [Finite ι] {f : α → α} {a b : ι → α}
    (hh : IsIntervalHorseshoe f a b) : IsCompact (horseshoeCodingSet f a b) := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · convert isCompact_empty; ext x; simp [IsEmpty.exists_iff]
  · let K : Set α := ⋃ i : ι, Icc (a i) (b i)
    have hK_comp : IsCompact K := isCompact_iUnion fun _ ↦ isCompact_Icc
    have hK_cl : IsClosed K := isClosed_iUnion_of_finite fun _ ↦ isClosed_Icc
    have hfK : ContinuousOn f K :=
      (locallyFinite_of_finite _).continuousOn_iUnion (fun _ ↦ isClosed_Icc) hh.continuousOn
    let C : ℕ → Set α := fun n ↦ {x ∈ K | ∀ k ≤ n, f^[k] x ∈ K}
    have hC_cl : ∀ n : ℕ, IsClosed (C n) ∧ ContinuousOn (f^[n]) (C n) := fun n ↦ by
      induction n with
      | zero =>
        have hC0 : C 0 = K := by ext x; simp [C]
        exact hC0.symm ▸ ⟨hK_cl, continuousOn_id⟩
      | succ n ih =>
        have hfn1 : ContinuousOn (f^[n + 1]) (C n) :=
          Function.iterate_succ' f n ▸ hfK.comp ih.2 fun x hx ↦ hx.2 n le_rfl
        have hEq : C (n + 1) = C n ∩ (f^[n + 1]) ⁻¹' K := by
          ext x; simp only [C, mem_ofPred_eq, mem_inter_iff, mem_preimage, Nat.le_succ_iff]; grind
        exact hEq.symm ▸
          ⟨hfn1.preimage_isClosed_of_isClosed ih.1 hK_cl, hfn1.mono inter_subset_left⟩
    have hΛ_eq : horseshoeCodingSet f a b = ⋂ n : ℕ, C n := by
      ext x
      simp only [mem_horseshoeCodingSet_iff, mem_iInter, C, K, mem_ofPred_eq, mem_iUnion]
      exact ⟨fun h n ↦ ⟨h 0, fun k _ ↦ h k⟩, fun h n ↦ (h n).2 n le_rfl⟩
    rw [hΛ_eq]
    exact hK_comp.of_isClosed_subset (isClosed_iInter fun n ↦ (hC_cl n).1)
      fun x hx ↦ (mem_iInter.mp hx 0).1

/-- Continuity of `Dynamics.IsIntervalHorseshoe.itineraryMap` into the product space
$\mathbb{N} \to \iota$ when $\iota$ is finite. -/
theorem IsIntervalHorseshoe.continuous_itineraryMap [Finite ι] [TopologicalSpace ι]
    {f : α → α} {a b : ι → α} (hh : IsIntervalHorseshoe f a b) :
    Continuous hh.itineraryMap := by
  let K : Set α := ⋃ i : ι, Icc (a i) (b i)
  have hfK : ContinuousOn f K :=
    (locallyFinite_of_finite _).continuousOn_iUnion (fun _ ↦ isClosed_Icc) hh.continuousOn
  have hsubK : horseshoeCodingSet f a b ⊆ K := fun x hx ↦ mem_iUnion.mpr (hx 0)
  have hiter_cont : ∀ n : ℕ, ContinuousOn (f^[n]) (horseshoeCodingSet f a b) := fun n ↦ by
    induction n with
    | zero => exact continuousOn_id
    | succ n ih =>
      rw [Function.iterate_succ']
      exact hfK.comp ih fun x hx ↦ hsubK (((mapsTo_horseshoeCodingSet f a b).iterate n) hx)
  refine continuous_pi fun n ↦ continuous_iff_isClosed.mpr fun s _ ↦ ?_
  have hpre : (fun x : horseshoeCodingSet f a b ↦ hh.itineraryMap x n) ⁻¹' s =
      ⋃ i ∈ s, (fun x : horseshoeCodingSet f a b ↦ f^[n] x.val) ⁻¹' Icc (a i) (b i) := by
    ext x; simp only [mem_preimage, mem_iUnion, exists_prop]
    exact ⟨fun h ↦ ⟨hh.itineraryMap x n, h, hh.itineraryMap_spec x n⟩,
      fun ⟨i, his, hmem⟩ ↦ (hh.itineraryMap_eq_iff x n i).mpr hmem ▸ his⟩
  rw [hpre]
  exact s.toFinite.isClosed_biUnion fun i _ ↦
    isClosed_Icc.preimage ((hiter_cont n).comp_continuous continuous_subtypeVal fun x ↦ x.property)

end SymbolicCompactness

section SymbolicPeriods

variable {α ι : Type*} [ConditionallyCompleteLinearOrder α] [DenselyOrdered α]
  [TopologicalSpace α] [OrderTopology α]

/-- Every symbolic sequence $w : \mathbb{N} \to \iota$ is realized by a point in
`Dynamics.horseshoeCodingSet`. -/
theorem IsIntervalHorseshoe.surjective_itineraryMap {f : α → α} {a b : ι → α}
    (hh : IsIntervalHorseshoe f a b) : Surjective hh.itineraryMap := fun w ↦ by
  obtain ⟨x, _, hmem⟩ :=
    exists_infinite_itinerary_of_intervalCovers (a := fun k ↦ a (w k)) (b := fun k ↦ b (w k))
      (fun k ↦ hh.continuousOn (w k)) (fun k ↦ hh.intervalCovers (w k) (w (k + 1)))
  have hx : x ∈ horseshoeCodingSet f a b := fun n ↦ ⟨w n, hmem n⟩
  exact ⟨⟨x, hx⟩, funext fun n ↦ (hh.itineraryMap_eq_iff ⟨x, hx⟩ n (w n)).mpr (hmem n)⟩

/-- When $\iota$ is nonempty, the coding locus `Dynamics.horseshoeCodingSet` of an interval
horseshoe is nonempty. -/
theorem IsIntervalHorseshoe.nonempty_horseshoeCodingSet [Nonempty ι] {f : α → α} {a b : ι → α}
    (hh : IsIntervalHorseshoe f a b) : (horseshoeCodingSet f a b).Nonempty := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨x, _⟩ := hh.surjective_itineraryMap (fun _ ↦ i₀)
  exact ⟨x.val, x.property⟩

/-- **Realization of all minimal periods**: if `[Nontrivial ι]`, an $\iota$-horseshoe for $f$
contains a periodic point in `Dynamics.horseshoeCodingSet` of minimal period $n$ for every integer
$n \ge 1$. -/
theorem IsIntervalHorseshoe.exists_minimalPeriod [Nontrivial ι] {f : α → α} {a b : ι → α}
    (hh : IsIntervalHorseshoe f a b) {n : ℕ} (hn : 1 ≤ n) :
    ∃ x ∈ horseshoeCodingSet f a b, minimalPeriod f x = n := by
  classical
  obtain ⟨i₀, i₁, hi₀₁⟩ := exists_pair_ne ι
  let w : ℕ → ι := fun k ↦ if n ∣ k then i₁ else i₀
  have hwn : w n = w 0 := by simp [w]
  obtain ⟨x, _, hper, horb⟩ :=
    exists_periodic_orbit_of_cycle_intervalCovers (a := fun k ↦ a (w k)) (b := fun k ↦ b (w k))
      hn (fun k _ ↦ hh.continuousOn (w k)) (fun k _ ↦ hh.intervalCovers (w k) (w (k + 1)))
      (congrArg a hwn) (congrArg b hwn)
  have hx_coding : x ∈ horseshoeCodingSet f a b := fun k ↦ by
    have hmod_eq : f^[k] x = f^[k % n] x := by
      conv_lhs => rw [← Nat.mod_add_div k n]
      rw [Function.iterate_add_apply, (hper.mul_const (k / n)).eq]
    exact hmod_eq ▸ ⟨w (k % n), horb (k % n) (Nat.mod_lt k hn)⟩
  refine ⟨x, hx_coding, le_antisymm (hper.minimalPeriod_le hn) ?_⟩
  by_contra! hlt
  have hx0 : x ∈ Icc (a i₁) (b i₁) := by simpa [w] using horb 0 hn
  have hndvd := Nat.not_dvd_of_pos_of_lt (hper.minimalPeriod_pos hn) hlt
  have hxk : f^[minimalPeriod f x] x ∈ Icc (a i₀) (b i₀) := by
    simpa only [w, ite_eq_right_iff.mpr fun hdvd ↦ (hndvd hdvd).elim] using
      horb (minimalPeriod f x) hlt
  rw [(isPeriodicPt_minimalPeriod f x).eq] at hxk
  exact Disjoint.notMem_of_mem_left (hh.disjoint hi₀₁) hxk hx0

end SymbolicPeriods

section MetricSeparation

variable {α ι : Type*} [ConditionallyCompleteLinearOrder α] [MetricSpace α] [OrderTopology α]

private lemma exists_pos_forall_le_dist_of_horseshoe [Finite ι] [Nontrivial ι]
    {g : α → α} {a b : ι → α} (hh : IsIntervalHorseshoe g a b) :
    ∃ δ > 0, ∀ ⦃i j : ι⦄, i ≠ j → ∀ x ∈ Icc (a i) (b i), ∀ y ∈ Icc (a j) (b j), δ ≤ dist x y := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hpair_sep : ∀ p : {q : ι × ι // q.1 ≠ q.2},
      ∃ δ > 0, ∀ x ∈ Icc (a p.val.1) (b p.val.1), ∀ y ∈ Icc (a p.val.2) (b p.val.2), δ ≤
          dist x y := by
    intro p
    have hP_ne := (nonempty_Icc.mpr (hh.le p.val.1)).prod (nonempty_Icc.mpr (hh.le p.val.2))
    obtain ⟨z, hzP, hz_min⟩ :=
      (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hP_ne continuous_dist.continuousOn
    have hpos : 0 < dist z.1 z.2 := dist_pos.mpr fun hEq ↦
      Disjoint.notMem_of_mem_left (hh.disjoint p.property) hzP.1 (hEq ▸ hzP.2)
    exact ⟨dist z.1 z.2, hpos, fun x hx y hy ↦ isMinOn_iff.mp hz_min (x, y) ⟨hx, hy⟩⟩
  choose d hd_pos hd_le using hpair_sep
  obtain ⟨i₀, i₁, hi₀₁⟩ := exists_pair_ne ι
  have : Nonempty {q : ι × ι // q.1 ≠ q.2} := ⟨⟨(i₀, i₁), hi₀₁⟩⟩
  obtain ⟨pmin, _, hpmin⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  exact ⟨d pmin, hd_pos pmin, fun i j hij x hx y hy ↦
    (hpmin ⟨(i, j), hij⟩ (Finset.mem_univ _)).trans (hd_le ⟨(i, j), hij⟩ x hx y hy)⟩

end MetricSeparation

section EntropyLowerBound

variable {α ι : Type*} [ConditionallyCompleteLinearOrder α] [DenselyOrdered α]
  [MetricSpace α] [OrderTopology α]

/-- **Topological entropy lower bound for interval horseshoes**: if $m \ge 1$ and $(a, b)$ is a
finite nonempty $\iota$-horseshoe for $f^{[m]}$ on a metric space inducing the order topology on
$\alpha$, with $\bigcup_{i \in \iota} [a_i, b_i] \subseteq F$, then
$\frac{\log |\iota|}{m} \le h_{\mathrm{top}}(f; F)$. -/
theorem IsIntervalHorseshoe.le_coverEntropy_of_iterate [Fintype ι] [Nonempty ι]
    {f : α → α} {F : Set α} {a b : ι → α} {m : ℕ} (hm : 1 ≤ m)
    (hh : IsIntervalHorseshoe (f^[m]) a b) (hsub : (⋃ i : ι, Icc (a i) (b i)) ⊆ F) :
    ((Real.log (Fintype.card ι : ℝ) / (m : ℝ) : ℝ) : EReal) ≤ coverEntropy f F := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hF_ne : F.Nonempty := ⟨a i₀, hsub (mem_iUnion.mpr ⟨i₀, left_mem_Icc.mpr (hh.le i₀)⟩)⟩
  rcases subsingleton_or_nontrivial ι with hSub | hNontriv
  · have hcard1 : Fintype.card ι = 1 := Fintype.card_eq_one_iff_nonempty_unique.mpr
      ⟨{ default := i₀, uniq := fun j ↦ Subsingleton.elim j i₀ }⟩
    simpa only [hcard1, Nat.cast_one, Real.log_one, zero_div, EReal.coe_zero] using
      coverEntropy_nonneg f hF_ne
  · obtain ⟨δ, hδ, hsep⟩ := exists_pos_forall_le_dist_of_horseshoe hh
    let U : SetRel α α := {p : α × α | dist p.1 p.2 < δ / 2}
    have hU : U ∈ uniformity α :=
      Metric.mem_uniformity_dist.mpr ⟨δ / 2, half_pos hδ, fun _ _ hlt ↦ hlt⟩
    have hnet_card : ∀ k : ℕ, ((Fintype.card ι) ^ k : ℕ∞) ≤ netMaxcard f F U (m * k) := by
      intro k
      rcases k.eq_zero_or_pos with rfl | hk_pos
      · simp [netMaxcard_zero f hF_ne U]
      · have hex_word : ∀ w : Fin k → ι,
            ∃ x ∈ F, ∀ r : Fin k, f^[m * r.val] x ∈ Icc (a (w r)) (b (w r)) := fun w ↦ by
          let w_ext : ℕ → ι := fun n ↦ if hn : n < k then w ⟨n, hn⟩ else i₀
          obtain ⟨y, hy_eq⟩ := hh.surjective_itineraryMap w_ext
          refine ⟨y.val, hsub (mem_iUnion.mpr (y.property 0)), fun r ↦ ?_⟩
          have hr := hh.itineraryMap_spec y r.val
          have hw_eq : hh.itineraryMap y r.val = w r := by simp [hy_eq, w_ext, r.isLt]
          rw [hw_eq] at hr
          rwa [Function.iterate_mul]
        choose xw hxwF hxw_mem using hex_word
        have hdisj_balls : ∀ w₁ w₂ : Fin k → ι, w₁ ≠ w₂ →
            Disjoint ((dynEntourage f U (m * k)).inv.ball (xw w₁))
              ((dynEntourage f U (m * k)).inv.ball (xw w₂)) := fun w₁ w₂ hw_ne ↦ by
          have hex_r : ∃ r : Fin k, w₁ r ≠ w₂ r := by by_contra! hall; exact hw_ne (funext hall)
          obtain ⟨r, hr_ne⟩ := hex_r
          refine disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
          have hmr_lt : m * r.val < m * k := Nat.mul_lt_mul_of_pos_left r.isLt hm
          have hd₁ : dist (f^[m * r.val] (xw w₁)) (f^[m * r.val] z) < δ / 2 :=
            mem_dynEntourage.mp (SetRel.mem_inv.mp (SetRel.mem_ball.mp hz₁)) (m * r.val) hmr_lt
          have hd₂ : dist (f^[m * r.val] (xw w₂)) (f^[m * r.val] z) < δ / 2 :=
            mem_dynEntourage.mp (SetRel.mem_inv.mp (SetRel.mem_ball.mp hz₂)) (m * r.val) hmr_lt
          have hd_ge := hsep hr_ne _ (hxw_mem w₁ r) _ (hxw_mem w₂ r)
          linarith [dist_triangle_right (f^[m * r.val] (xw w₁)) (f^[m * r.val] (xw w₂))
            (f^[m * r.val] z)]
        have hinj : Injective xw := fun w₁ w₂ hEq ↦ by
          by_contra hw_ne
          have hself : xw w₁ ∈ (dynEntourage f U (m * k)).inv.ball (xw w₁) := by
            rw [SetRel.mem_ball, SetRel.mem_inv, mem_dynEntourage]
            intro j _; change dist (f^[j] (xw w₁)) (f^[j] (xw w₁)) < δ / 2
            rw [dist_self]; exact half_pos hδ
          exact Disjoint.notMem_of_mem_left (hdisj_balls w₁ w₂ hw_ne) hself (hEq ▸ hself)
        let s : Finset α := Finset.univ.image xw
        have hs_net : IsDynNetIn f F U (m * k) (s : Set α) := by
          refine ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ hne ↦ ?_⟩
          · rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨w, _, rfl⟩
            exact hxwF w
          · rcases Finset.mem_image.mp (Finset.mem_coe.mp hz₁) with ⟨w₁, _, rfl⟩
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hz₂) with ⟨w₂, _, rfl⟩
            exact hdisj_balls w₁ w₂ fun hw ↦ hne (congrArg xw hw)
        have hscard : s.card = Fintype.card ι ^ k := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin]
        simpa only [hscard, ENat.some_eq_natCast, Nat.cast_pow] using hs_net.card_le_netMaxcard
    have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm
    have hmono : Monotone (fun n : ℕ ↦ (netMaxcard f F U n).toENNReal) :=
      fun _ _ hle ↦ ENat.toENNReal_mono (netMaxcard_monotone_time f F U hle)
    have hpow : ExpGrowth.expGrowthSup (fun k : ℕ ↦ ((Fintype.card ι : ℝ≥0∞) ^ k)) ≤
        ExpGrowth.expGrowthSup (fun k : ℕ ↦ (netMaxcard f F U (m * k)).toENNReal) :=
      ExpGrowth.expGrowthSup_monotone fun k ↦ by
        simpa only [ENat.toENNReal_pow, ENat.toENNReal_coe] using
          ENat.toENNReal_mono (hnet_card k)
    rw [ExpGrowth.expGrowthSup_pow, hmono.expGrowthSup_comp_mul hm0] at hpow
    have hlog : ENNReal.log (Fintype.card ι : ℝ≥0∞) =
        ((Real.log (Fintype.card ι : ℝ) : ℝ) : EReal) := by
      rw [← ENNReal.ofReal_natCast, ENNReal.log_ofReal_of_pos (Nat.cast_pos.mpr Fintype.card_pos)]
    rw [hlog] at hpow
    have hm_pos : (0 : EReal) < (m : EReal) := by exact_mod_cast (Nat.pos_of_ne_zero hm0)
    have hdiv : ((Real.log (Fintype.card ι : ℝ) / (m : ℝ) : ℝ) : EReal) ≤
        netEntropyEntourage f F U := by
      rw [EReal.coe_div, EReal.coe_natCast, EReal.div_le_iff_le_mul hm_pos (EReal.natCast_ne_top m)]
      exact hpow
    exact hdiv.trans (netEntropyEntourage_le_coverEntropy f F hU)

/-- Specialization of `Dynamics.IsIntervalHorseshoe.le_coverEntropy_of_iterate` to $m = 1$: an
$\iota$-horseshoe for $f$ inside $F$ forces $\log |\iota| \le h_{\mathrm{top}}(f; F)$. -/
theorem IsIntervalHorseshoe.le_coverEntropy [Fintype ι] [Nonempty ι]
    {f : α → α} {F : Set α} {a b : ι → α} (hh : IsIntervalHorseshoe f a b)
    (hsub : (⋃ i : ι, Icc (a i) (b i)) ⊆ F) :
    ((Real.log (Fintype.card ι : ℝ) : ℝ) : EReal) ≤ coverEntropy f F := by
  have hh1 : IsIntervalHorseshoe (f^[1]) a b := by rwa [Function.iterate_one]
  simpa only [Nat.cast_one, div_one] using hh1.le_coverEntropy_of_iterate le_rfl hsub

end EntropyLowerBound

end Dynamics
