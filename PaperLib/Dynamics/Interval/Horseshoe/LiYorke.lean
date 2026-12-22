module

public import PaperLib.Dynamics.Interval.Horseshoe.SymbolicEntropy

/-!
# Uncountable Scrambled Sets, Period-Three Chaos, and Concrete Witnesses for Interval Horseshoes

This module establishes Li--Yorke chaos for interval horseshoes on $\mathbb{R}$, the Li--Yorke
period-three chaos and positive topological entropy theorem, and concrete non-degenerate witnesses:

1. **Uncountable scrambled sets for interval horseshoes**: any nontrivial $\iota$-horseshoe for
   $f^{[m]}$ ($m \ge 1$) inside $F \subseteq \mathbb{R}$ forces Li--Yorke chaos of $f$ on $F$
   (`Dynamics.IsIntervalHorseshoe.isLiYorkeChaoticOn_of_iterate`, together with its $m = 1$ and
   `Fin 2` specializations `Dynamics.IsIntervalHorseshoe.isLiYorkeChaoticOn` and
   `Dynamics.IsIntervalHorseshoe.isLiYorkeChaoticOn_fin_two_of_iterate`).
2. **Li--Yorke period-three chaos and topological entropy**: any point $x_0 \in [u, w]$ of minimal
   period $3$ for a continuous map $f : \mathbb{R} \to \mathbb{R}$ with
   $f(x_0), f^{[2]}(x_0) \in [u, w]$—or for a continuous interval self-map $f$ of $[u, w]$—induces
   a `Fin 2`-horseshoe for $f^{[3]}$ inside $[u, w]$
   (`Dynamics.exists_horseshoe_iterate_three_of_minimalPeriod_three`,
   `Dynamics.exists_horseshoe_iterate_three_of_minimalPeriod_three_of_mapsTo`), hence
   $h_{\mathrm{top}}(f; [u, w]) \ge (\log 2) / 3 > 0$ and Li--Yorke chaos on $[u, w]$
   (`Dynamics.le_coverEntropy_and_isLiYorkeChaoticOn_of_minimalPeriod_three`,
   `Dynamics.le_coverEntropy_and_isLiYorkeChaoticOn_of_minimalPeriod_three_of_mapsTo`).
3. **Concrete `[Nontrivial]` witnesses**: positive and negative witnesses on $\mathbb{R}$ for
   `Dynamics.IsIntervalHorseshoe` and `Dynamics.IsLiYorkeChaoticOn` using the three-fold sawtooth
   map on $[0, 1]$ and the identity map.

## Main declarations

- `Dynamics.IsIntervalHorseshoe.isLiYorkeChaoticOn_of_iterate`,
  `Dynamics.IsIntervalHorseshoe.isLiYorkeChaoticOn`,
  `Dynamics.IsIntervalHorseshoe.isLiYorkeChaoticOn_fin_two_of_iterate`: uncountable scrambled sets
  and Li--Yorke chaos from interval horseshoes of $f^{[m]}$ and $f$.
- `Dynamics.exists_horseshoe_iterate_three_of_minimalPeriod_three`,
  `Dynamics.exists_horseshoe_iterate_three_of_minimalPeriod_three_of_mapsTo`: `Fin 2`-horseshoes
  for $f^{[3]}$ forced by a period-three orbit.
- `Dynamics.le_coverEntropy_and_isLiYorkeChaoticOn_of_minimalPeriod_three`,
  `Dynamics.le_coverEntropy_and_isLiYorkeChaoticOn_of_minimalPeriod_three_of_mapsTo`: combined
  $(\log 2) / 3$ topological entropy lower bound and Li--Yorke chaos from minimal period $3$.
- `Dynamics.exists_isIntervalHorseshoe_real`, `Dynamics.exists_not_isIntervalHorseshoe_real`,
  `Dynamics.exists_isLiYorkeChaoticOn_real`, `Dynamics.exists_not_isLiYorkeChaoticOn_real`:
  `[Nontrivial]` positive and negative witnesses on $\mathbb{R}$.

## References

* José M. Amigó, Angel Giménez, Oscar Martínez-Bonastre, José Valero, *Internet congestion
  control: from stochastic to dynamical models*, arXiv:2001.08482 (2020) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Set Function

section ScrambledSetConstruction

private def blockCoord : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
    let p := blockCoord n
    if p.2 < 2 * p.1 + 1 then (p.1, p.2 + 1) else (p.1 + 1, 0)

private lemma blockCoord_snd_le (n : ℕ) : (blockCoord n).2 ≤ 2 * (blockCoord n).1 + 1 := by
  induction n with
  | zero => simp [blockCoord]
  | succ n ih => dsimp only [blockCoord]; split_ifs with h <;> omega

private lemma blockCoord_formula (n : ℕ) :
    (blockCoord n).1 * ((blockCoord n).1 + 1) + (blockCoord n).2 = n := by
  induction n with
  | zero => simp [blockCoord]
  | succ n ih =>
    have hle := blockCoord_snd_le n
    dsimp only [blockCoord]
    split_ifs with h
    · dsimp; omega
    · dsimp; have heq : (blockCoord n).2 = 2 * (blockCoord n).1 + 1 := by omega
      nlinarith

private lemma blockCoord_at (k t : ℕ) (ht : t ≤ 2 * k + 1) :
    blockCoord (k * (k + 1) + t) = (k, t) := by
  have h1 := blockCoord_formula (k * (k + 1) + t)
  have h2 := blockCoord_snd_le (k * (k + 1) + t)
  set k' := (blockCoord (k * (k + 1) + t)).1
  set t' := (blockCoord (k * (k + 1) + t)).2
  have hk : k' = k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : k' + 1 ≤ k := hlt; nlinarith
    · have : k + 1 ≤ k' := hgt; nlinarith
  exact Prod.ext hk (by rw [hk] at h1; omega)

private lemma not_countable_range_of_injective_set_nat {X : Type*} {φ : Set ℕ → X}
    (hinj : Injective φ) : ¬ (range φ).Countable := fun hcnt ↦ by
  have : Countable (range φ) := hcnt.to_subtype
  have : Countable (Set ℕ) := Injective.countable (rangeFactorization_injective.mpr hinj)
  obtain ⟨g, hg⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective g hg

private lemma exists_div_two_pow_lt_real {L ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ k ≥ N, L / (2 : ℝ) ^ k < ε := by
  obtain ⟨r, hr⟩ := exists_nat_gt (max (N : ℝ) (L / ε))
  refine ⟨r, by exact_mod_cast (le_max_left (N : ℝ) (L / ε)).trans hr.le, ?_⟩
  have h2r : (r : ℝ) < (2 : ℝ) ^ r := by exact_mod_cast Nat.lt_two_pow_self
  rw [div_lt_iff₀ (by positivity)]
  have hL : L / ε < (2 : ℝ) ^ r := (le_max_right (N : ℝ) (L / ε)).trans_lt (hr.trans h2r)
  rwa [div_lt_iff₀ hε, mul_comm] at hL

private lemma disjoint_Icc_lt_or_lt {u₁ v₁ u₂ v₂ : ℝ} (h₁ : u₁ ≤ v₁) (h₂ : u₂ ≤ v₂)
    (hdisj : Disjoint (Icc u₁ v₁) (Icc u₂ v₂)) : v₁ < u₂ ∨ v₂ < u₁ := by
  by_contra! hboth
  exact Disjoint.notMem_of_mem_left hdisj
    ⟨le_max_left _ _, max_le h₁ hboth.1⟩ ⟨le_max_right _ _, max_le hboth.2 h₂⟩

private lemma exists_shrinking_horseshoe_blocks {g : ℝ → ℝ} {a b : Bool → ℝ}
    (hh : IsIntervalHorseshoe g a b) :
    ∃ c d : ℕ → ℕ → ℝ, ∀ k : ℕ,
      a false ≤ c k 0 ∧ c k 0 ≤ d k 0 ∧ d k 0 ≤ b false ∧
      d k 0 - c k 0 ≤ (b false - a false) / (2 : ℝ) ^ k ∧
      c k (2 * k) = a false ∧ d k (2 * k) = b false ∧
      (∀ t ≤ 2 * k, c k t ≤ d k t ∧
        Icc (c k t) (d k t) ⊆ Icc (a false) (b false) ∪ Icc (a true) (b true) ∧
        ContinuousOn g (Icc (c k t) (d k t))) ∧
      (∀ t < 2 * k, IntervalCovers g (c k t) (d k t) (c k (t + 1)) (d k (t + 1))) := by
  suffices hall : ∀ k : ℕ, ∃ ck dk : ℕ → ℝ,
      a false ≤ ck 0 ∧ ck 0 ≤ dk 0 ∧ dk 0 ≤ b false ∧
      dk 0 - ck 0 ≤ (b false - a false) / (2 : ℝ) ^ k ∧
      ck (2 * k) = a false ∧ dk (2 * k) = b false ∧
      (∀ t ≤ 2 * k, ck t ≤ dk t ∧
        Icc (ck t) (dk t) ⊆ Icc (a false) (b false) ∪ Icc (a true) (b true) ∧
        ContinuousOn g (Icc (ck t) (dk t))) ∧
      (∀ t < 2 * k, IntervalCovers g (ck t) (dk t) (ck (t + 1)) (dk (t + 1))) by
    choose c d hcd using hall; exact ⟨c, d, hcd⟩
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ ↦ a false, fun _ ↦ b false, le_rfl, hh.le false, le_rfl, by simp, rfl, rfl,
      fun t ht ↦ ?_, fun _ ht ↦ by omega⟩
    rcases Nat.le_zero.mp ht with rfl
    exact ⟨hh.le false, subset_union_left, hh.continuousOn false⟩
  | succ k ih =>
    obtain ⟨ck, dk, hck0, hcd0, hdk0, hlen, hck_end, hdk_end, hstep_mem, hstep_cov⟩ := ih
    let seqA (r : Bool) (t : ℕ) : ℝ :=
      if t ≤ 2 * k then ck t else if t = 2 * k + 1 then a r else a false
    let seqB (r : Bool) (t : ℕ) : ℝ :=
      if t ≤ 2 * k then dk t else if t = 2 * k + 1 then b r else b false
    have hcont_r : ∀ (r : Bool), ∀ t < 2 * k + 2, ContinuousOn g (Icc (seqA r t) (seqB r t)) := by
      intro r t ht
      by_cases ht_le : t ≤ 2 * k
      · simpa only [seqA, seqB, ht_le, ↓reduceIte] using (hstep_mem t ht_le).2.2
      · have ht_eq : t = 2 * k + 1 := by omega
        subst ht_eq
        simpa only [seqA, seqB, show ¬ 2 * k + 1 ≤ 2 * k by omega, ↓reduceIte] using
          hh.continuousOn r
    have hbranch : ∀ r : Bool, ∃ p q : ℝ, ck 0 ≤ p ∧ p ≤ q ∧ q ≤ dk 0 ∧
        (∀ t ≤ 2 * k + 2, g^[t] '' Icc p q ⊆ Icc (seqA r t) (seqB r t)) ∧
        g^[2 * k + 2] '' Icc p q = Icc (a false) (b false) := fun r ↦ by
      have hcov_r : ∀ t < 2 * k + 2,
          IntervalCovers g (seqA r t) (seqB r t) (seqA r (t + 1)) (seqB r (t + 1)) := by
        intro t ht
        by_cases ht_lt : t < 2 * k
        · have ht_le : t ≤ 2 * k := ht_lt.le
          have ht1_le : t + 1 ≤ 2 * k := ht_lt
          simpa only [seqA, seqB, ht_le, ht1_le, ↓reduceIte] using hstep_cov t ht_lt
        · by_cases ht_eq : t = 2 * k
          · subst ht_eq
            simpa only [seqA, seqB, le_rfl, ↓reduceIte, show ¬ 2 * k + 1 ≤ 2 * k by omega,
              hck_end, hdk_end] using hh.intervalCovers false r
          · have ht_eq1 : t = 2 * k + 1 := by omega
            subst ht_eq1
            simpa only [seqA, seqB, show ¬ 2 * k + 1 ≤ 2 * k by omega,
              show ¬ 2 * k + 2 ≤ 2 * k by omega, show 2 * k + 2 ≠ 2 * k + 1 by omega,
              ↓reduceIte] using hh.intervalCovers r false
      obtain ⟨p, q, hp, hpq, hq, _, hsub_r, heq_r⟩ :=
        exists_subinterval_of_chain_intervalCovers (n := 2 * k + 2)
          (by simpa [seqA, seqB] using hcd0) (hcont_r r) hcov_r
      have hlastA : seqA r (2 * k + 2) = a false := by
        simp [seqA, show ¬ 2 * k + 2 ≤ 2 * k by omega]
      have hlastB : seqB r (2 * k + 2) = b false := by
        simp [seqB, show ¬ 2 * k + 2 ≤ 2 * k by omega]
      exact ⟨p, q, hp, hpq, hq, hsub_r, hlastA ▸ hlastB ▸ heq_r⟩
    obtain ⟨p₀, q₀, hp₀, hpq₀, hq₀, hsub₀, heq₀⟩ := hbranch false
    obtain ⟨p₁, q₁, hp₁, hpq₁, hq₁, hsub₁, heq₁⟩ := hbranch true
    have hdisj_W : Disjoint (Icc p₀ q₀) (Icc p₁ q₁) := disjoint_left.mpr fun x hx₀ hx₁ ↦ by
      have hx₀' : g^[2 * k + 1] x ∈ Icc (a false) (b false) := by
        simpa only [seqA, seqB, show ¬ 2 * k + 1 ≤ 2 * k by omega, ↓reduceIte] using
          hsub₀ (2 * k + 1) (by omega) (mem_image_of_mem _ hx₀)
      have hx₁' : g^[2 * k + 1] x ∈ Icc (a true) (b true) := by
        simpa only [seqA, seqB, show ¬ 2 * k + 1 ≤ 2 * k by omega, ↓reduceIte] using
          hsub₁ (2 * k + 1) (by omega) (mem_image_of_mem _ hx₁)
      exact Disjoint.notMem_of_mem_left (hh.disjoint Bool.false_ne_true) hx₀' hx₁'
    have hsum_len : (q₀ - p₀) + (q₁ - p₁) ≤ dk 0 - ck 0 := by
      rcases disjoint_Icc_lt_or_lt hpq₀ hpq₁ hdisj_W with hlt_sep | hlt_sep <;> linarith
    have hex_short : ∃ r : Bool, ∃ p q : ℝ, ck 0 ≤ p ∧ p ≤ q ∧ q ≤ dk 0 ∧
        q - p ≤ (dk 0 - ck 0) / 2 ∧
        (∀ t ≤ 2 * k + 2, g^[t] '' Icc p q ⊆ Icc (seqA r t) (seqB r t)) ∧
        g^[2 * k + 2] '' Icc p q = Icc (a false) (b false) := by
      by_cases hle0 : q₀ - p₀ ≤ (dk 0 - ck 0) / 2
      · exact ⟨false, p₀, q₀, hp₀, hpq₀, hq₀, hle0, hsub₀, heq₀⟩
      · exact ⟨true, p₁, q₁, hp₁, hpq₁, hq₁, by linarith, hsub₁, heq₁⟩
    obtain ⟨r, p, q, hp, hpq, hq, hqp_half, hsub_pq, heq_pq⟩ := hex_short
    have hiter_cont_pq : ∀ t ≤ 2 * k + 2, ContinuousOn (g^[t]) (Icc p q) := fun t ht ↦ by
      induction t with
      | zero => exact continuousOn_id
      | succ t iht =>
        have ht_lt : t < 2 * k + 2 := Nat.lt_of_succ_le ht
        rw [Function.iterate_succ']
        exact (hcont_r r t ht_lt).comp (iht ht_lt.le)
          (mapsTo_iff_image_subset.mpr (hsub_pq t ht_lt.le))
    let ck1 (t : ℕ) : ℝ :=
      if t = 0 then p else if t = 2 * k + 2 then a false else sInf (g^[t] '' Icc p q)
    let dk1 (t : ℕ) : ℝ :=
      if t = 0 then q else if t = 2 * k + 2 then b false else sSup (g^[t] '' Icc p q)
    have himg_eq : ∀ t ≤ 2 * k + 2, g^[t] '' Icc p q = Icc (ck1 t) (dk1 t) := fun t ht ↦ by
      by_cases ht0 : t = 0
      · subst ht0; simp [ck1, dk1]
      · by_cases hte : t = 2 * k + 2
        · subst hte; simpa [ck1, dk1] using heq_pq
        · simp only [ck1, dk1, ht0, hte, ↓reduceIte]
          exact (hiter_cont_pq t ht).image_Icc hpq
    have hseq_sub_union : ∀ t ≤ 2 * k + 2,
        Icc (seqA r t) (seqB r t) ⊆ Icc (a false) (b false) ∪ Icc (a true) (b true) := fun t ht ↦ by
      by_cases ht_le : t ≤ 2 * k
      · simpa only [seqA, seqB, ht_le, ↓reduceIte] using (hstep_mem t ht_le).2.1
      · by_cases ht_eq : t = 2 * k + 1
        · subst ht_eq; simp only [seqA, seqB, show ¬ 2 * k + 1 ≤ 2 * k by omega, ↓reduceIte]
          cases r; exacts [subset_union_left, subset_union_right]
        · have ht_eq2 : t = 2 * k + 2 := by omega
          subst ht_eq2; simp only [seqA, seqB, show ¬ 2 * k + 2 ≤ 2 * k by omega,
            show 2 * k + 2 ≠ 2 * k + 1 by omega, ↓reduceIte]; exact subset_union_left
    have hck1_le_dk1 : ∀ t ≤ 2 * k + 2, ck1 t ≤ dk1 t := fun t ht ↦
      nonempty_Icc.mp ((himg_eq t ht) ▸ (nonempty_Icc.mpr hpq).image _)
    have htwo : 2 * (k + 1) = 2 * k + 2 := by omega
    refine ⟨ck1, dk1, by simpa [ck1] using hck0.trans hp, by simpa [ck1, dk1] using hpq,
      by simpa [dk1] using hq.trans hdk0, ?_, by simp [ck1, htwo], by simp [dk1, htwo], ?_, ?_⟩
    · simp only [ck1, dk1, ↓reduceIte]
      calc q - p ≤ (dk 0 - ck 0) / 2 := hqp_half
        _ ≤ ((b false - a false) / (2 : ℝ) ^ k) / 2 := by linarith
        _ = (b false - a false) / (2 : ℝ) ^ (k + 1) := by rw [pow_succ, div_div]
    · intro t ht
      rw [htwo] at ht
      have hu_sub : Icc (ck1 t) (dk1 t) ⊆ Icc (a false) (b false) ∪ Icc (a true) (b true) :=
        ((himg_eq t ht).symm ▸ hsub_pq t ht).trans (hseq_sub_union t ht)
      have hcont_union := (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).mpr
        ⟨hh.continuousOn false, hh.continuousOn true⟩
      exact ⟨hck1_le_dk1 t ht, hu_sub, hcont_union.mono hu_sub⟩
    · intro t ht
      rw [htwo] at ht
      refine intervalCovers_iff.mpr ⟨hck1_le_dk1 t ht.le, hck1_le_dk1 (t + 1) ht, ?_⟩
      rw [← himg_eq t ht.le, ← himg_eq (t + 1) ht, Function.iterate_succ', image_comp]

/-- **Uncountable scrambled set theorem for interval horseshoes**: if $m \ge 1$ and $f^{[m]}$
admits a nontrivial $\iota$-horseshoe $(a, b)$ inside $F \subseteq \mathbb{R}$, then $f$ is
Li--Yorke chaotic on $F$. -/
theorem IsIntervalHorseshoe.isLiYorkeChaoticOn_of_iterate {ι : Type*} [Nontrivial ι]
    {f : ℝ → ℝ} {F : Set ℝ} {a b : ι → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hh : IsIntervalHorseshoe (f^[m]) a b) (hsub : (⋃ i : ι, Icc (a i) (b i)) ⊆ F) :
    IsLiYorkeChaoticOn f F := by
  refine IsLiYorkeChaoticOn.of_iterate hm ?_
  set g : ℝ → ℝ := f^[m]
  obtain ⟨i₀, i₁, hi₀₁⟩ := exists_pair_ne ι
  let a₂ : Bool → ℝ := fun r ↦ if r then a i₁ else a i₀
  let b₂ : Bool → ℝ := fun r ↦ if r then b i₁ else b i₀
  have hh₂ : IsIntervalHorseshoe g a₂ b₂ := isIntervalHorseshoe_iff.mpr
    ⟨fun r₁ r₂ hr ↦ by cases r₁ <;> cases r₂ <;>
        first | exact (hr rfl).elim | exact hh.disjoint hi₀₁ | exact hh.disjoint hi₀₁.symm,
      fun r ↦ by cases r; exacts [hh.continuousOn i₀, hh.continuousOn i₁],
      fun r₁ r₂ ↦ by cases r₁ <;> cases r₂ <;> exact hh.intervalCovers _ _⟩
  have hsub₂ : Icc (a₂ false) (b₂ false) ∪ Icc (a₂ true) (b₂ true) ⊆ F :=
    union_subset ((subset_iUnion (fun i : ι ↦ Icc (a i) (b i)) i₀).trans hsub)
      ((subset_iUnion (fun i : ι ↦ Icc (a i) (b i)) i₁).trans hsub)
  have hsep_lt :=
    disjoint_Icc_lt_or_lt (hh₂.le false) (hh₂.le true) (hh₂.disjoint Bool.false_ne_true)
  let δ : ℝ := max (a₂ true - b₂ false) (a₂ false - b₂ true)
  have hδ_pos : 0 < δ := hsep_lt.elim
    (fun hlt ↦ lt_of_lt_of_le (sub_pos.mpr hlt) (le_max_left _ _))
    (fun hlt ↦ lt_of_lt_of_le (sub_pos.mpr hlt) (le_max_right _ _))
  have hδ_sep : ∀ x ∈ Icc (a₂ false) (b₂ false), ∀ y ∈ Icc (a₂ true) (b₂ true),
      δ ≤ dist x y := fun x hx y hy ↦ by
    rw [Real.dist_eq]
    rcases hsep_lt with hlt | hlt
    · rw [show δ = a₂ true - b₂ false from max_eq_left (by linarith [hh₂.le false, hh₂.le true]),
        abs_of_nonpos (sub_nonpos.mpr (hx.2.trans (hlt.le.trans hy.1)))]
      linarith [hx.2, hy.1]
    · rw [show δ = a₂ false - b₂ true from max_eq_right (by linarith [hh₂.le false, hh₂.le true]),
        abs_of_nonneg (sub_nonneg.mpr (hy.2.trans (hlt.le.trans hx.1)))]
      linarith [hx.1, hy.2]
  obtain ⟨c, d, hcd⟩ := exists_shrinking_horseshoe_blocks hh₂
  classical
  let bitOf (A : Set ℕ) (k : ℕ) : Bool := decide ((Nat.unpair k).1 ∈ A)
  let seqC (A : Set ℕ) (n : ℕ) : ℝ :=
    if (blockCoord n).2 = 0 then a₂ (bitOf A (blockCoord n).1)
    else c (blockCoord n).1 ((blockCoord n).2 - 1)
  let seqD (A : Set ℕ) (n : ℕ) : ℝ :=
    if (blockCoord n).2 = 0 then b₂ (bitOf A (blockCoord n).1)
    else d (blockCoord n).1 ((blockCoord n).2 - 1)
  have hex_pt : ∀ A : Set ℕ, ∃ x ∈ F, ∀ n : ℕ, g^[n] x ∈ Icc (seqC A n) (seqD A n) := fun A ↦ by
    have hcontA : ∀ n : ℕ, ContinuousOn g (Icc (seqC A n) (seqD A n)) := fun n ↦ by
      have hle := blockCoord_snd_le n
      dsimp only [seqC, seqD]
      split_ifs with h0
      · exact hh₂.continuousOn (bitOf A (blockCoord n).1)
      · exact ((hcd (blockCoord n).1).2.2.2.2.2.2.1 ((blockCoord n).2 - 1) (by omega)).2.2
    have hcovA : ∀ n : ℕ, IntervalCovers g (seqC A n) (seqD A n)
        (seqC A (n + 1)) (seqD A (n + 1)) := fun n ↦ by
      have hform := blockCoord_formula n
      have hle := blockCoord_snd_le n
      let k := (blockCoord n).1
      let t := (blockCoord n).2
      have hk_def : (blockCoord n).1 = k := rfl
      have ht_def : (blockCoord n).2 = t := rfl
      have hn_eq : n = k * (k + 1) + t := hform.symm
      by_cases ht_lt : t < 2 * k + 1
      · have hp1 : blockCoord (n + 1) = (k, t + 1) := by
          rw [hn_eq, Nat.add_assoc]; exact blockCoord_at k (t + 1) ht_lt
        by_cases ht0 : t = 0
        · have hspec := hcd k
          have hcov0 :=
            (hh₂.intervalCovers (bitOf A k) false).mono_right hspec.1 hspec.2.2.1 hspec.2.1
          simpa only [seqC, seqD, hk_def, ht_def, hp1, ht0, ↓reduceIte, Nat.succ_ne_zero,
            Nat.add_sub_cancel] using hcov0
        · have hcov_step := (hcd k).2.2.2.2.2.2.2 (t - 1) (by omega)
          have ht_sub : t - 1 + 1 = t := Nat.sub_add_cancel (Nat.pos_of_ne_zero ht0)
          simpa only [seqC, seqD, hk_def, ht_def, hp1, ht0, Nat.succ_ne_zero, ↓reduceIte,
            Nat.add_sub_cancel, ht_sub] using hcov_step
      · have ht_eq : t = 2 * k + 1 := by omega
        have hn1_eq : n + 1 = (k + 1) * ((k + 1) + 1) + 0 := by rw [hn_eq, ht_eq]; ring
        have hp1 : blockCoord (n + 1) = (k + 1, 0) := by
          rw [hn1_eq]; exact blockCoord_at (k + 1) 0 (by omega)
        have hspec := hcd k
        simpa only [seqC, seqD, hk_def, ht_def, hp1, ht_eq, Nat.succ_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel, hspec.2.2.2.2.1, hspec.2.2.2.2.2.1] using
          hh₂.intervalCovers false (bitOf A (k + 1))
    obtain ⟨x, hx0, hmem⟩ := exists_infinite_itinerary_of_intervalCovers hcontA hcovA
    have hxF : x ∈ F := by
      have hp0 : blockCoord 0 = (0, 0) := rfl
      simp only [seqC, seqD, hp0, ↓reduceIte] at hx0
      rcases Bool.dichotomy (bitOf A 0) with hb | hb <;> rw [hb] at hx0
      · exact hsub₂ (Or.inl hx0)
      · exact hsub₂ (Or.inr hx0)
    exact ⟨x, hxF, hmem⟩
  choose xA hxAF hxA_mem using hex_pt
  have hpair : ∀ A B : Set ℕ, A ≠ B → IsMetricLiYorkePair g (xA A) (xA B) := fun A B hAB ↦ by
    refine isMetricLiYorkePair_iff.mpr ⟨fun ε hε N ↦ ?_, δ, hδ_pos, fun N ↦ ?_⟩
    · obtain ⟨k, hkN, hk_lt⟩ := exists_div_two_pow_lt_real (L := b₂ false - a₂ false) hε N
      let n := k * (k + 1) + 1
      have hnN : N ≤ n := hkN.trans
        ((Nat.mul_one k).symm.le.trans ((Nat.mul_le_mul_left k (Nat.le_add_left 1 k)).trans
          (Nat.le_succ _)))
      have hcoord : blockCoord n = (k, 1) := blockCoord_at k 1 (by omega)
      have hx_in : g^[n] (xA A) ∈ Icc (c k 0) (d k 0) := by
        simpa only [seqC, seqD, hcoord, one_ne_zero, ↓reduceIte, Nat.sub_self] using hxA_mem A n
      have hy_in : g^[n] (xA B) ∈ Icc (c k 0) (d k 0) := by
        simpa only [seqC, seqD, hcoord, one_ne_zero, ↓reduceIte, Nat.sub_self] using hxA_mem B n
      have hlen_k := (hcd k).2.2.2.1
      refine ⟨n, hnN, ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx_in.1, hx_in.2, hy_in.1, hy_in.2, hlen_k, hk_lt]
    · have hex_diff : ∃ j : ℕ, (j ∈ A ∧ j ∉ B) ∨ (j ∈ B ∧ j ∉ A) := by
        by_contra! hiff; exact hAB (Set.ext fun j ↦ ⟨(hiff j).1, (hiff j).2⟩)
      obtain ⟨j, hj⟩ := hex_diff
      let k := Nat.pair j N
      have hunpair : (Nat.unpair k).1 = j := by simp [k]
      let n := k * (k + 1)
      have hnN : N ≤ n := (Nat.right_le_pair j N).trans
        ((Nat.mul_one k).symm.le.trans (Nat.mul_le_mul_left k (Nat.le_add_left 1 k)))
      have hcoord : blockCoord n = (k, 0) := by
        simpa only [Nat.add_zero] using blockCoord_at k 0 (by omega)
      have hx_in : g^[n] (xA A) ∈ Icc (a₂ (bitOf A k)) (b₂ (bitOf A k)) := by
        simpa only [seqC, seqD, hcoord, ↓reduceIte] using hxA_mem A n
      have hy_in : g^[n] (xA B) ∈ Icc (a₂ (bitOf B k)) (b₂ (bitOf B k)) := by
        simpa only [seqC, seqD, hcoord, ↓reduceIte] using hxA_mem B n
      refine ⟨n, hnN, ?_⟩
      rcases hj with ⟨hjA, hjB⟩ | ⟨hjB, hjA⟩
      · simp only [bitOf, hunpair, hjA, decide_true] at hx_in
        simp only [bitOf, hunpair, hjB, decide_false] at hy_in
        exact dist_comm (g^[n] (xA B)) (g^[n] (xA A)) ▸ hδ_sep _ hy_in _ hx_in
      · simp only [bitOf, hunpair, hjA, decide_false] at hx_in
        simp only [bitOf, hunpair, hjB, decide_true] at hy_in
        exact hδ_sep _ hx_in _ hy_in
  have hinj : Injective xA := fun A B hEq ↦ by by_contra hAB; exact (hpair A B hAB).ne hEq
  refine isLiYorkeChaoticOn_iff.mpr
    ⟨range xA, ?_, not_countable_range_of_injective_set_nat hinj, isScrambledSet_iff.mpr ?_⟩
  · rintro _ ⟨A, rfl⟩; exact hxAF A
  · rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩ hne; exact hpair A B fun hAB ↦ hne (congrArg xA hAB)

/-- Specialization of `Dynamics.IsIntervalHorseshoe.isLiYorkeChaoticOn_of_iterate` to $m = 1$. -/
theorem IsIntervalHorseshoe.isLiYorkeChaoticOn {ι : Type*} [Nontrivial ι]
    {f : ℝ → ℝ} {F : Set ℝ} {a b : ι → ℝ} (hh : IsIntervalHorseshoe f a b)
    (hsub : (⋃ i : ι, Icc (a i) (b i)) ⊆ F) : IsLiYorkeChaoticOn f F := by
  have hh1 : IsIntervalHorseshoe (f^[1]) a b := by rwa [Function.iterate_one]
  exact hh1.isLiYorkeChaoticOn_of_iterate le_rfl hsub

/-- Two-interval `Fin 2` specialization of
`Dynamics.IsIntervalHorseshoe.isLiYorkeChaoticOn_of_iterate`: a `Fin 2`-horseshoe for $f^{[m]}$
($m \ge 1$) inside $F \subseteq \mathbb{R}$ forces Li--Yorke chaos of $f$ on $F$. -/
theorem IsIntervalHorseshoe.isLiYorkeChaoticOn_fin_two_of_iterate
    {f : ℝ → ℝ} {F : Set ℝ} {a b : Fin 2 → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hh : IsIntervalHorseshoe (f^[m]) a b) (hsub : (⋃ i : Fin 2, Icc (a i) (b i)) ⊆ F) :
    IsLiYorkeChaoticOn f F :=
  hh.isLiYorkeChaoticOn_of_iterate hm hsub

end ScrambledSetConstruction

section PeriodThreeChaos

private lemma exists_horseshoe_iterate_three_of_cycle_up {f : ℝ → ℝ} (hf : Continuous f)
    {x₁ x₂ x₃ : ℝ} (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (hf1 : f x₁ = x₂) (hf2 : f x₂ = x₃) (hf3 : f x₃ = x₁) :
    ∃ a b : Fin 2 → ℝ,
      IsIntervalHorseshoe (f^[3]) a b ∧ (⋃ i : Fin 2, Icc (a i) (b i)) ⊆ Icc x₁ x₃ := by
  have hx13 : x₁ < x₃ := h12.trans h23
  obtain ⟨p, hp_mem, hfp⟩ :=
    exists_mem_Icc_isFixedPt hf.continuousOn h23.le (hf2 ▸ h23.le) (hf3 ▸ hx13.le)
  have hp_gt : x₂ < p := hp_mem.1.lt_of_ne fun hEq ↦ by
    have : f x₂ = x₂ := hEq.symm ▸ hfp.eq
    exact h23.ne (this.symm.trans hf2)
  have hp_lt : p < x₃ := hp_mem.2.lt_of_ne fun hEq ↦ by
    have : f x₃ = x₃ := hEq ▸ hfp.eq
    exact hx13.ne' (this.symm.trans hf3)
  let a : Fin 2 → ℝ := fun i ↦ if i.val = 0 then x₁ else p
  let b : Fin 2 → ℝ := fun i ↦ if i.val = 0 then x₂ else x₃
  have cov0_mid :=
    intervalCovers_of_le_of_le h12.le hp_gt.le hf.continuousOn hf1.le (hf2 ▸ hp_lt.le)
  have cov0_1 := intervalCovers_of_le_of_le h12.le hp_lt.le hf.continuousOn (hf1 ▸ hp_gt.le) hf2.ge
  have cov_mid_1 := intervalCovers_of_ge_of_ge hp_gt.le hp_lt.le hf.continuousOn hfp.eq.le hf2.ge
  have cov1_0 :=
    intervalCovers_of_ge_of_ge hp_lt.le h12.le hf.continuousOn hf3.le (hfp.eq.symm ▸ hp_gt.le)
  have cov1_mid :=
    intervalCovers_of_ge_of_ge hp_lt.le hp_gt.le hf.continuousOn (hf3 ▸ h12.le) hfp.eq.ge
  have iter3_eq : ∀ u v y z : ℝ,
      (∃ c₁ d₁ c₂ d₂ : ℝ, IntervalCovers f u v c₁ d₁ ∧
        IntervalCovers f c₁ d₁ c₂ d₂ ∧ IntervalCovers f c₂ d₂ y z) →
      IntervalCovers (f^[3]) u v y z := fun _ _ _ _ ⟨_, _, _, _, h₁, h₂, h₃⟩ ↦
    (h₁.iterate_add (m := 1) (n := 1) h₂).iterate_add (m := 2) (n := 1) h₃
  refine ⟨a, b, isIntervalHorseshoe_iff.mpr ⟨?_, fun _ ↦ (hf.iterate 3).continuousOn, ?_⟩, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim |
      (exact disjoint_left.mpr fun z hz₀ hz₁ ↦ by
        simp only [a, b, ↓reduceIte, one_ne_zero] at hz₀ hz₁
        linarith [hz₀.1, hz₀.2, hz₁.1, hz₁.2, hp_gt])
  · intro i j
    fin_cases i <;> fin_cases j <;> dsimp only [a, b]
    · exact iter3_eq _ _ _ _ ⟨x₂, p, p, x₃, cov0_mid, cov_mid_1, cov1_0⟩
    · exact iter3_eq _ _ _ _ ⟨p, x₃, x₁, x₂, cov0_1, cov1_0, cov0_1⟩
    · exact iter3_eq _ _ _ _ ⟨x₂, p, p, x₃, cov1_mid, cov_mid_1, cov1_0⟩
    · exact iter3_eq _ _ _ _ ⟨x₁, x₂, x₂, p, cov1_0, cov0_mid, cov_mid_1⟩
  · refine iUnion_subset fun i ↦ ?_
    fin_cases i <;> dsimp only [a, b]
    · exact Icc_subset_Icc_right h23.le
    · exact Icc_subset_Icc_left (h12.trans hp_gt).le

private lemma exists_horseshoe_iterate_three_of_cycle_down {f : ℝ → ℝ} (hf : Continuous f)
    {x₁ x₂ x₃ : ℝ} (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (hf1 : f x₁ = x₃) (hf2 : f x₂ = x₁) (hf3 : f x₃ = x₂) :
    ∃ a b : Fin 2 → ℝ,
      IsIntervalHorseshoe (f^[3]) a b ∧ (⋃ i : Fin 2, Icc (a i) (b i)) ⊆ Icc x₁ x₃ := by
  let g : ℝ → ℝ := fun x ↦ -f (-x)
  have hg : Continuous g := continuous_neg.comp (hf.comp continuous_neg)
  have hg_iter : ∀ n (x : ℝ), g^[n] x = -f^[n] (-x) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; simp [g]
  obtain ⟨a', b', hh', hsub'⟩ :=
    exists_horseshoe_iterate_three_of_cycle_up hg (neg_lt_neg h23) (neg_lt_neg h12)
      (by simp [g, hf3]) (by simp [g, hf2]) (by simp [g, hf1])
  have hmem_neg : ∀ {u v z : ℝ}, z ∈ Icc (-v) (-u) → -z ∈ Icc u v := fun ⟨h₁, h₂⟩ ↦
    ⟨by linarith, by linarith⟩
  refine ⟨fun i ↦ -b' i, fun i ↦ -a' i,
    isIntervalHorseshoe_iff.mpr ⟨?_, fun _ ↦ (hf.iterate 3).continuousOn, ?_⟩, ?_⟩
  · intro i j hij
    exact disjoint_left.mpr fun z hz₁ hz₂ ↦
      Disjoint.notMem_of_mem_left (hh'.disjoint hij) (hmem_neg hz₁) (hmem_neg hz₂)
  · intro i j
    have hcov := hh'.intervalCovers i j
    refine intervalCovers_iff.mpr ⟨neg_le_neg hcov.le_left, neg_le_neg hcov.le_right, fun y hy ↦ ?_⟩
    obtain ⟨w, hw, hgw⟩ := hcov.subset_image (hmem_neg hy)
    refine ⟨-w, ⟨by linarith [hw.2], by linarith [hw.1]⟩, ?_⟩
    rw [hg_iter 3 w] at hgw; linarith
  · refine iUnion_subset fun i x hx ↦ ?_
    have hmem : -x ∈ Icc (-x₃) (-x₁) := hsub' (mem_iUnion.mpr ⟨i, hmem_neg hx⟩)
    exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

private lemma sort_period_three_orbit {f : ℝ → ℝ} {u w x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc u w) (hper : minimalPeriod f x₀ = 3)
    (horb : f x₀ ∈ Icc u w ∧ f^[2] x₀ ∈ Icc u w) :
    ∃ x₁ x₂ x₃ : ℝ, u ≤ x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧ x₃ ≤ w ∧
      ((f x₁ = x₂ ∧ f x₂ = x₃ ∧ f x₃ = x₁) ∨ (f x₁ = x₃ ∧ f x₂ = x₁ ∧ f x₃ = x₂)) := by
  let y₀ := x₀; let y₁ := f x₀; let y₂ := f^[2] x₀
  have hper3 : IsPeriodicPt f 3 x₀ := hper ▸ isPeriodicPt_minimalPeriod f x₀
  have hy2 : f y₁ = y₂ := rfl
  have hy3 : f y₂ = y₀ := hper3.eq
  have hne01 : y₀ ≠ y₁ := fun hEq ↦ by
    have hfix : IsFixedPt f x₀ := hEq.symm
    have := (hfix.isPeriodicPt 1).minimalPeriod_le Nat.one_pos; omega
  have hne02 : y₀ ≠ y₂ := fun hEq ↦ by
    have hper2 : IsPeriodicPt f 2 x₀ := hEq.symm
    have := hper2.minimalPeriod_le (by omega); omega
  have hne12 : y₁ ≠ y₂ := fun hEq ↦ hne02 ((congrArg f hEq).symm.trans hy2 ▸ hy3).symm
  rcases lt_or_gt_of_ne hne01 with h01 | h10
  · rcases lt_or_gt_of_ne hne12 with h12 | h21
    · exact ⟨y₀, y₁, y₂, hx₀.1, h01, h12, horb.2.2, Or.inl ⟨rfl, hy2, hy3⟩⟩
    · rcases lt_or_gt_of_ne hne02 with h02 | h20
      · exact ⟨y₀, y₂, y₁, hx₀.1, h02, h21, horb.1.2, Or.inr ⟨rfl, hy3, hy2⟩⟩
      · exact ⟨y₂, y₀, y₁, horb.2.1, h20, h01, horb.1.2, Or.inl ⟨hy3, rfl, hy2⟩⟩
  · rcases lt_or_gt_of_ne hne12 with h12 | h21
    · rcases lt_or_gt_of_ne hne02 with h02 | h20
      · exact ⟨y₁, y₀, y₂, horb.1.1, h10, h02, horb.2.2, Or.inr ⟨hy2, rfl, hy3⟩⟩
      · exact ⟨y₁, y₂, y₀, horb.1.1, h12, h20, hx₀.2, Or.inl ⟨hy2, hy3, rfl⟩⟩
    · exact ⟨y₂, y₁, y₀, horb.2.1, h21, h10, hx₀.2, Or.inr ⟨hy3, hy2, rfl⟩⟩

/-- **Period-three horseshoe theorem** (globally continuous case): if
$f : \mathbb{R} \to \mathbb{R}$ is continuous and $x_0 \in [u, w]$ has minimal period $3$ with
$f(x_0), f^{[2]}(x_0) \in [u, w]$, then $f^{[3]}$ admits a `Fin 2`-horseshoe contained in
$[u, w]$. -/
theorem exists_horseshoe_iterate_three_of_minimalPeriod_three {f : ℝ → ℝ} {u w x₀ : ℝ}
    (hf : Continuous f) (hx₀ : x₀ ∈ Icc u w) (hper : minimalPeriod f x₀ = 3)
    (horb : f x₀ ∈ Icc u w ∧ f^[2] x₀ ∈ Icc u w) :
    ∃ a b : Fin 2 → ℝ,
      IsIntervalHorseshoe (f^[3]) a b ∧ (⋃ i : Fin 2, Icc (a i) (b i)) ⊆ Icc u w := by
  obtain ⟨x₁, x₂, x₃, hux₁, h12, h23, hx₃w, hcyc⟩ := sort_period_three_orbit hx₀ hper horb
  have hsub_uw := Icc_subset_Icc hux₁ hx₃w
  rcases hcyc with ⟨hf1, hf2, hf3⟩ | ⟨hf1, hf2, hf3⟩
  · obtain ⟨a, b, hh, hsub⟩ := exists_horseshoe_iterate_three_of_cycle_up hf h12 h23 hf1 hf2 hf3
    exact ⟨a, b, hh, hsub.trans hsub_uw⟩
  · obtain ⟨a, b, hh, hsub⟩ := exists_horseshoe_iterate_three_of_cycle_down hf h12 h23 hf1 hf2 hf3
    exact ⟨a, b, hh, hsub.trans hsub_uw⟩

/-- **Period-three horseshoe theorem** (interval self-map case): if $f$ is continuous on $[u, w]$
with $f([u, w]) \subseteq [u, w]$ and $x_0 \in [u, w]$ has minimal period $3$, then $f^{[3]}$
admits a `Fin 2`-horseshoe contained in $[u, w]$. -/
theorem exists_horseshoe_iterate_three_of_minimalPeriod_three_of_mapsTo {f : ℝ → ℝ} {u w x₀ : ℝ}
    (hf : ContinuousOn f (Icc u w)) (hmaps : MapsTo f (Icc u w) (Icc u w))
    (hx₀ : x₀ ∈ Icc u w) (hper : minimalPeriod f x₀ = 3) :
    ∃ a b : Fin 2 → ℝ,
      IsIntervalHorseshoe (f^[3]) a b ∧ (⋃ i : Fin 2, Icc (a i) (b i)) ⊆ Icc u w := by
  have huw : u ≤ w := hx₀.1.trans hx₀.2
  let clamp : ℝ → ℝ := fun x ↦ max u (min w x)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ x : ℝ, clamp x ∈ Icc u w := fun x ↦
    ⟨le_max_left _ _, max_le huw (min_le_left _ _)⟩
  have hclamp_eq : ∀ x ∈ Icc u w, clamp x = x := fun x hx ↦ by
    simp only [clamp, min_eq_right hx.2, max_eq_right hx.1]
  let g : ℝ → ℝ := fun x ↦ f (clamp x)
  have hg_cont : Continuous g := hf.comp_continuous hclamp_cont hclamp_mem
  have hg_iter_eq : ∀ n : ℕ, ∀ x ∈ Icc u w, g^[n] x = f^[n] x := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih x hx]
      exact congrArg f (hclamp_eq (f^[n] x) ((hmaps.iterate n) hx))
  have hper_g : minimalPeriod g x₀ = 3 := by
    have hper3_f : IsPeriodicPt f 3 x₀ := hper ▸ isPeriodicPt_minimalPeriod f x₀
    have hper3_g : IsPeriodicPt g 3 x₀ := by
      change g^[3] x₀ = x₀; rw [hg_iter_eq 3 x₀ hx₀]; exact hper3_f.eq
    refine le_antisymm (hper3_g.minimalPeriod_le (by omega)) ?_
    have hpos := hper3_g.minimalPeriod_pos (by omega)
    by_contra! hlt
    have hper_f_lt : IsPeriodicPt f (minimalPeriod g x₀) x₀ := by
      change f^[minimalPeriod g x₀] x₀ = x₀
      rw [← hg_iter_eq (minimalPeriod g x₀) x₀ hx₀]
      exact (isPeriodicPt_minimalPeriod g x₀).eq
    have := hper_f_lt.minimalPeriod_le hpos; omega
  have horb_g : g x₀ ∈ Icc u w ∧ g^[2] x₀ ∈ Icc u w := by
    have hg1 : g x₀ = f x₀ := hg_iter_eq 1 x₀ hx₀
    rw [hg1, hg_iter_eq 2 x₀ hx₀]
    exact ⟨hmaps hx₀, (hmaps.iterate 2) hx₀⟩
  obtain ⟨a, b, hh_g, hsub⟩ :=
    exists_horseshoe_iterate_three_of_minimalPeriod_three hg_cont hx₀ hper_g horb_g
  have hf3_cont : ContinuousOn (f^[3]) (Icc u w) := by
    have hf2 : ContinuousOn (f^[2]) (Icc u w) := hf.comp hf hmaps
    rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ']
    exact hf.comp hf2 (hmaps.iterate 2)
  refine ⟨a, b, isIntervalHorseshoe_iff.mpr ⟨fun _ _ hij ↦ hh_g.disjoint hij, fun i ↦ hf3_cont.mono
    ((subset_iUnion (fun j : Fin 2 ↦ Icc (a j) (b j)) i).trans hsub), fun i j ↦ ?_⟩, hsub⟩
  have hsub_i := (subset_iUnion (fun k : Fin 2 ↦ Icc (a k) (b k)) i).trans hsub
  have himg_eq : f^[3] '' Icc (a i) (b i) = g^[3] '' Icc (a i) (b i) :=
    image_congr fun x hx ↦ (hg_iter_eq 3 x (hsub_i hx)).symm
  have hcov_g := hh_g.intervalCovers i j
  rw [intervalCovers_iff] at hcov_g ⊢
  rwa [himg_eq]

private lemma le_coverEntropy_and_chaotic_of_fin_two_horseshoe_three {f : ℝ → ℝ} {F : Set ℝ}
    {a b : Fin 2 → ℝ} (hh : IsIntervalHorseshoe (f^[3]) a b)
    (hsub : (⋃ i : Fin 2, Icc (a i) (b i)) ⊆ F) :
    (((Real.log 2 / 3 : ℝ) : EReal) ≤ coverEntropy f F) ∧
      0 < Real.log 2 / 3 ∧ IsLiYorkeChaoticOn f F := by
  have hent := hh.le_coverEntropy_of_iterate (m := 3) (by omega) hsub
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hent
  exact ⟨hent, div_pos (Real.log_pos (by norm_num)) (by norm_num),
    hh.isLiYorkeChaoticOn_fin_two_of_iterate (by omega) hsub⟩

/-- **Li--Yorke period-three chaos and topological entropy theorem** (globally continuous case):
if $f : \mathbb{R} \to \mathbb{R}$ is continuous and $x_0 \in [u, w]$ has minimal period $3$ with
$f(x_0), f^{[2]}(x_0) \in [u, w]$, then $h_{\mathrm{top}}(f; [u, w]) \ge \frac{\log 2}{3} > 0$
and $f$ is Li--Yorke chaotic on $[u, w]$. -/
theorem le_coverEntropy_and_isLiYorkeChaoticOn_of_minimalPeriod_three {f : ℝ → ℝ} {u w x₀ : ℝ}
    (hf : Continuous f) (hx₀ : x₀ ∈ Icc u w) (hper : minimalPeriod f x₀ = 3)
    (horb : f x₀ ∈ Icc u w ∧ f^[2] x₀ ∈ Icc u w) :
    (((Real.log 2 / 3 : ℝ) : EReal) ≤ coverEntropy f (Icc u w)) ∧
      0 < Real.log 2 / 3 ∧ IsLiYorkeChaoticOn f (Icc u w) := by
  obtain ⟨a, b, hh, hsub⟩ :=
    exists_horseshoe_iterate_three_of_minimalPeriod_three hf hx₀ hper horb
  exact le_coverEntropy_and_chaotic_of_fin_two_horseshoe_three hh hsub

/-- **Li--Yorke period-three chaos and topological entropy theorem** (interval self-map case):
if $f$ is continuous on $[u, w]$ with $f([u, w]) \subseteq [u, w]$ and $x_0 \in [u, w]$ has
minimal period $3$, then $h_{\mathrm{top}}(f; [u, w]) \ge \frac{\log 2}{3} > 0$ and $f$ is
Li--Yorke chaotic on $[u, w]$. -/
theorem le_coverEntropy_and_isLiYorkeChaoticOn_of_minimalPeriod_three_of_mapsTo
    {f : ℝ → ℝ} {u w x₀ : ℝ} (hf : ContinuousOn f (Icc u w))
    (hmaps : MapsTo f (Icc u w) (Icc u w)) (hx₀ : x₀ ∈ Icc u w) (hper : minimalPeriod f x₀ = 3) :
    (((Real.log 2 / 3 : ℝ) : EReal) ≤ coverEntropy f (Icc u w)) ∧
      0 < Real.log 2 / 3 ∧ IsLiYorkeChaoticOn f (Icc u w) := by
  obtain ⟨a, b, hh, hsub⟩ :=
    exists_horseshoe_iterate_three_of_minimalPeriod_three_of_mapsTo hf hmaps hx₀ hper
  exact le_coverEntropy_and_chaotic_of_fin_two_horseshoe_three hh hsub

end PeriodThreeChaos

section ConcreteWitnesses

private def threeFoldSawtooth : ℝ → ℝ :=
  fun x ↦ max (min (3 * x) (2 - 3 * x)) (3 * x - 2)

private lemma continuous_threeFoldSawtooth : Continuous threeFoldSawtooth :=
  ((continuous_const.mul continuous_id).min
    (continuous_const.sub (continuous_const.mul continuous_id))).max
    ((continuous_const.mul continuous_id).sub continuous_const)

private noncomputable def witnessLeft : Fin 2 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨_ + 1, _⟩ => 2 / 3

private noncomputable def witnessRight : Fin 2 → ℝ
  | ⟨0, _⟩ => 1 / 3
  | ⟨_ + 1, _⟩ => 1

private lemma isIntervalHorseshoe_threeFoldSawtooth :
    IsIntervalHorseshoe threeFoldSawtooth witnessLeft witnessRight := by
  have h0 : threeFoldSawtooth 0 = 0 := by norm_num [threeFoldSawtooth]
  have h13 : threeFoldSawtooth (1 / 3) = 1 := by norm_num [threeFoldSawtooth]
  have h23 : threeFoldSawtooth (2 / 3) = 0 := by norm_num [threeFoldSawtooth]
  have h1 : threeFoldSawtooth 1 = 1 := by norm_num [threeFoldSawtooth]
  refine isIntervalHorseshoe_iff.mpr ⟨?_, fun _ ↦ continuous_threeFoldSawtooth.continuousOn, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim |
      (exact disjoint_left.mpr fun x hx₀ hx₁ ↦ by
        dsimp only [witnessLeft, witnessRight] at hx₀ hx₁; linarith [hx₀.1, hx₀.2, hx₁.1, hx₁.2])
  · intro i j
    fin_cases i <;> fin_cases j <;> dsimp only [witnessLeft, witnessRight] <;>
      refine intervalCovers_of_le_of_le (by norm_num) (by norm_num)
        continuous_threeFoldSawtooth.continuousOn ?_ ?_ <;>
      norm_num [h0, h13, h23, h1]

/-- Non-degenerate `[Nontrivial]` positive witness for `Dynamics.IsIntervalHorseshoe` on
$\mathbb{R}$ with two strictly non-singleton intervals $[0, 1/3]$ and $[2/3, 1]$. -/
theorem exists_isIntervalHorseshoe_real :
    ∃ (f : ℝ → ℝ) (a b : Fin 2 → ℝ),
      (∀ i : Fin 2, a i < b i) ∧ IsIntervalHorseshoe f a b := by
  refine ⟨threeFoldSawtooth, witnessLeft, witnessRight, fun i ↦ ?_,
    isIntervalHorseshoe_threeFoldSawtooth⟩
  fin_cases i <;> dsimp only [witnessLeft, witnessRight] <;> norm_num

/-- Non-degenerate `[Nontrivial]` negative witness for `Dynamics.IsIntervalHorseshoe` on
$\mathbb{R}$: the identity map fails to form a `Fin 2`-horseshoe on $[0, 1/3]$ and $[2/3, 1]$. -/
theorem exists_not_isIntervalHorseshoe_real :
    ∃ (f : ℝ → ℝ) (a b : Fin 2 → ℝ),
      (∀ i : Fin 2, a i < b i) ∧ ¬ IsIntervalHorseshoe f a b := by
  refine ⟨id, witnessLeft, witnessRight, fun i ↦ ?_, fun hh ↦ ?_⟩
  · fin_cases i <;> dsimp only [witnessLeft, witnessRight] <;> norm_num
  · have hcov := hh.intervalCovers ⟨0, by decide⟩ ⟨1, by decide⟩
    dsimp only [witnessLeft, witnessRight] at hcov
    obtain ⟨x, hx, hfx⟩ := hcov.subset_image ⟨by norm_num, le_rfl⟩
    simp only [id_eq] at hfx
    linarith [hx.2, hfx]

/-- Non-degenerate `[Nontrivial]` positive witness for `Dynamics.IsLiYorkeChaoticOn` on
$[0, 1] \subseteq \mathbb{R}$. -/
theorem exists_isLiYorkeChaoticOn_real :
    ∃ (f : ℝ → ℝ) (F : Set ℝ), F.Nontrivial ∧ IsLiYorkeChaoticOn f F := by
  refine ⟨threeFoldSawtooth, Icc 0 1, ⟨0, by norm_num, 1, by norm_num, by norm_num⟩, ?_⟩
  refine isIntervalHorseshoe_threeFoldSawtooth.isLiYorkeChaoticOn (iUnion_subset fun i ↦ ?_)
  fin_cases i <;> dsimp only [witnessLeft, witnessRight] <;>
    exact Icc_subset_Icc (by norm_num) (by norm_num)

/-- Non-degenerate `[Nontrivial]` negative witness for `Dynamics.IsLiYorkeChaoticOn` on
$[0, 1] \subseteq \mathbb{R}$: the identity map admits no uncountable scrambled set. -/
theorem exists_not_isLiYorkeChaoticOn_real :
    ∃ (f : ℝ → ℝ) (F : Set ℝ), F.Nontrivial ∧ ¬ IsLiYorkeChaoticOn f F := by
  refine ⟨id, Icc 0 1, ⟨0, by norm_num, 1, by norm_num, by norm_num⟩, fun hchaos ↦ ?_⟩
  obtain ⟨S, _, hcnt, hscr⟩ := isLiYorkeChaoticOn_iff.mp hchaos
  refine hcnt (Set.Subsingleton.countable fun x hx y hy ↦ ?_)
  by_contra hxy
  obtain ⟨hprox, _⟩ := isMetricLiYorkePair_iff.mp ((isScrambledSet_iff.mp hscr) hx hy hxy)
  obtain ⟨n, _, hlt⟩ := hprox (dist x y) (dist_pos.mpr hxy) 0
  simp only [Function.iterate_id, id_eq, lt_self_iff_false] at hlt

end ConcreteWitnesses

end Dynamics
