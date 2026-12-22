module

public import PaperLib.Analysis.PositiveDefinite.MercerBessel
public import PaperLib.Analysis.PositiveDefinite.StrictPosDef

import PaperLib.Analysis.PositiveDefinite.MercerExpansion

/-!
# Mercer Countable Eigenfunction Expansions and Strictly Positive-Definite Enumerations

On a compact metric space `X` equipped with a finite open-positive Borel measure `μ`, this module
builds on `PaperLib.Analysis.PositiveDefinite.MercerBessel` and
`PaperLib.Analysis.PositiveDefinite.StrictPosDef` to prove:

1. **Countable continuous eigenfunction expansion (`MeasureTheory.exists_mercerExpansion`)**: for
   every continuous positive-semidefinite kernel `K : C(X × X, ℝ)`, there exist a countable index
   type `ι` with decidable equality, strictly positive summable eigenvalues `lam : ι → ℝ`, and
   continuous `L²(μ)`-orthonormal eigenfunctions `φ : ι → C(X, ℝ)` satisfying the pointwise
   integral equation, trace and Hilbert–Schmidt identities, and pointwise, absolute, and uniform
   convergence on `X × X`.
2. **Strictly positive-definite `ℕ`-indexed expansion
   (`MeasureTheory.exists_nat_mercerExpansion_of_isStrictlyPosDef`)**: when `X` is infinite and `K`
   is strictly positive definite (`Matrix.IsStrictlyPosDef`), the positive spectrum is countably
   infinite and admits a nonincreasing enumeration `(lam k, φ k)_{k : ℕ}` with `0 < lam k` and
   uniform convergence of `Finset.range N` partial sums.

## Main declarations

- `MeasureTheory.exists_mercerExpansion`
- `MeasureTheory.exists_nat_mercerExpansion_of_isStrictlyPosDef`

## References

* Jieao Zhu, Zijian Zhang, Zhongzhichao Wan, Linglong Dai, *Finite-Time Capacity: Making
  Exceed-Shannon Possible?*, arXiv:2111.00444 (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

universe u

namespace MeasureTheory

section MercerEigenbasisCompact

variable {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

/-- **Mercer eigenfunction expansion on compact metric spaces**: for any continuous
positive-semidefinite kernel `K : C(X × X, ℝ)` on a compact metric space `X` equipped with a
finite open-positive Borel measure `μ`, there exist a countable index type `ι` with decidable
equality, strictly positive summable eigenvalues `lam : ι → ℝ`, and continuous
`L²(μ)`-orthonormal eigenfunctions `φ : ι → C(X, ℝ)` satisfying the pointwise integral
equation, trace and Hilbert–Schmidt identities, and pointwise, absolute, and uniform
convergence of the Mercer series on `X × X`. -/
theorem exists_mercerExpansion [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef) :
    ∃ (ι : Type u) (_ : Countable ι) (_ : DecidableEq ι) (lam : ι → ℝ)
      (φ : ι → C(X, ℝ)),
      (∀ i, 0 < lam i) ∧
      Summable lam ∧
      (∑' i, lam i = ∫ x, K (x, x) ∂μ) ∧
      (∑' i, lam i ^ 2 = ∫ x, ∫ y, K (x, y) ^ 2 ∂μ ∂μ) ∧
      (∀ i j, ∫ x, φ i x * φ j x ∂μ = if i = j then 1 else 0) ∧
      (∀ i x, ∫ y, K (x, y) * φ i y ∂μ = lam i * φ i x) ∧
      (∀ x y, HasSum (fun i ↦ lam i * φ i x * φ i y) (K (x, y))) ∧
      (∀ x y, Summable (fun i ↦ |lam i * φ i x * φ i y|)) ∧
      TendstoUniformly
        (fun f : Finset ι ↦ fun p : X × X ↦ ∑ i ∈ f, lam i * φ i p.1 * φ i p.2)
        K atTop := by
  classical
  obtain ⟨lam₀, e₀, hlam₀_nn, _, hlam₀_sum, hlam₀_tsum, _,
        he₀_ne, he₀_sq, he₀_eig, he₀_hasSum, _⟩ :=
    exists_mercer_expansion (μ := μ) hK_psd
  let ι : Type u := ULift.{u} {k : ℕ // 0 < lam₀ k}
  let instDec : DecidableEq ι := inferInstance
  let lam : ι → ℝ := fun r ↦ lam₀ r.down.val
  let φ : ι → C(X, ℝ) := fun r ↦ e₀ r.down.val
  have hlam_pos (r : ι) : 0 < lam r := r.down.property
  have hφ_orth (r₁ r₂ : ι) :
      ∫ x, φ r₁ x * φ r₂ x ∂μ = if r₁ = r₂ then 1 else 0 := by
    by_cases h12 : r₁ = r₂
    · subst h12
      simpa [φ, sq] using he₀_sq r₁.down.val r₁.down.property
    · simp only [h12, ↓reduceIte]
      exact he₀_ne r₁.down.val r₂.down.val fun h ↦ h12 (ULift.ext (Subtype.ext h))
  have hφ_eig (r : ι) (x : X) : ∫ y, K (x, y) * φ r y ∂μ = lam r * φ r x :=
    he₀_eig r.down.val x
  have hhasSum (x y : X) : HasSum (fun r : ι ↦ lam r * φ r x * φ r y) (K (x, y)) := by
    have hsub : HasSum
        (fun k : {k : ℕ // 0 < lam₀ k} ↦
          lam₀ k.val * e₀ k.val x * e₀ k.val y) (K (x, y)) := by
      refine (hasSum_subtype_iff_of_support_subset (s := {k : ℕ | 0 < lam₀ k}) ?_).2
        (he₀_hasSum x y)
      intro k hk
      by_contra hnot
      have hk0 : lam₀ k = 0 := le_antisymm (not_lt.1 hnot) (hlam₀_nn k)
      exact hk (by simp [hk0])
    exact (Equiv.ulift.hasSum_iff).2 hsub
  obtain ⟨hdiag_fin_le, hlam_sum, hdiag_summ, habs_summ, hterm_summ⟩ :=
    mercer_diag_sum_le_and_summable (μ := μ) hK_psd lam φ hlam_pos hφ_orth hφ_eig
  have hlam_tsum : ∑' r : ι, lam r = ∫ x, K (x, x) ∂μ := by
    have hsub : ∑' k : {k : ℕ // 0 < lam₀ k}, lam₀ k.val = ∫ x, K (x, x) ∂μ := by
      have hs :
          HasSum (fun k : {k : ℕ // 0 < lam₀ k} ↦ lam₀ k.val) (∫ x, K (x, x) ∂μ) := by
        refine (hasSum_subtype_iff_of_support_subset (s := {k : ℕ | 0 < lam₀ k}) ?_).2
          (hlam₀_tsum ▸ hlam₀_sum.hasSum)
        intro k hk
        by_contra hnot
        have hk0 : lam₀ k = 0 := le_antisymm (not_lt.1 hnot) (hlam₀_nn k)
        exact hk (by simp [hk0])
      exact hs.tsum_eq
    exact (Equiv.ulift.tsum_eq fun k : {k : ℕ // 0 < lam₀ k} ↦ lam₀ k.val).trans hsub
  have hunif : TendstoUniformly
      (fun f : Finset ι ↦ fun p : X × X ↦ ∑ r ∈ f, lam r * φ r p.1 * φ r p.2) K atTop :=
    tendstoUniformly_mercer_of_hasSum K lam φ hlam_pos hdiag_fin_le hdiag_summ habs_summ
      hterm_summ hhasSum
  have hhs_eq : ∑' r : ι, lam r ^ 2 = ∫ x, ∫ y, K (x, y) ^ 2 ∂μ ∂μ :=
    hilbertSchmidt_tsum_sq_of_mercer_tendstoUniformly K lam φ hφ_orth hunif
  exact ⟨ι, inferInstance, instDec, lam, φ, hlam_pos, hlam_sum, hlam_tsum, hhs_eq,
    hφ_orth, hφ_eig, hhasSum, habs_summ, hunif⟩

private lemma exists_nat_antitone_equiv_of_countable_infinite {ι : Type*} [Countable ι]
    [Infinite ι] (lam : ι → ℝ) (hlam_pos : ∀ r, 0 < lam r) (hlam_sum : Summable lam) :
    ∃ e : ℕ ≃ ι, Antitone (lam ∘ e) := by
  classical
  obtain ⟨idx, hidx_inj⟩ := exists_injective_nat ι
  let lt : ι → ι → Prop := fun r₁ r₂ ↦
    lam r₂ < lam r₁ ∨ (lam r₁ = lam r₂ ∧ idx r₁ < idx r₂)
  have hlt_irrefl : ∀ r, ¬ lt r r := fun r h ↦ by
    rcases h with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
  have hlt_trans : ∀ {a b c}, lt a b → lt b c → lt a c := by
    rintro a b c (hab | ⟨hab1, hab2⟩) (hbc | ⟨hbc1, hbc2⟩)
    · exact Or.inl (hbc.trans hab)
    · exact Or.inl (hbc1 ▸ hab)
    · exact Or.inl (hab1.symm ▸ hbc)
    · exact Or.inr ⟨hab1.trans hbc1, hab2.trans hbc2⟩
  have hlt_trich : ∀ a b, a = b ∨ lt a b ∨ lt b a := by
    intro a b
    rcases lt_trichotomy (lam b) (lam a) with h1 | h1 | h1
    · exact Or.inr (Or.inl (Or.inl h1))
    · rcases lt_trichotomy (idx a) (idx b) with h2 | h2 | h2
      · exact Or.inr (Or.inl (Or.inr ⟨h1.symm, h2⟩))
      · exact Or.inl (hidx_inj h2)
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inl h1))
  have hfin (x : ι) : ({y : ι | lt y x}).Finite := by
    have hge := Filter.Tendsto.eventually_lt_const (hlam_pos x) hlam_sum.tendsto_cofinite_zero
    refine hge.subset fun y hy ↦ ?_
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    rcases hy with hy | ⟨hy, _⟩
    · exact hy.le
    · exact hy.symm.le
  let rank : ι → ℕ := fun x ↦ (hfin x).toFinset.card
  have hrank_strict : ∀ {y x}, lt y x → rank y < rank x := by
    intro y x hyx
    have hsub : (hfin y).toFinset ⊆ (hfin x).toFinset := fun z hz ↦
      (hfin x).mem_toFinset.2 (hlt_trans ((hfin y).mem_toFinset.1 hz) hyx)
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2
      ⟨y, (hfin x).mem_toFinset.2 hyx, fun hy ↦ hlt_irrefl y ((hfin y).mem_toFinset.1 hy)⟩)
  have hrank_inj : Function.Injective rank := by
    intro a b hab
    rcases hlt_trich a b with rfl | h | h
    · rfl
    · exact absurd hab (hrank_strict h).ne
    · exact absurd hab.symm (hrank_strict h).ne
  have hwf : WellFounded lt := by
    rw [WellFounded.wellFounded_iff_has_min]
    intro S ⟨x, hx⟩
    have hex : ∃ n : ℕ, ∃ y ∈ S, rank y = n := ⟨rank x, x, hx, rfl⟩
    obtain ⟨y₀, hy₀S, hy₀_rank⟩ := Nat.find_spec hex
    refine ⟨y₀, hy₀S, fun y hyS hy_lt ↦ ?_⟩
    have hlt_nat : rank y < Nat.find hex := hy₀_rank ▸ hrank_strict hy_lt
    exact Nat.find_min hex hlt_nat ⟨y, hyS, rfl⟩
  have hrank_surj : Function.Surjective rank := by
    intro n
    have hne : ({x : ι | n ≤ rank x}).Nonempty := by
      by_contra hne'
      rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hne'
      simp only [Set.mem_ofPred_eq, not_le] at hne'
      have hinj : Function.Injective (fun x : ι ↦ (⟨rank x, hne' x⟩ : Fin n)) :=
        fun a b h ↦ hrank_inj (Fin.mk.inj h)
      exact (Finite.of_injective _ hinj).false
    let x₀ : ι := hwf.min {x : ι | n ≤ rank x} hne
    have hx₀_ge : n ≤ rank x₀ := hwf.min_mem _ hne
    have hx₀_lt : ∀ y, lt y x₀ → rank y < n := fun y hy ↦ by
      by_contra! hge
      exact hwf.not_lt_min _ hge hy
    let g : (hfin x₀).toFinset → Fin n := fun y ↦
      ⟨rank y.val, hx₀_lt y.val ((hfin x₀).mem_toFinset.1 y.property)⟩
    have hg_inj : Function.Injective g :=
      fun a b h ↦ Subtype.ext (hrank_inj (Fin.mk.inj h))
    have hx₀_le : rank x₀ ≤ n := by
      have hc := Fintype.card_le_of_injective g hg_inj
      simpa [rank] using hc
    exact ⟨x₀, le_antisymm hx₀_le hx₀_ge⟩
  let e : ℕ ≃ ι := (Equiv.ofBijective rank ⟨hrank_inj, hrank_surj⟩).symm
  refine ⟨e, fun a b hab ↦ ?_⟩
  have hrank_le : rank (e a) ≤ rank (e b) := by
    have ha : rank (e a) = a :=
      (Equiv.ofBijective rank ⟨hrank_inj, hrank_surj⟩).apply_symm_apply a
    have hb : rank (e b) = b :=
      (Equiv.ofBijective rank ⟨hrank_inj, hrank_surj⟩).apply_symm_apply b
    omega
  have hnot : ¬ lt (e b) (e a) := fun h ↦ (hrank_strict h).not_ge hrank_le
  rcases hlt_trich (e b) (e a) with h | h | h
  · dsimp only [Function.comp_apply]; rw [h]
  · exact absurd h hnot
  · rcases h with h1 | ⟨h1, _⟩
    · dsimp only [Function.comp_apply]; exact h1.le
    · dsimp only [Function.comp_apply]; exact h1.symm.le

/-- **Strictly positive-definite `ℕ`-indexed Mercer expansion**: when `X` is an infinite compact
metric space with a finite open-positive Borel measure `μ` and `K : C(X × X, ℝ)` is strictly
positive definite (`Matrix.IsStrictlyPosDef`), the positive spectrum is countably infinite and
admits a nonincreasing enumeration `(lam k, φ k)_{k : ℕ}` with `0 < lam k`, full trace and
Hilbert–Schmidt identities, `L²(μ)`-orthonormality, pointwise and absolute series convergence,
and uniform convergence of `Finset.range N` partial sums on `X × X`. -/
theorem exists_nat_mercerExpansion_of_isStrictlyPosDef [Infinite X] [μ.IsOpenPosMeasure]
    {K : C(X × X, ℝ)} (hK_spd : Matrix.IsStrictlyPosDef fun x y ↦ K (x, y)) :
    ∃ (lam : ℕ → ℝ) (φ : ℕ → C(X, ℝ)),
      (∀ k, 0 < lam k) ∧
      Antitone lam ∧
      Summable lam ∧
      (∑' k, lam k = ∫ x, K (x, x) ∂μ) ∧
      (∑' k, lam k ^ 2 = ∫ x, ∫ y, K (x, y) ^ 2 ∂μ ∂μ) ∧
      (∀ j k, ∫ x, φ j x * φ k x ∂μ = if j = k then 1 else 0) ∧
      (∀ k x, ∫ y, K (x, y) * φ k y ∂μ = lam k * φ k x) ∧
      (∀ x y, HasSum (fun k ↦ lam k * φ k x * φ k y) (K (x, y))) ∧
      (∀ x y, Summable (fun k ↦ |lam k * φ k x * φ k y|)) ∧
      TendstoUniformly
        (fun N : ℕ ↦ fun p : X × X ↦ ∑ k ∈ Finset.range N, lam k * φ k p.1 * φ k p.2)
        K atTop := by
  have hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef :=
    fun n x ↦ hK_spd.posSemidef.submatrix x
  obtain ⟨ι, hι_count, hι_dec, lam₀, φ₀, hlam₀_pos, hlam₀_sum, hlam₀_tsum, hhs₀,
        hφ₀_orth, hφ₀_eig, hhasSum₀, habs₀, hunif₀⟩ :=
    exists_mercerExpansion (μ := μ) hK_psd
  have hι_inf : Infinite ι := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    let _ : Fintype ι := Fintype.ofFinite ι
    let emb := Infinite.natEmbedding X
    let x : Fin (Fintype.card ι + 1) → X := fun a ↦ emb a.val
    have hx_inj : Function.Injective x := fun a b h ↦ Fin.ext (emb.injective h)
    let L : (Fin (Fintype.card ι + 1) → ℝ) →ₗ[ℝ] (ι → ℝ) :=
      { toFun := fun c r ↦ ∑ a, c a * φ₀ r (x a)
        map_add' := fun c d ↦ funext fun r ↦ by
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun s c ↦ funext fun r ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
    have hfinrank :
        Module.finrank ℝ (ι → ℝ) <
          Module.finrank ℝ (Fin (Fintype.card ι + 1) → ℝ) := by
      rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin]
      omega
    obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hfinrank)
    rw [LinearMap.mem_ker] at hc_mem
    have hpos_quad := (Matrix.isStrictlyPosDef_iff_sum_pos.1 hK_spd).2
      (Fintype.card ι + 1) x hx_inj c hc_ne
    have hquad_zero : (∑ a, ∑ b, (starRingEnd ℝ) (c a) * K (x a, x b) * c b) = 0 := by
      have hterm_eq (a b : Fin (Fintype.card ι + 1)) :
          HasSum (fun r : ι ↦ lam₀ r * (c a * φ₀ r (x a)) * (c b * φ₀ r (x b)))
            ((starRingEnd ℝ) (c a) * K (x a, x b) * c b) := by
        rw [RCLike.conj_to_real]
        have h1 := ((hhasSum₀ (x a) (x b)).mul_left (c a)).mul_right (c b)
        refine h1.congr_fun fun r ↦ ?_
        ring
      have hsum_ab := hasSum_sum (s := Finset.univ) fun a _ ↦
        hasSum_sum (s := Finset.univ) fun b _ ↦ hterm_eq a b
      have hswap :
          (fun r : ι ↦ ∑ a, ∑ b, lam₀ r * (c a * φ₀ r (x a)) * (c b * φ₀ r (x b))) =
            fun _ ↦ (0 : ℝ) := by
        ext r
        have hzero_r : ∑ a, c a * φ₀ r (x a) = 0 := congrFun hc_mem r
        have hterm (a : Fin (Fintype.card ι + 1)) :
            ∑ b, lam₀ r * (c a * φ₀ r (x a)) * (c b * φ₀ r (x b)) =
              lam₀ r * (c a * φ₀ r (x a)) * ∑ b, c b * φ₀ r (x b) := by
          rw [Finset.mul_sum]
        simp_rw [hterm, hzero_r, mul_zero, Finset.sum_const_zero]
      rw [hswap] at hsum_ab
      exact hsum_ab.unique hasSum_zero
    linarith
  obtain ⟨e, he_anti⟩ :=
    exists_nat_antitone_equiv_of_countable_infinite lam₀ hlam₀_pos hlam₀_sum
  let lam : ℕ → ℝ := lam₀ ∘ e
  let φ : ℕ → C(X, ℝ) := φ₀ ∘ e
  refine ⟨lam, φ, fun k ↦ hlam₀_pos (e k), he_anti, e.summable_iff.2 hlam₀_sum,
    (e.tsum_eq lam₀).trans hlam₀_tsum, ?_, fun j k ↦ ?_,
    fun k x ↦ hφ₀_eig (e k) x, fun x y ↦ (e.hasSum_iff).2 (hhasSum₀ x y),
    fun x y ↦ e.summable_iff.2 (habs₀ x y), ?_⟩
  · change ∑' k : ℕ, lam₀ (e k) ^ 2 = _
    rw [e.tsum_eq (fun r ↦ lam₀ r ^ 2), hhs₀]
  · change ∫ x, φ₀ (e j) x * φ₀ (e k) x ∂μ = _
    rw [hφ₀_orth (e j) (e k)]; simp [e.apply_eq_iff_eq]
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨f, hf⟩ :=
      Filter.eventually_atTop.1 ((Metric.tendstoUniformly_iff.1 hunif₀) ε hε)
    refine eventually_atTop.2 ⟨(f.map e.symm.toEmbedding).sup id + 1, fun N hN p ↦ ?_⟩
    have hsub : f ⊆ (Finset.range N).map e.toEmbedding := fun r hr ↦ by
      refine Finset.mem_map.2 ⟨e.symm r, Finset.mem_range.2 ?_, by simp⟩
      have hle : e.symm r ≤ (f.map e.symm.toEmbedding).sup id :=
        Finset.le_sup (f := id) (Finset.mem_map.2 ⟨r, hr, rfl⟩)
      omega
    have h1 := hf _ hsub p
    simpa only [lam, φ, Function.comp_apply, Finset.sum_map, Function.Embedding.coeFn_mk] using h1

end MercerEigenbasisCompact

end MeasureTheory

end
