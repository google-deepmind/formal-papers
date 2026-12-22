module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleOperator
public import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleCone

import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Ruelle Eigenmeasure, Gibbs Measure, and Natural Two-Sided Extension

Completes the pure-proof under standard Lean axioms of the Ruelle–Perron–Frobenius theorem for
primitive shifts of finite
type by constructing the eigenmeasure `m` via Riesz–Markov–Kakutani from the Birkhoff-cone spectral
gap, upgrading the eigenmeasure identity to all bounded measurable observables, verifying shift
invariance of the Gibbs measure `ν = h · m`, and constructing the two-sided natural extension
`νHat` via Sinai's left-extension section.

## Main declarations
- `Dynamics.ruelle_perronFrobenius_branch_exists`: full existence of the Ruelle–Perron–Frobenius
  data `(lam, h, m, ν, νHat)` expressed for `Dynamics.sftBranchTransferOp`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal

namespace Dynamics

/-! ### Compactness, Uniform Continuity, and Hölder Density -/

private lemma exists_abs_le_of_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : C(X, ℝ)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M := by
  rcases isEmpty_or_nonempty X with hemp | hne
  · exact ⟨0, le_rfl, hemp.elim⟩
  · obtain ⟨x₀, _, hmax⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty f.continuous.abs.continuousOn
    exact ⟨|f x₀|, abs_nonneg _, fun x ↦ hmax (Set.mem_univ x)⟩

private lemma integrable_of_abs_le_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    Integrable f μ :=
  .of_bound hf.aestronglyMeasurable M
    (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hM x))

private lemma integrable_of_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] (f : C(X, ℝ)) :
    Integrable f μ := by
  obtain ⟨M, _, hM⟩ := exists_abs_le_of_continuous f
  exact integrable_of_abs_le_bound μ f.continuous.measurable hM

private lemma uniformContinuous_oneSided {ι : Type*} [Finite ι] [TopologicalSpace ι]
    [DiscreteTopology ι] {T : ι → ι → Prop} (g : C(OneSidedMarkovSpace T, ℝ)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ k : ℕ, ∀ x y : OneSidedMarkovSpace T, OneSidedAgreesUpTo k x y → |g x - g y| < ε := by
  by_contra hno
  push Not at hno
  let K : ℕ → Set (OneSidedMarkovSpace T × OneSidedMarkovSpace T) :=
    fun k ↦ {p | OneSidedAgreesUpTo k p.1 p.2 ∧ ε ≤ |g p.1 - g p.2|}
  have hK_ne : ∀ k, (K k).Nonempty := fun k ↦ by
    obtain ⟨x, y, hxy, hge⟩ := hno k
    exact ⟨(x, y), hxy, hge⟩
  have hK_closed : ∀ k, IsClosed (K k) := fun k ↦ by
    have heq : K k =
        (⋂ j : Fin k, {p : OneSidedMarkovSpace T × OneSidedMarkovSpace T |
          p.1.val j.val = p.2.val j.val}) ∩
        {p : OneSidedMarkovSpace T × OneSidedMarkovSpace T | ε ≤ |g p.1 - g p.2|} := by
      ext ⟨x, y⟩
      simp only [K, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, oneSidedAgreesUpTo_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ h1 j.val j.isLt, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun j hj ↦ h1 ⟨j, hj⟩, h2⟩⟩
    rw [heq]
    refine (isClosed_iInter fun j ↦ isClosed_eq
      ((continuous_apply j.val).comp (continuous_subtypeVal.comp continuous_fst))
      ((continuous_apply j.val).comp (continuous_subtypeVal.comp continuous_snd))).inter ?_
    exact isClosed_le continuous_const
      ((g.continuous.comp continuous_fst).sub (g.continuous.comp continuous_snd)).abs
  have hK_anti : ∀ k, K (k + 1) ⊆ K k := fun k ⟨x, y⟩ ⟨h1, h2⟩ ↦
    ⟨fun j hj ↦ h1 j (Nat.lt_succ_of_lt hj), h2⟩
  obtain ⟨⟨x, y⟩, hmem⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K hK_anti hK_ne (hK_closed 0).isCompact hK_closed
  have hxy : x = y := Subtype.ext (funext fun j ↦ (Set.mem_iInter.mp hmem (j + 1)).1 j (by omega))
  have hge : ε ≤ |g x - g y| := (Set.mem_iInter.mp hmem 0).2
  rw [hxy, sub_self, abs_zero] at hge
  linarith

private lemma uniformContinuous_twoSided {ι : Type*} [Finite ι] [TopologicalSpace ι]
    [DiscreteTopology ι] {T : ι → ι → Prop} (F : C(TwoSidedMarkovSpace T, ℝ)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ k : ℕ, ∀ ω₁ ω₂ : TwoSidedMarkovSpace T,
      TwoSidedAgreesUpTo k ω₁ ω₂ → |F ω₁ - F ω₂| < ε := by
  by_contra hno
  push Not at hno
  let K : ℕ → Set (TwoSidedMarkovSpace T × TwoSidedMarkovSpace T) :=
    fun k ↦ {p | TwoSidedAgreesUpTo k p.1 p.2 ∧ ε ≤ |F p.1 - F p.2|}
  have hK_ne : ∀ k, (K k).Nonempty := fun k ↦ by
    obtain ⟨ω₁, ω₂, h12, hge⟩ := hno k
    exact ⟨(ω₁, ω₂), h12, hge⟩
  have hK_closed : ∀ k, IsClosed (K k) := fun k ↦ by
    have heq : K k =
        (⋂ j : {m : ℤ // |m| ≤ (k : ℤ)},
          {p : TwoSidedMarkovSpace T × TwoSidedMarkovSpace T | p.1.val j.val = p.2.val j.val}) ∩
        {p : TwoSidedMarkovSpace T × TwoSidedMarkovSpace T | ε ≤ |F p.1 - F p.2|} := by
      ext ⟨ω₁, ω₂⟩
      simp only [K, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, twoSidedAgreesUpTo_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ h1 j.val j.property, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun m hm ↦ h1 ⟨m, hm⟩, h2⟩⟩
    rw [heq]
    refine (isClosed_iInter fun j ↦ isClosed_eq
      ((continuous_apply j.val).comp (continuous_subtypeVal.comp continuous_fst))
      ((continuous_apply j.val).comp (continuous_subtypeVal.comp continuous_snd))).inter ?_
    exact isClosed_le continuous_const
      ((F.continuous.comp continuous_fst).sub (F.continuous.comp continuous_snd)).abs
  have hK_anti : ∀ k, K (k + 1) ⊆ K k := fun k ⟨ω₁, ω₂⟩ ⟨h1, h2⟩ ↦
    ⟨fun m hm ↦ h1 m (hm.trans (by omega)), h2⟩
  obtain ⟨⟨ω₁, ω₂⟩, hmem⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K hK_anti hK_ne (hK_closed 0).isCompact hK_closed
  have h12 : ω₁ = ω₂ := Subtype.ext (funext fun m ↦ by
    refine (Set.mem_iInter.mp hmem m.natAbs).1 m ?_
    rw [Int.abs_eq_natAbs])
  have hge : ε ≤ |F ω₁ - F ω₂| := (Set.mem_iInter.mp hmem 0).2
  rw [h12, sub_self, abs_zero] at hge
  linarith

private lemma exists_isOneSidedHolder_approx {ι : Type*} [Finite ι] [TopologicalSpace ι]
    [DiscreteTopology ι] {T : ι → ι → Prop} {ρ : ℝ} (hρ0 : 0 < ρ)
    (g : C(OneSidedMarkovSpace T, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : OneSidedMarkovSpace T → ℝ, IsOneSidedHolder ρ φ ∧ ∀ x, |g x - φ x| < ε := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨k, hk⟩ := uniformContinuous_oneSided g hε
  let coeff : (Fin k → ι) → ℝ := fun w ↦
    if hw : (oneSidedCylinder T w).Nonempty then g hw.some else 0
  let φ : OneSidedMarkovSpace T → ℝ := fun x ↦
    ∑ w : Fin k → ι, coeff w * (oneSidedCylinder T w).indicator (fun _ ↦ 1) x
  have hhol : IsOneSidedHolder ρ φ := by
    suffices ∀ s : Finset (Fin k → ι),
        IsOneSidedHolder ρ (fun x ↦
          ∑ w ∈ s, coeff w * (oneSidedCylinder T w).indicator (fun _ ↦ 1) x) from
      this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using isOneSidedHolder_const (T := T) hρ0 (0 : ℝ)
    | insert w s hw ih =>
      have hterm : IsOneSidedHolder ρ
          (fun x ↦ coeff w * (oneSidedCylinder T w).indicator (fun _ ↦ 1) x) :=
        (isOneSidedHolder_indicator_cylinder hρ0 w).smul (coeff w)
      have heq : (fun x ↦ ∑ u ∈ insert w s,
            coeff u * (oneSidedCylinder T u).indicator (fun _ ↦ 1) x) =
          (fun x ↦ coeff w * (oneSidedCylinder T w).indicator (fun _ ↦ 1) x) +
            (fun x ↦ ∑ u ∈ s, coeff u * (oneSidedCylinder T u).indicator (fun _ ↦ 1) x) :=
        funext fun x ↦ Finset.sum_insert hw
      rw [heq]
      exact hterm.add ih
  refine ⟨φ, hhol, fun x ↦ ?_⟩
  let w₀ : Fin k → ι := fun j ↦ x.val j.val
  have hx_mem : x ∈ oneSidedCylinder T w₀ := fun _ ↦ rfl
  have hφx : φ x = coeff w₀ := by
    dsimp only [φ]
    rw [Finset.sum_eq_single w₀]
    · simp [hx_mem]
    · intro w _ hne
      have hx_not : x ∉ oneSidedCylinder T w := fun hx ↦ hne (funext fun j ↦ (hx j).symm)
      simp [hx_not]
    · intro h; exact absurd (Finset.mem_univ w₀) h
  have hne : (oneSidedCylinder T w₀).Nonempty := ⟨x, hx_mem⟩
  rw [hφx, show coeff w₀ = g hne.some by dsimp only [coeff]; rw [dite_eq_left hne]]
  exact hk x hne.some fun j hj ↦ (hne.some_mem ⟨j, hj⟩).symm

private lemma isFiniteMeasure_finset_sum {α β : Type*} [MeasurableSpace α]
    (μ : β → Measure α) (s : Finset β) (h : ∀ b ∈ s, IsFiniteMeasure (μ b)) :
    IsFiniteMeasure (∑ b ∈ s, μ b) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp⟩
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    have h1 := (h b (Finset.mem_insert_self b s)).measure_univ_lt_top
    have h2 := (ih fun c hc ↦ h c (Finset.mem_insert_of_mem hc)).measure_univ_lt_top
    exact ⟨by rw [add_apply]; exact ENNReal.add_lt_top.mpr ⟨h1, h2⟩⟩

private lemma integral_finset_sum_eq {X β : Type*} [MeasurableSpace X] (μ : Measure X)
    (s : Finset β) (f : β → X → ℝ) (hf : ∀ b ∈ s, Integrable (f b) μ) :
    ∫ x, ∑ b ∈ s, f b x ∂μ = ∑ b ∈ s, ∫ x, f b x ∂μ := by
  classical
  suffices h : Integrable (fun x ↦ ∑ b ∈ s, f b x) μ ∧
      ∫ x, ∑ b ∈ s, f b x ∂μ = ∑ b ∈ s, ∫ x, f b x ∂μ from h.2
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert b s hb ih =>
    have hb_int : Integrable (f b) μ := hf b (Finset.mem_insert_self b s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)
    simp_rw [Finset.sum_insert hb]
    exact ⟨hb_int.add hs_int, (integral_add hb_int hs_int).trans (by rw [hs_eq])⟩

private lemma isOneSidedHolder_sftBranchTransferOp_iterate {ι : Type*} [Fintype ι]
    {T : ι → ι → Prop} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ψ : OneSidedMarkovSpace T → ℝ}
    (hψ : IsOneSidedHolder ρ ψ) {g : OneSidedMarkovSpace T → ℝ} (hg : IsOneSidedHolder ρ g)
    (n : ℕ) :
    IsOneSidedHolder ρ ((sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)))^[n] g) := by
  induction n with
  | zero => exact hg
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (isOneSidedHolder_sftBranchTransferOp hρ0 hρ1 hψ ih).1

/-! ### Construction of Eigenmeasure, Gibbs Measure, and Two-Sided Natural Extension -/

/-- Under standard Lean axioms, existence of the full Ruelle–Perron–Frobenius equilibrium data
`(lam, h, m, ν, νHat)`
for a primitive topological Markov shift and one-sided $\rho$-Hölder potential, formulated for the
branch transfer operator `Dynamics.sftBranchTransferOp`. -/
theorem ruelle_perronFrobenius_branch_exists.{u}
    {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ψ : OneSidedMarkovSpace T → ℝ}
    (hψ : IsOneSidedHolder ρ ψ) :
    ∃ (lam : ℝ) (h : OneSidedMarkovSpace T → ℝ)
      (m ν : Measure (OneSidedMarkovSpace T)) (νHat : Measure (TwoSidedMarkovSpace T)),
      0 < lam ∧ IsOneSidedHolder ρ h ∧ (∀ x, 0 < h x) ∧
        IsProbabilityMeasure m ∧ (∫ x, h x ∂m = 1) ∧
        (∀ x, sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)) h x = lam * h x) ∧
        (∀ f : OneSidedMarkovSpace T → ℝ, Measurable f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
          ∫ x, sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)) f x ∂m = lam * ∫ x, f x ∂m) ∧
        (∃ C ≥ 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
          ∀ g : OneSidedMarkovSpace T → ℝ, IsOneSidedHolder ρ g →
            ∀ n : ℕ, oneSidedHolderNorm ρ
              (fun x ↦ lam⁻¹ ^ n *
                (sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)))^[n] g x -
                (∫ y, g y ∂m) * h x) ≤ C * θ ^ n * oneSidedHolderNorm ρ g) ∧
        ν = m.withDensity (fun x ↦ ENNReal.ofReal (h x)) ∧
        IsProbabilityMeasure νHat ∧
        MeasurePreserving ⇑(twoSidedMarkovShift T) νHat νHat ∧
        Measure.map (twoSidedToOneSided T) νHat = ν := by
  let L := sftBranchTransferOp T (fun y ↦ Real.exp (ψ y))
  have hL_nonneg : ∀ y, 0 ≤ Real.exp (ψ y) := fun y ↦ (Real.exp_pos (ψ y)).le
  obtain ⟨lam, hRaw, K₀, C, θ, hlam_pos, hK₀, hhRaw_bounds, hhRaw_hol, hLhRaw, hC_nn, hθ,
    hgap_raw⟩ := exists_ruelle_eigenfunction_and_spectral_gap hprim hρ0 hρ1 hψ
  obtain ⟨x₀, _⟩ := exists_oneSided_val_zero hprim.isIrreducible (Classical.arbitrary ι)
  have hhRaw_pos : ∀ x, 0 < hRaw x := fun x ↦ (Real.exp_pos (-K₀)).trans_le (hhRaw_bounds x).1
  have hLhRaw_iter : ∀ n x, L^[n] hRaw x = lam ^ n * hRaw x := fun n ↦ by
    induction n with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply',
        show L^[k] hRaw = (lam ^ k) • hRaw from funext ih]
      dsimp only [L]
      rw [sftBranchTransferOp_smul, hLhRaw x, pow_succ]
      ring
  -- Normalized functional sequence `seq u n = λ⁻ⁿ (Lⁿ u)(x₀) / hRaw(x₀)`
  let seq : (OneSidedMarkovSpace T → ℝ) → ℕ → ℝ :=
    fun u n ↦ lam⁻¹ ^ n * L^[n] u x₀ / hRaw x₀
  have hseq_add : ∀ u v n, seq (u + v) n = seq u n + seq v n := fun u v n ↦ by
    simp only [seq, L, sftBranchTransferOp_iterate_add]; ring
  have hseq_sub : ∀ u v n, seq (u - v) n = seq u n - seq v n := fun u v n ↦ by
    simp only [seq, L, sftBranchTransferOp_iterate_sub]; ring
  have hseq_smul : ∀ (a : ℝ) u n, seq (a • u) n = a * seq u n := fun a u n ↦ by
    simp only [seq, L, sftBranchTransferOp_iterate_smul]; ring
  have hseq_mono : ∀ {u v : OneSidedMarkovSpace T → ℝ},
      (∀ x, u x ≤ v x) → ∀ n, seq u n ≤ seq v n := fun huv n ↦ by
    dsimp only [seq, L]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sftBranchTransferOp_iterate_mono hL_nonneg huv n x₀)
        (pow_nonneg (inv_pos.mpr hlam_pos).le n)) (hhRaw_pos x₀).le
  have hseq_hRaw : ∀ n, seq hRaw n = 1 := fun n ↦ by
    dsimp only [seq]
    rw [hLhRaw_iter n x₀, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hlam_pos.ne', one_pow, one_mul,
      div_self (hhRaw_pos x₀).ne']
  have hseq_abs_le : ∀ {u : OneSidedMarkovSpace T → ℝ} {M : ℝ}, 0 ≤ M → (∀ x, |u x| ≤ M) →
      ∀ n, |seq u n| ≤ M * Real.exp K₀ := fun {u M} hM hu n ↦ by
    have h1 : ∀ x, 1 ≤ Real.exp K₀ * hRaw x := fun x ↦ by
      have h := mul_le_mul_of_nonneg_left (hhRaw_bounds x).1 (Real.exp_pos K₀).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    have hlo : ∀ x, ((-(M * Real.exp K₀)) • hRaw) x ≤ u x := fun x ↦ by
      have hMx : -M ≤ u x := (abs_le.mp (hu x)).1
      have hle : M ≤ M * Real.exp K₀ * hRaw x := by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left (h1 x) hM
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith
    have hhi : ∀ x, u x ≤ ((M * Real.exp K₀) • hRaw) x := fun x ↦ by
      have hMx : u x ≤ M := (abs_le.mp (hu x)).2
      have hle : M ≤ M * Real.exp K₀ * hRaw x := by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left (h1 x) hM
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h := hseq_mono hlo n
      rwa [hseq_smul, hseq_hRaw, mul_one] at h
    · have h := hseq_mono hhi n
      rwa [hseq_smul, hseq_hRaw, mul_one] at h
  have hseq_holder_tendsto : ∀ {φ : OneSidedMarkovSpace T → ℝ}, IsOneSidedHolder ρ φ →
      ∃ c : ℝ, Tendsto (seq φ) atTop (𝓝 c) ∧
        ∀ n, oneSidedHolderNorm ρ (fun x ↦ lam⁻¹ ^ n * L^[n] φ x - c * hRaw x) ≤
          C * θ ^ n * oneSidedHolderNorm ρ φ := fun {φ} hφ ↦ by
    obtain ⟨c, hc⟩ := hgap_raw φ hφ
    refine ⟨c, ?_, hc⟩
    have hbound : ∀ n, |seq φ n - c| ≤
        (C * oneSidedHolderNorm ρ φ / hRaw x₀) * θ ^ n := fun n ↦ by
      let diff : OneSidedMarkovSpace T → ℝ := fun x ↦ lam⁻¹ ^ n * L^[n] φ x - c * hRaw x
      have hdiff_hol : IsOneSidedHolder ρ diff :=
        ((isOneSidedHolder_sftBranchTransferOp_iterate hρ0 hρ1 hψ hφ n).smul _).sub
          (hhRaw_hol.smul _)
      have hdiff_x₀ : |diff x₀| ≤ C * θ ^ n * oneSidedHolderNorm ρ φ := by
        have h1 : |diff x₀| ≤ oneSidedSupNorm diff := abs_apply_le_oneSidedSupNorm hdiff_hol x₀
        have h2 : oneSidedSupNorm diff ≤ oneSidedHolderNorm ρ diff := by
          rw [oneSidedHolderNorm_def]
          exact le_add_of_nonneg_right (oneSidedHolderSeminorm_nonneg hρ0 diff)
        exact h1.trans (h2.trans (hc n))
      have heq : seq φ n - c = diff x₀ / hRaw x₀ := by
        dsimp only [seq, diff]
        rw [sub_div, mul_div_cancel_right₀ _ (hhRaw_pos x₀).ne']
      rw [heq, abs_div, abs_of_pos (hhRaw_pos x₀)]
      calc |diff x₀| / hRaw x₀
          ≤ (C * θ ^ n * oneSidedHolderNorm ρ φ) / hRaw x₀ :=
            div_le_div_of_nonneg_right hdiff_x₀ (hhRaw_pos x₀).le
        _ = (C * oneSidedHolderNorm ρ φ / hRaw x₀) * θ ^ n := by ring
    have hzero : Tendsto (fun n ↦ (C * oneSidedHolderNorm ρ φ / hRaw x₀) * θ ^ n)
        atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2).const_mul
        (C * oneSidedHolderNorm ρ φ / hRaw x₀)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by simpa [Real.norm_eq_abs] using hbound n)
        hzero
  -- Cauchy convergence on all of `C(OneSidedMarkovSpace T, ℝ)`
  have hseq_cauchy : ∀ g : C(OneSidedMarkovSpace T, ℝ), CauchySeq (seq g) := fun g ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hδ : 0 < ε / (3 * Real.exp K₀) := by positivity
    obtain ⟨φ, hφ_hol, hφ_close⟩ := exists_isOneSidedHolder_approx hρ0 g hδ
    obtain ⟨c, hc_lim, _⟩ := hseq_holder_tendsto hφ_hol
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc_lim.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdiff_bd : ∀ k, |seq g k - seq φ k| ≤ ε / 3 := fun k ↦ by
      rw [← hseq_sub]
      have h1 := hseq_abs_le (u := ⇑g - φ) hδ.le (fun x ↦ (hφ_close x).le) k
      have h2 : ε / (3 * Real.exp K₀) * Real.exp K₀ = ε / 3 := by
        rw [div_mul_eq_mul_div, mul_comm 3, ← div_div, mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
      linarith
    have hmn : |seq φ m - seq φ n| < ε / 3 := by
      simpa [Real.dist_eq] using hN m hm n hn
    rw [Real.dist_eq]
    calc |seq g m - seq g n|
        = |(seq g m - seq φ m) + ((seq φ m - seq φ n) + (seq φ n - seq g n))| := by ring_nf
      _ ≤ |seq g m - seq φ m| + |(seq φ m - seq φ n) + (seq φ n - seq g n)| := abs_add_le _ _
      _ ≤ |seq g m - seq φ m| + (|seq φ m - seq φ n| + |seq φ n - seq g n|) :=
          add_le_add le_rfl (abs_add_le _ _)
      _ = |seq g m - seq φ m| + |seq φ m - seq φ n| + |seq g n - seq φ n| := by
          rw [abs_sub_comm (seq φ n) (seq g n)]; ring
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith [hdiff_bd m, hdiff_bd n]
      _ = ε := by ring
  let Λfun : C(OneSidedMarkovSpace T, ℝ) → ℝ := fun g ↦ limUnder atTop (seq g)
  have hΛ_tendsto : ∀ g : C(OneSidedMarkovSpace T, ℝ), Tendsto (seq g) atTop (𝓝 (Λfun g)) :=
    fun g ↦ tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hseq_cauchy g))
  let Λ : C(OneSidedMarkovSpace T, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := Λfun
      map_add' := fun g₁ g₂ ↦ by
        have h1 := (hΛ_tendsto g₁).add (hΛ_tendsto g₂)
        have heq : (fun n ↦ seq g₁ n + seq g₂ n) = seq (g₁ + g₂ : C(OneSidedMarkovSpace T, ℝ)) :=
          funext fun n ↦ (hseq_add g₁ g₂ n).symm
        rw [heq] at h1
        exact tendsto_nhds_unique (hΛ_tendsto (g₁ + g₂)) h1
      map_smul' := fun a g ↦ by
        have h1 := (hΛ_tendsto g).const_mul a
        have heq : (fun n ↦ a * seq g n) = seq (a • g : C(OneSidedMarkovSpace T, ℝ)) :=
          funext fun n ↦ (hseq_smul a g n).symm
        rw [heq] at h1
        simpa using tendsto_nhds_unique (hΛ_tendsto (a • g)) h1 }
  have hΛ_nonneg : ∀ g : C(OneSidedMarkovSpace T, ℝ), 0 ≤ g → 0 ≤ Λ g := fun g hg ↦ by
    refine ge_of_tendsto (hΛ_tendsto g) (Eventually.of_forall fun n ↦ ?_)
    have h0 : seq 0 n = 0 := by simp [seq, L, sftBranchTransferOp_iterate_zero]
    exact h0 ▸ hseq_mono (fun x ↦ hg x) n
  let hRawC : C(OneSidedMarkovSpace T, ℝ) := ⟨hRaw, hhRaw_hol.continuous hρ1⟩
  have hΛ_hRaw : Λ hRawC = 1 := by
    refine tendsto_nhds_unique (hΛ_tendsto hRawC) ?_
    rw [show seq hRawC = fun _ ↦ (1 : ℝ) from funext hseq_hRaw]
    exact tendsto_const_nhds
  have hΛ_one_pos : 0 < Λ 1 := by
    have hle : ∀ x, (Real.exp (-K₀) • hRaw) x ≤ (1 : C(OneSidedMarkovSpace T, ℝ)) x := fun x ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, one_apply]
      have h := mul_le_mul_of_nonneg_left (hhRaw_bounds x).2 (Real.exp_pos (-K₀)).le
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    have hge : Real.exp (-K₀) ≤ Λ 1 := by
      refine ge_of_tendsto (hΛ_tendsto 1) (Eventually.of_forall fun n ↦ ?_)
      have h := hseq_mono hle n
      rwa [hseq_smul, hseq_hRaw, mul_one] at h
    exact (Real.exp_pos (-K₀)).trans_le hge
  -- Riesz–Markov–Kakutani yields the eigenmeasure `m`
  obtain ⟨m, hm_prob, _, hm_int⟩ := LinearMap.exists_isProbabilityMeasure_integral_eq_div Λ
    hΛ_one_pos hΛ_nonneg
  have : IsProbabilityMeasure m := hm_prob
  -- Normalized positive eigenfunction `h = (Λ 1) · hRaw`
  let h : OneSidedMarkovSpace T → ℝ := fun x ↦ Λ 1 * hRaw x
  have hh_hol : IsOneSidedHolder ρ h := hhRaw_hol.smul (Λ 1)
  have hh_pos : ∀ x, 0 < h x := fun x ↦ mul_pos hΛ_one_pos (hhRaw_pos x)
  have hLh : ∀ x, L h x = lam * h x := fun x ↦ by
    change L (Λ 1 • hRaw) x = lam * (Λ 1 * hRaw x)
    dsimp only [L]
    rw [sftBranchTransferOp_smul, hLhRaw x]; ring
  have hm_int_h : ∫ x, h x ∂m = 1 := by
    have h1 : ∫ x, h x ∂m = Λ 1 * ∫ x, hRawC x ∂m := integral_const_mul (Λ 1) hRaw
    rw [h1, hm_int hRawC, hΛ_hRaw, mul_div_cancel₀ _ hΛ_one_pos.ne']
  -- Eigenmeasure identity on continuous functions
  have hm_eig_cont : ∀ g : C(OneSidedMarkovSpace T, ℝ),
      ∫ x, L g x ∂m = lam * ∫ x, g x ∂m := fun g ↦ by
    let LgC : C(OneSidedMarkovSpace T, ℝ) :=
      ⟨L g, continuous_sftBranchTransferOp (Real.continuous_exp.comp (hψ.continuous hρ1))
        g.continuous⟩
    have hstep : ∀ n, seq LgC n = lam * seq g (n + 1) := fun n ↦ by
      dsimp only [seq, LgC, ContinuousMap.coe_mk]
      rw [← Function.iterate_succ_apply L n g, pow_succ]
      have hne : lam ≠ 0 := hlam_pos.ne'
      field_simp [hne]
    have hΛ_Lg : Λ LgC = lam * Λ g := by
      have hrhs : Tendsto (fun n ↦ lam * seq g (n + 1)) atTop (𝓝 (lam * Λ g)) :=
        ((hΛ_tendsto g).comp (tendsto_add_atTop_nat 1)).const_mul lam
      exact tendsto_nhds_unique (hΛ_tendsto LgC) (by simpa only [← hstep] using hrhs)
    change ∫ x, LgC x ∂m = lam * ∫ x, g x ∂m
    rw [hm_int LgC, hm_int g, hΛ_Lg, mul_div_assoc]
  -- Upgrade eigenmeasure identity from continuous functions to all bounded measurable functions
  have hm_eig : ∀ f : OneSidedMarkovSpace T → ℝ, Measurable f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
      ∫ x, L f x ∂m = lam * ∫ x, f x ∂m := by
    let μa : ι → Measure (OneSidedMarkovSpace T) := fun a ↦
      ((m.restrict (oneSidedBranchDomain T a)).withDensity
        (fun x ↦ ENNReal.ofReal (Real.exp (ψ (oneSidedInverseBranch T a x))))).map
          (oneSidedInverseBranch T a)
    have hμa_fin : ∀ a : ι, IsFiniteMeasure (μa a) := fun a ↦ by
      have hw_fin : IsFiniteMeasure ((m.restrict (oneSidedBranchDomain T a)).withDensity
          (fun x ↦ ENNReal.ofReal (Real.exp (ψ (oneSidedInverseBranch T a x))))) := ⟨by
        rw [withDensity_apply _ .univ]
        calc ∫⁻ x in Set.univ,
              ENNReal.ofReal (Real.exp (ψ (oneSidedInverseBranch T a x))) ∂
                (m.restrict (oneSidedBranchDomain T a))
            ≤ ∫⁻ _ in Set.univ, ENNReal.ofReal (Real.exp (oneSidedSupNorm ψ)) ∂
                (m.restrict (oneSidedBranchDomain T a)) :=
              lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
                (Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_apply_le_oneSidedSupNorm hψ _)))
          _ = ENNReal.ofReal (Real.exp (oneSidedSupNorm ψ)) *
                (m.restrict (oneSidedBranchDomain T a)) Set.univ := by simp
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
      exact ⟨by
        rw [Measure.map_apply (measurable_oneSidedInverseBranch T a) .univ, Set.preimage_univ]
        exact hw_fin.measure_univ_lt_top⟩
    let μ₁ : Measure (OneSidedMarkovSpace T) := ∑ a : ι, μa a
    have hμ₁_fin : IsFiniteMeasure μ₁ :=
      isFiniteMeasure_finset_sum μa Finset.univ fun a _ ↦ hμa_fin a
    let μ₂ : Measure (OneSidedMarkovSpace T) := ENNReal.ofReal lam • m
    have hμ₂_fin : IsFiniteMeasure μ₂ := ⟨by
      simp only [μ₂, smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    have hμ₁_int : ∀ f : OneSidedMarkovSpace T → ℝ, Measurable f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
        ∫ y, f y ∂μ₁ = ∫ x, L f x ∂m := fun f hf ⟨B, hB⟩ ↦ by
      have hterm_int : ∀ a : ι, Integrable f (μa a) := fun a ↦ by
        have := hμa_fin a
        exact integrable_of_abs_le_bound (μa a) hf hB
      have hμa_eq : ∀ a : ι, ∫ y, f y ∂(μa a) =
          ∫ x, branchWeight T (fun y ↦ Real.exp (ψ y)) a x *
            f (oneSidedInverseBranch T a x) ∂m := fun a ↦ by
        have hw_meas : Measurable
            (fun x ↦ ENNReal.ofReal (Real.exp (ψ (oneSidedInverseBranch T a x)))) :=
          ((hψ.measurable hρ1).comp (measurable_oneSidedInverseBranch T a)).exp.ennreal_ofReal
        rw [integral_map (measurable_oneSidedInverseBranch T a).aemeasurable
          hf.aestronglyMeasurable,
          integral_withDensity_eq_integral_toReal_smul hw_meas
            (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        simp_rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
        rw [← integral_indicator (measurableSet_oneSidedBranchDomain T a)]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        by_cases hx : x ∈ oneSidedBranchDomain T a
        · rw [Set.indicator_of_mem hx, branchWeight_of_mem hx]
        · rw [Set.indicator_of_notMem hx, branchWeight_of_notMem hx, zero_mul]
      have hsummand_int : ∀ a : ι,
          Integrable (fun x ↦ branchWeight T (fun y ↦ Real.exp (ψ y)) a x *
            f (oneSidedInverseBranch T a x)) m := fun a ↦ by
        refine integrable_of_abs_le_bound m
          ((measurable_branchWeight (hψ.measurable hρ1).exp a).mul
            (hf.comp (measurable_oneSidedInverseBranch T a)))
          (M := Real.exp (oneSidedSupNorm ψ) * max B 0) fun x ↦ ?_
        by_cases hx : x ∈ oneSidedBranchDomain T a
        · rw [branchWeight_of_mem hx, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul
            (Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_apply_le_oneSidedSupNorm hψ _)))
            ((hB _).trans (le_max_left B 0)) (abs_nonneg _) (Real.exp_pos _).le
        · rw [branchWeight_of_notMem hx, zero_mul, abs_zero]
          exact mul_nonneg (Real.exp_pos _).le (le_max_right B 0)
      calc ∫ y, f y ∂μ₁
          = ∑ a : ι, ∫ y, f y ∂(μa a) :=
            integral_finsetSum_measure fun a _ ↦ hterm_int a
        _ = ∑ a : ι, ∫ x, branchWeight T (fun y ↦ Real.exp (ψ y)) a x *
              f (oneSidedInverseBranch T a x) ∂m := Finset.sum_congr rfl fun a _ ↦ hμa_eq a
        _ = ∫ x, ∑ a : ι, branchWeight T (fun y ↦ Real.exp (ψ y)) a x *
              f (oneSidedInverseBranch T a x) ∂m :=
            (integral_finset_sum_eq m Finset.univ _ fun a _ ↦ hsummand_int a).symm
        _ = ∫ x, L f x ∂m := rfl
    have hμ₂_int : ∀ f : OneSidedMarkovSpace T → ℝ, ∫ y, f y ∂μ₂ = lam * ∫ y, f y ∂m := fun f ↦ by
      simp [μ₂, integral_smul_measure, ENNReal.toReal_ofReal hlam_pos.le]
    have hμ_clopen : ∀ s : Set (OneSidedMarkovSpace T), IsClopen s → MeasurableSet s →
        μ₁ s = μ₂ s := fun s hs hsm ↦ by
      let fC : C(OneSidedMarkovSpace T, ℝ) :=
        ⟨s.indicator (fun _ ↦ 1), continuous_indicator_of_isClopen hs⟩
      have hf_bd : ∃ B : ℝ, ∀ x, |fC x| ≤ B := ⟨1, fun x ↦ by
        by_cases hx : x ∈ s <;> simp [fC, hx]⟩
      have h1 : (μ₁ s).toReal = ∫ y, fC y ∂μ₁ := by
        change (μ₁ s).toReal = ∫ y, s.indicator (fun _ ↦ (1 : ℝ)) y ∂μ₁
        rw [integral_indicator hsm, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
      have h2 : (μ₂ s).toReal = ∫ y, fC y ∂μ₂ := by
        change (μ₂ s).toReal = ∫ y, s.indicator (fun _ ↦ (1 : ℝ)) y ∂μ₂
        rw [integral_indicator hsm, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
      have htoReal : (μ₁ s).toReal = (μ₂ s).toReal := by
        rw [h1, h2, hμ₁_int fC fC.continuous.measurable hf_bd, hμ₂_int fC, hm_eig_cont fC]
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁ s) (measure_ne_top μ₂ s)).mp htoReal
    have hμ_eq : μ₁ = μ₂ := by
      have := hμ₁_fin
      refine ext_of_generate_finite _ generateFrom_oneSidedCylinders
        (isPiSystem_oneSidedCylinders T) (fun s hs ↦ ?_)
        (hμ_clopen Set.univ isClopen_univ .univ)
      rcases hs with ⟨n, w, rfl⟩
      exact hμ_clopen _ (isClopen_oneSidedCylinder T w) (measurableSet_oneSidedCylinder T w)
    intro f hf hB
    rw [← hμ₁_int f hf hB, hμ_eq, hμ₂_int f]
  -- Spectral gap with exact scalar `∫ y, g y ∂m`
  have hspectral_gap : ∀ g : OneSidedMarkovSpace T → ℝ, IsOneSidedHolder ρ g →
      ∀ n : ℕ, oneSidedHolderNorm ρ
        (fun x ↦ lam⁻¹ ^ n * L^[n] g x - (∫ y, g y ∂m) * h x) ≤
          C * θ ^ n * oneSidedHolderNorm ρ g := fun g hg n ↦ by
    obtain ⟨c, hc_lim, hc_gap⟩ := hseq_holder_tendsto hg
    let gC : C(OneSidedMarkovSpace T, ℝ) := ⟨g, hg.continuous hρ1⟩
    have hc_eq : c = Λ gC := tendsto_nhds_unique hc_lim (hΛ_tendsto gC)
    have hcoeff : ∀ x, (∫ y, g y ∂m) * h x = c * hRaw x := fun x ↦ by
      change (∫ y, gC y ∂m) * (Λ 1 * hRaw x) = c * hRaw x
      rw [hm_int gC, hc_eq]
      field_simp [hΛ_one_pos.ne']
    simpa only [hcoeff] using hc_gap n
  -- One-sided Gibbs measure `ν = h · m` and shift invariance
  let ν : Measure (OneSidedMarkovSpace T) := m.withDensity (fun x ↦ ENNReal.ofReal (h x))
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    dsimp only [ν]
    rw [withDensity_apply _ .univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hh_hol.integrable hρ1 m)
        (.of_forall fun x ↦ (hh_pos x).le), hm_int_h, ENNReal.ofReal_one]⟩
  have : IsProbabilityMeasure ν := hν_prob
  let σ₁ := oneSidedMarkovShift T
  have hν_mp : MeasurePreserving σ₁ ν ν := by
    have hshift_int : ∀ φ : OneSidedMarkovSpace T → ℝ, Measurable φ → (∃ B : ℝ, ∀ x, |φ x| ≤ B) →
        ∫ y, h y * φ (σ₁ y) ∂m = ∫ x, h x * φ x ∂m := fun φ hφ ⟨B, hB⟩ ↦ by
      have hpt : ∀ x, L (fun y ↦ h y * φ (σ₁ y)) x = lam * (h x * φ x) := fun x ↦ by
        rw [show lam * (h x * φ x) = (lam * h x) * φ x by ring, ← hLh x]
        dsimp only [L]
        rw [sftBranchTransferOp_def, sftBranchTransferOp_def, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases hx : x ∈ oneSidedBranchDomain T a
        · rw [show σ₁ (oneSidedInverseBranch T a x) = x from
            oneSidedMarkovShift_oneSidedInverseBranch hx]
          ring
        · rw [branchWeight_of_notMem hx, zero_mul, zero_mul, zero_mul]
      have hhf_meas : Measurable (fun y ↦ h y * φ (σ₁ y)) :=
        (hh_hol.measurable hρ1).mul (hφ.comp (measurable_oneSidedMarkovShift T))
      have hhf_bd : ∃ M : ℝ, ∀ y, |h y * φ (σ₁ y)| ≤ M :=
        ⟨oneSidedSupNorm h * max B 0, fun y ↦ by
          rw [abs_mul]
          exact mul_le_mul (abs_apply_le_oneSidedSupNorm hh_hol y)
            ((hB _).trans (le_max_left B 0)) (abs_nonneg _) (oneSidedSupNorm_nonneg h)⟩
      have heq := hm_eig _ hhf_meas hhf_bd
      simp_rw [hpt] at heq
      rw [integral_const_mul] at heq
      exact mul_left_cancel₀ hlam_pos.ne' heq.symm
    have hν_toReal : ∀ s : Set (OneSidedMarkovSpace T), MeasurableSet s →
        (ν s).toReal = ∫ x, h x * s.indicator (fun _ ↦ 1) x ∂m := fun s hs ↦ by
      have h1 : (ν s).toReal = ∫ x, s.indicator (fun _ ↦ (1 : ℝ)) x ∂ν := by
        rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
      rw [h1, integral_withDensity_eq_integral_toReal_smul
        (hh_hol.measurable hρ1).ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      simp_rw [ENNReal.toReal_ofReal (hh_pos _).le, smul_eq_mul]
    refine ⟨measurable_oneSidedMarkovShift T, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply (measurable_oneSidedMarkovShift T) hs]
    have hpre_meas : MeasurableSet (σ₁ ⁻¹' s) := (measurable_oneSidedMarkovShift T) hs
    have hind : ∀ y, (σ₁ ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) y =
        s.indicator (fun _ ↦ (1 : ℝ)) (σ₁ y) := fun y ↦ by
      by_cases hy : σ₁ y ∈ s <;> simp [hy]
    have htoReal : (ν (σ₁ ⁻¹' s)).toReal = (ν s).toReal := by
      rw [hν_toReal (σ₁ ⁻¹' s) hpre_meas, hν_toReal s hs]
      simp_rw [hind]
      exact hshift_int (s.indicator (fun _ ↦ 1)) (measurable_const.indicator hs)
        ⟨1, fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]⟩
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν _) (measure_ne_top ν _)).mp htoReal
  have hν_mp_iter : ∀ n : ℕ, MeasurePreserving (σ₁^[n]) ν ν := fun n ↦ hν_mp.iterate n
  -- Two-sided natural extension `νHat` via Sinai's left-extension section
  let e := sinaiExtendLeft hprim.isIrreducible
  let σ := twoSidedMarkovShift T
  let I : ℕ → C(TwoSidedMarkovSpace T, ℝ) → ℝ := fun n F ↦ ∫ x, F ((⇑σ)^[n] (e x)) ∂ν
  have hI_cont : ∀ (n : ℕ) (F : C(TwoSidedMarkovSpace T, ℝ)),
      Continuous (fun x ↦ F ((⇑σ)^[n] (e x))) := fun n F ↦
    F.continuous.comp ((σ.continuous.iterate n).comp (continuous_sinaiExtendLeft _))
  have hI_int : ∀ (n : ℕ) (F : C(TwoSidedMarkovSpace T, ℝ)),
      Integrable (fun x ↦ F ((⇑σ)^[n] (e x))) ν := fun n F ↦
    integrable_of_continuous ν ⟨_, hI_cont n F⟩
  have hcoord : ∀ (n d : ℕ) (x : OneSidedMarkovSpace T),
      TwoSidedAgreesUpTo n ((⇑σ)^[n] (e (σ₁^[d] x))) ((⇑σ)^[n + d] (e x)) := fun n d x k hk ↦ by
    rw [twoSidedMarkovShift_iterate_coe_apply, twoSidedMarkovShift_iterate_coe_apply]
    have hnn : 0 ≤ k + (n : ℤ) := by
      have := (abs_le.mp hk).1
      omega
    let j : ℕ := (k + (n : ℤ)).toNat
    have hj : (j : ℤ) = k + (n : ℤ) := Int.toNat_of_nonneg hnn
    have hjd : ((j + d : ℕ) : ℤ) = k + ((n + d : ℕ) : ℤ) := by push_cast; omega
    rw [← hj, ← hjd, sinaiExtendLeft_val_natCast, sinaiExtendLeft_val_natCast,
      oneSidedMarkovShift_iterate_val_apply]
  have hI_cauchy : ∀ F : C(TwoSidedMarkovSpace T, ℝ), CauchySeq (fun n ↦ I n F) := fun F ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := uniformContinuous_twoSided F (half_pos hε)
    have hpair : ∀ {n m : ℕ}, N ≤ n → n ≤ m → |I n F - I m F| ≤ ε / 2 := fun {n m} hn hnm ↦ by
      let d := m - n
      have hm_eq : n + d = m := Nat.add_sub_of_le hnm
      have hIn : I n F = ∫ x, F ((⇑σ)^[n] (e (σ₁^[d] x))) ∂ν := by
        dsimp only [I]
        conv_lhs => rw [← (hν_mp_iter d).map_eq]
        exact integral_map ((measurable_oneSidedMarkovShift T).iterate d).aemeasurable
          (hI_cont n F).measurable.aestronglyMeasurable
      have hcomp_int : Integrable (fun x ↦ F ((⇑σ)^[n] (e (σ₁^[d] x)))) ν :=
        integrable_of_continuous ν
          ⟨_, (hI_cont n F).comp ((continuous_oneSidedMarkovShift T).iterate d)⟩
      rw [hIn, show I m F = ∫ x, F ((⇑σ)^[n + d] (e x)) ∂ν by rw [hm_eq],
        ← integral_sub hcomp_int (hI_int (n + d) F)]
      calc |∫ x, (F ((⇑σ)^[n] (e (σ₁^[d] x))) - F ((⇑σ)^[n + d] (e x))) ∂ν|
          = ‖∫ x, (F ((⇑σ)^[n] (e (σ₁^[d] x))) - F ((⇑σ)^[n + d] (e x))) ∂ν‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∫ x, ‖F ((⇑σ)^[n] (e (σ₁^[d] x))) - F ((⇑σ)^[n + d] (e x))‖ ∂ν :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ : OneSidedMarkovSpace T, (ε / 2) ∂ν := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
              (integrable_const _) (.of_forall fun x ↦ ?_)
            dsimp only
            rw [Real.norm_eq_abs]
            exact (hN _ _ fun k hk ↦ hcoord n d x k (hk.trans (by omega))).le
        _ = ε / 2 := by simp
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    rcases le_total m n with hmn | hnm
    · exact (hpair hm hmn).trans_lt (half_lt_self hε)
    · rw [abs_sub_comm]; exact (hpair hn hnm).trans_lt (half_lt_self hε)
  let Jfun : C(TwoSidedMarkovSpace T, ℝ) → ℝ := fun F ↦ limUnder atTop (fun n ↦ I n F)
  have hJ_tendsto : ∀ F : C(TwoSidedMarkovSpace T, ℝ),
      Tendsto (fun n ↦ I n F) atTop (𝓝 (Jfun F)) := fun F ↦
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hI_cauchy F))
  let J : C(TwoSidedMarkovSpace T, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := Jfun
      map_add' := fun F₁ F₂ ↦ by
        have h1 := (hJ_tendsto F₁).add (hJ_tendsto F₂)
        have heq : (fun n ↦ I n F₁ + I n F₂) = fun n ↦ I n (F₁ + F₂) :=
          funext fun n ↦ (integral_add (hI_int n F₁) (hI_int n F₂)).symm
        rw [heq] at h1
        exact tendsto_nhds_unique (hJ_tendsto (F₁ + F₂)) h1
      map_smul' := fun a F ↦ by
        have h1 := (hJ_tendsto F).const_mul a
        have heq : (fun n ↦ a * I n F) = fun n ↦ I n (a • F) :=
          funext fun n ↦ (integral_const_mul a _).symm
        rw [heq] at h1
        simpa using tendsto_nhds_unique (hJ_tendsto (a • F)) h1 }
  have hJ_nonneg : ∀ F : C(TwoSidedMarkovSpace T, ℝ), 0 ≤ F → 0 ≤ J F := fun F hF ↦
    ge_of_tendsto (hJ_tendsto F) (Eventually.of_forall fun n ↦
      integral_nonneg fun x ↦ hF ((⇑σ)^[n] (e x)))
  have hJ_one : J 1 = 1 := by
    have h1 : (fun n ↦ I n 1) = fun _ ↦ (1 : ℝ) := funext fun n ↦ by simp [I]
    exact tendsto_nhds_unique (hJ_tendsto 1) (by rw [h1]; exact tendsto_const_nhds)
  obtain ⟨νHat, hνHat_prob, _, hνHat_int'⟩ :=
    LinearMap.exists_isProbabilityMeasure_integral_eq_div J (by rw [hJ_one]; exact zero_lt_one)
      hJ_nonneg
  have : IsProbabilityMeasure νHat := hνHat_prob
  have hνHat_int : ∀ F : C(TwoSidedMarkovSpace T, ℝ), ∫ ω, F ω ∂νHat = J F := fun F ↦ by
    simpa [hJ_one] using hνHat_int' F
  -- Two-sided shift invariance of `νHat`
  have hνHat_mp : MeasurePreserving ⇑σ νHat νHat := by
    let σC : C(TwoSidedMarkovSpace T, TwoSidedMarkovSpace T) := ⟨⇑σ, σ.continuous⟩
    have hJ_shift : ∀ F : C(TwoSidedMarkovSpace T, ℝ), J (F.comp σC) = J F :=
      fun F ↦ by
        have hstep : (fun n ↦ I n (F.comp σC)) = fun n ↦ I (n + 1) F :=
          funext fun n ↦ by
            dsimp only [I, ContinuousMap.comp_apply, σC, ContinuousMap.coe_mk]
            simp_rw [← Function.iterate_succ_apply' (⇑σ) n (e _)]
        exact tendsto_nhds_unique (hJ_tendsto (F.comp σC))
          (by rw [hstep]; exact (hJ_tendsto F).comp (tendsto_add_atTop_nat 1))
    refine ⟨measurable_twoSidedMarkovShift T, ?_⟩
    have hmap_fin : IsFiniteMeasure (νHat.map ⇑σ) := ⟨by
      rw [Measure.map_apply (measurable_twoSidedMarkovShift T) .univ, Set.preimage_univ]
      exact measure_lt_top νHat _⟩
    refine ext_of_generate_finite _ (generateFrom_twoSidedSymmCylinder T)
      (isPiSystem_twoSidedSymmCylinder T) (fun C hC ↦ ?_) (by
        rw [Measure.map_apply (measurable_twoSidedMarkovShift T) .univ, Set.preimage_univ])
    rcases hC with ⟨N, w, rfl⟩
    let FC : C(TwoSidedMarkovSpace T, ℝ) :=
      ⟨(twoSidedSymmCylinder T N w).indicator (fun _ ↦ 1),
        continuous_indicator_of_isClopen (isClopen_twoSidedSymmCylinder T N w)⟩
    have hCm := measurableSet_twoSidedSymmCylinder T N w
    have h1 : ((νHat.map ⇑σ) (twoSidedSymmCylinder T N w)).toReal =
        ∫ ω, FC ω ∂(νHat.map ⇑σ) := by
      change ((νHat.map ⇑σ) _).toReal = ∫ ω, (twoSidedSymmCylinder T N w).indicator (fun _ ↦ 1) ω
        ∂(νHat.map ⇑σ)
      rw [integral_indicator hCm, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    have h2 : (νHat (twoSidedSymmCylinder T N w)).toReal = ∫ ω, FC ω ∂νHat := by
      change (νHat _).toReal = ∫ ω, (twoSidedSymmCylinder T N w).indicator (fun _ ↦ 1) ω ∂νHat
      rw [integral_indicator hCm, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    have htoReal : ((νHat.map ⇑σ) (twoSidedSymmCylinder T N w)).toReal =
        (νHat (twoSidedSymmCylinder T N w)).toReal := by
      rw [h1, h2, integral_map (measurable_twoSidedMarkovShift T).aemeasurable
        FC.continuous.measurable.aestronglyMeasurable]
      change ∫ ω, (FC.comp σC) ω ∂νHat = ∫ ω, FC ω ∂νHat
      rw [hνHat_int, hνHat_int, hJ_shift]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp htoReal
  -- Marginal projection `Measure.map (twoSidedToOneSided T) νHat = ν`
  have hνHat_map : Measure.map (twoSidedToOneSided T) νHat = ν := by
    let πC : C(TwoSidedMarkovSpace T, OneSidedMarkovSpace T) :=
      ⟨twoSidedToOneSided T, continuous_twoSidedToOneSided T⟩
    have hπ_iter : ∀ (n : ℕ) (x : OneSidedMarkovSpace T),
        twoSidedToOneSided T ((⇑σ)^[n] (e x)) = σ₁^[n] x := fun n x ↦
      Subtype.ext (funext fun k ↦ by
        dsimp only [σ, σ₁, e]
        rw [twoSidedToOneSided_val_apply, twoSidedMarkovShift_iterate_coe_apply,
          oneSidedMarkovShift_iterate_val_apply, ← Nat.cast_add, sinaiExtendLeft_val_natCast])
    have hJ_proj : ∀ f : C(OneSidedMarkovSpace T, ℝ), J (f.comp πC) = ∫ x, f x ∂ν := fun f ↦ by
      have hconst : (fun n ↦ I n (f.comp πC)) = fun _ ↦ ∫ x, f x ∂ν := funext fun n ↦ by
        dsimp only [I, ContinuousMap.comp_apply, πC, ContinuousMap.coe_mk]
        simp_rw [hπ_iter n]
        rw [← integral_map ((measurable_oneSidedMarkovShift T).iterate n).aemeasurable
          f.continuous.measurable.aestronglyMeasurable, (hν_mp_iter n).map_eq]
      exact tendsto_nhds_unique (hJ_tendsto (f.comp πC)) (by rw [hconst]; exact tendsto_const_nhds)
    have hmap_fin : IsFiniteMeasure (νHat.map (twoSidedToOneSided T)) := ⟨by
      rw [Measure.map_apply (measurable_twoSidedToOneSided T) .univ, Set.preimage_univ]
      exact measure_lt_top νHat _⟩
    refine ext_of_generate_finite _ generateFrom_oneSidedCylinders
      (isPiSystem_oneSidedCylinders T) (fun C hC ↦ ?_) (by
        rw [Measure.map_apply (measurable_twoSidedToOneSided T) .univ, Set.preimage_univ,
          measure_univ, measure_univ])
    rcases hC with ⟨n, w, rfl⟩
    let fC : C(OneSidedMarkovSpace T, ℝ) :=
      ⟨(oneSidedCylinder T w).indicator (fun _ ↦ 1),
        continuous_indicator_of_isClopen (isClopen_oneSidedCylinder T w)⟩
    have hCm := measurableSet_oneSidedCylinder T w
    have h1 : ((νHat.map (twoSidedToOneSided T)) (oneSidedCylinder T w)).toReal =
        ∫ x, fC x ∂(νHat.map (twoSidedToOneSided T)) := by
      change ((νHat.map (twoSidedToOneSided T)) _).toReal =
        ∫ x, (oneSidedCylinder T w).indicator (fun _ ↦ 1) x ∂(νHat.map (twoSidedToOneSided T))
      rw [integral_indicator hCm, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    have h2 : (ν (oneSidedCylinder T w)).toReal = ∫ x, fC x ∂ν := by
      change (ν _).toReal = ∫ x, (oneSidedCylinder T w).indicator (fun _ ↦ 1) x ∂ν
      rw [integral_indicator hCm, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    have htoReal : ((νHat.map (twoSidedToOneSided T)) (oneSidedCylinder T w)).toReal =
        (ν (oneSidedCylinder T w)).toReal := by
      rw [h1, h2, integral_map (measurable_twoSidedToOneSided T).aemeasurable
        fC.continuous.measurable.aestronglyMeasurable]
      change ∫ ω, (fC.comp πC) ω ∂νHat = ∫ x, fC x ∂ν
      rw [hνHat_int, hJ_proj]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp htoReal
  exact ⟨lam, h, m, ν, νHat, hlam_pos, hh_hol, hh_pos, hm_prob, hm_int_h, hLh, hm_eig,
    ⟨C, hC_nn, θ, hθ, hspectral_gap⟩, rfl, hνHat_prob, hνHat_mp, hνHat_map⟩

end Dynamics
