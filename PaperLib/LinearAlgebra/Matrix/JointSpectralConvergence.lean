module

public import PaperLib.LinearAlgebra.Matrix.JointSpectralRadius
public import PaperLib.LinearAlgebra.Matrix.StochasticChain.BackwardProd

import Mathlib.Topology.Compactness.Compact

/-!
# Joint Spectral Radius Characterization of Infinite Matrix Product Convergence

For a compact family `S` of finite real square matrices, every infinite backward product
`A_{t-1} * ⋯ * A_0` drawn from `S` converges to `0` if and only if the Rota–Strang joint spectral
radius satisfies `Matrix.jointSpectralRadius S < 1` (Berger–Wang 1992, Theorem 1(B);
Daubechies–Lagarias 1992). Moreover, whenever `jointSpectralRadius S < δ` with `0 < δ`, all
backward products decay uniformly bounded by `C * δ ^ t`.

## Main declarations

* `Matrix.backwardProd_eq_list_ofFn_prod`: expresses `PaperLib.Matrix.backwardProd A n 0` as a
  `List.ofFn` word product.
* `Matrix.norm_backwardProd_le_jointProductOpNormSup`: bounds `‖backwardProd A (t₀ + k) t₀‖` by
  `Matrix.jointProductOpNormSup S k` on bounded matrix sets.
* `Matrix.exists_not_tendsto_backwardProd_zero_of_one_le_jointSpectralRadius`: if `S` is compact
  and `1 ≤ Matrix.jointSpectralRadius S`, there exists a sequence in `S` whose backward products
  do not converge to `0` (via Tychonoff compactness on `ℕ → S` and greedy word chopping).
* `Matrix.exists_backwardProd_norm_le_pow_of_jointSpectralRadius_lt`: uniform exponential bound
  `‖backwardProd A t 0‖ ≤ C * δ ^ t` whenever `S` is bounded and `jointSpectralRadius S < δ`.
* `Matrix.jointSpectralRadius_lt_one_iff_forall_tendsto_backwardProd_zero`: for compact `S`,
  `jointSpectralRadius S < 1` iff every infinite backward product from `S` converges to `0`.

## References

* Ron Ofir, A. Stephen Morse, *On Determining the Convergence Rate of an Infinite Product of
  Stochastic Matrices*, arXiv:2607.03623 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Matrix Topology Matrix.Norms.Operator

namespace Matrix

open PaperLib.Matrix (backwardProd backwardProd_self backwardProd_succ_left backwardProd_shift
  backwardProd_mul_backwardProd)

section WordBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Expresses `PaperLib.Matrix.backwardProd A n 0` as the product of
`List.ofFn (fun r : Fin n ↦ A (n - 1 - r))`. -/
theorem backwardProd_eq_list_ofFn_prod (A : ℕ → Matrix ι ι ℝ) (n : ℕ) :
    backwardProd A n 0 = (List.ofFn (fun r : Fin n ↦ A (n - 1 - r.val))).prod := by
  induction n with
  | zero => simp [backwardProd_self]
  | succ n ih =>
    rw [backwardProd_succ_left (Nat.zero_le n), ih, List.ofFn_succ, List.prod_cons]
    simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ]
    congr 2
    exact List.ofFn_inj.mpr (funext fun r ↦ congrArg A (by omega))

/-- Every positive-length backward product from a bounded set `S` has `L^∞` operator norm at most
`Matrix.jointProductOpNormSup S k`. -/
theorem norm_backwardProd_le_jointProductOpNormSup {S : Set (Matrix ι ι ℝ)}
    (hS : Bornology.IsBounded S) {A : ℕ → Matrix ι ι ℝ} (hA : ∀ t, A t ∈ S)
    (t₀ : ℕ) {k : ℕ} (hk : 0 < k) :
    ‖backwardProd A (t₀ + k) t₀‖ ≤ jointProductOpNormSup S k := by
  have hshift : backwardProd (fun s ↦ A (s + t₀)) k 0 = backwardProd A (t₀ + k) t₀ := by
    rw [backwardProd_shift A t₀ k 0, zero_add, add_comm k t₀]
  rw [← hshift, backwardProd_eq_list_ofFn_prod]
  exact norm_list_prod_le_jointProductOpNormSup hS hk (fun r ↦ hA _)

private lemma norm_one_matrix_le_one : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    have h0 : (1 : Matrix ι ι ℝ) = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]
    exact zero_le_one
  | inr _ => exact le_of_eq norm_one

private lemma norm_backwardProd_le_pow_of_norm_le {A : ℕ → Matrix ι ι ℝ} {M : ℝ}
    (hM : 1 ≤ M) (hA : ∀ t, ‖A t‖ ≤ M) (t₀ d : ℕ) :
    ‖backwardProd A (t₀ + d) t₀‖ ≤ M ^ d := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  induction d with
  | zero =>
    simp only [add_zero, backwardProd_self, pow_zero]
    exact norm_one_matrix_le_one
  | succ d ih =>
    rw [← add_assoc, backwardProd_succ_left (Nat.le_add_right t₀ d), pow_succ']
    exact (norm_mul_le _ _).trans
      (mul_le_mul (hA (t₀ + d)) ih (norm_nonneg _) hM0)

private lemma continuous_backwardProd_subtype {S : Set (Matrix ι ι ℝ)} (k : ℕ) :
    Continuous (fun ω : ℕ → S ↦ backwardProd (fun s ↦ (ω s).val) k 0) := by
  induction k with
  | zero =>
    simp only [backwardProd_self]
    exact continuous_const
  | succ k ih =>
    have hstep : (fun ω : ℕ → S ↦ backwardProd (fun s ↦ (ω s).val) (k + 1) 0) =
        fun ω ↦ (ω k).val * backwardProd (fun s ↦ (ω s).val) k 0 := by
      funext ω
      exact backwardProd_succ_left (Q := fun s ↦ (ω s).val) (Nat.zero_le k)
    rw [hstep]
    exact (continuous_subtypeVal.comp (continuous_apply k)).mul ih

private lemma rpow_inv_nat_le_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {k : ℕ} (hk : 0 < k) :
    x ^ (k : ℝ)⁻¹ ≤ y ↔ x ≤ y ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  constructor
  · intro h
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hx _) h hk_pos.le
    rwa [← Real.rpow_mul hx, inv_mul_cancel₀ hk_pos.ne', Real.rpow_one, Real.rpow_natCast] at hpow
  · intro h
    have hpow := Real.rpow_le_rpow hx h (inv_nonneg.mpr hk_pos.le)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hy, mul_inv_cancel₀ hk_pos.ne',
      Real.rpow_one] at hpow

/-- **Berger–Wang product non-convergence** (1992, Theorem 1(B)): if `S` is a compact set of real
square matrices with `1 ≤ Matrix.jointSpectralRadius S`, then there exists an infinite sequence
`A : ℕ → Matrix ι ι ℝ` in `S` whose backward products `backwardProd A t 0` do not converge to
`0`. -/
theorem exists_not_tendsto_backwardProd_zero_of_one_le_jointSpectralRadius
    {S : Set (Matrix ι ι ℝ)} (hK : IsCompact S) (h1 : 1 ≤ jointSpectralRadius S) :
    ∃ A : ℕ → Matrix ι ι ℝ, (∀ t, A t ∈ S) ∧
      ¬ Tendsto (fun t ↦ backwardProd A t 0) atTop (𝓝 0) := by
  have hι : Nonempty ι := by
    by_contra hem
    have : IsEmpty ι := not_nonempty_iff.mp hem
    linarith [jointSpectralRadius_of_isEmpty (ι := ι) S]
  have hSne : S.Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty.mp hem, jointSpectralRadius_empty] at h1
    linarith
  have hBdd : Bornology.IsBounded S := hK.isBounded
  obtain ⟨A₀, hA₀⟩ := hSne
  by_contra h_all
  push Not at h_all
  have : CompactSpace S := isCompact_iff_compactSpace.mp hK
  let U : {k : ℕ // 1 ≤ k} → Set (ℕ → S) :=
    fun k ↦ {ω : ℕ → S | ‖backwardProd (fun s ↦ (ω s).val) k.val 0‖ < (1 / 2 : ℝ)}
  have hU_open : ∀ k, IsOpen (U k) := fun k ↦
    isOpen_Iio.preimage (continuous_norm.comp (continuous_backwardProd_subtype k.val))
  have hU_cover : (Set.univ : Set (ℕ → S)) ⊆ ⋃ k, U k := by
    intro ω _
    have hlim : Tendsto (fun t ↦ ‖backwardProd (fun s ↦ (ω s).val) t 0‖) atTop (𝓝 0) := by
      simpa using (h_all (fun s ↦ (ω s).val) (fun s ↦ (ω s).property)).norm
    have hev : ∀ᶠ t in atTop, 1 ≤ t ∧ ‖backwardProd (fun s ↦ (ω s).val) t 0‖ < (1 / 2 : ℝ) :=
      (eventually_ge_atTop 1).and (hlim.eventually (gt_mem_nhds (by norm_num)))
    obtain ⟨k, hk1, hklt⟩ := hev.exists
    exact Set.mem_iUnion.mpr ⟨⟨k, hk1⟩, hklt⟩
  obtain ⟨F, hF_cover⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cover
  have hF_ne : F.Nonempty := by
    have hmem := hF_cover (Set.mem_univ (fun _ : ℕ ↦ (⟨A₀, hA₀⟩ : S)))
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmem
    obtain ⟨hkF, _⟩ := Set.mem_iUnion.mp hk
    exact ⟨k, hkF⟩
  let T : ℕ := F.sup' hF_ne Subtype.val
  have hT_pos : 1 ≤ T := by
    obtain ⟨k₀, hk₀⟩ := hF_ne
    exact k₀.property.trans (Finset.le_sup' Subtype.val hk₀)
  have hprefix : ∀ (A : ℕ → Matrix ι ι ℝ), (∀ t, A t ∈ S) →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ T ∧ ‖backwardProd A k 0‖ < (1 / 2 : ℝ) := by
    intro A hA
    have hmem := hF_cover (Set.mem_univ (fun t : ℕ ↦ (⟨A t, hA t⟩ : S)))
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmem
    obtain ⟨hkF, hkU⟩ := Set.mem_iUnion.mp hk
    exact ⟨k.val, k.property, Finset.le_sup' Subtype.val hkF, hkU⟩
  let M : ℝ := max 1 (jointProductOpNormSup S 1)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hnorm_mem : ∀ B ∈ S, ‖B‖ ≤ M := fun B hB ↦ by
    have hprod : ‖(List.ofFn fun _ : Fin 1 ↦ B).prod‖ ≤ jointProductOpNormSup S 1 :=
      norm_list_prod_le_jointProductOpNormSup hBdd Nat.one_pos (fun _ ↦ hB)
    have hB1 : ‖(List.ofFn fun _ : Fin 1 ↦ B).prod‖ = ‖B‖ := by simp
    exact (hB1 ▸ hprod).trans (le_max_right 1 _)
  have hchop : ∀ (n : ℕ) (A : ℕ → Matrix ι ι ℝ), (∀ t, A t ∈ S) →
      ‖backwardProd A n 0‖ ≤ M ^ T * (1 / 2 : ℝ) ^ (n / T) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A hA
      by_cases hn : n < T
      · have hdiv : n / T = 0 := Nat.div_eq_of_lt hn
        rw [hdiv, pow_zero, mul_one]
        have h1_le : ‖backwardProd A (0 + n) 0‖ ≤ M ^ n :=
          norm_backwardProd_le_pow_of_norm_le hM1 (fun t ↦ hnorm_mem (A t) (hA t)) 0 n
        rw [zero_add] at h1_le
        exact h1_le.trans (pow_le_pow_right₀ hM1 hn.le)
      · push Not at hn
        obtain ⟨k, hk1, hkT, hk_norm⟩ := hprefix A hA
        have hlt : n - k < n := by omega
        have hih := ih (n - k) hlt (fun s ↦ A (s + k)) (fun s ↦ hA (s + k))
        have hsplit : backwardProd A n 0 =
            backwardProd (fun s ↦ A (s + k)) (n - k) 0 * backwardProd A k 0 := by
          rw [backwardProd_shift A k (n - k) 0, zero_add, Nat.sub_add_cancel (hkT.trans hn),
            backwardProd_mul_backwardProd (Nat.zero_le k) (hkT.trans hn)]
        have hdiv_le : n / T ≤ (n - k) / T + 1 := by
          have hle_add : n ≤ (n - k) + T := by omega
          calc n / T ≤ ((n - k) + T) / T := Nat.div_le_div_right hle_add
            _ = (n - k) / T + 1 := Nat.add_div_right (n - k) (by omega)
        have hpow_half : (1 / 2 : ℝ) ^ ((n - k) / T + 1) ≤ (1 / 2 : ℝ) ^ (n / T) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hdiv_le
        calc ‖backwardProd A n 0‖
            ≤ ‖backwardProd (fun s ↦ A (s + k)) (n - k) 0‖ * ‖backwardProd A k 0‖ := by
              rw [hsplit]; exact norm_mul_le _ _
          _ ≤ (M ^ T * (1 / 2 : ℝ) ^ ((n - k) / T)) * (1 / 2 : ℝ) :=
              mul_le_mul hih hk_norm.le (norm_nonneg _) (mul_nonneg (pow_nonneg hM0 T)
                (pow_nonneg (by norm_num) _))
          _ = M ^ T * (1 / 2 : ℝ) ^ ((n - k) / T + 1) := by rw [pow_succ, mul_assoc]
          _ ≤ M ^ T * (1 / 2 : ℝ) ^ (n / T) :=
              mul_le_mul_of_nonneg_left hpow_half (pow_nonneg hM0 T)
  have hsup_bound : ∀ m : ℕ, 1 ≤ m → (1 : ℝ) ≤ M ^ T * (1 / 2 : ℝ) ^ m := by
    intro m hm
    have hmT_pos : 0 < m * T := Nat.mul_pos (by omega) (by omega)
    have hjsr_le : 1 ≤ jointProductOpNormSup S (m * T) ^ ((m * T : ℕ) : ℝ)⁻¹ :=
      h1.trans (jointSpectralRadius_le_jointProductOpNormSup_rpow S hmT_pos)
    have hsup_ge1 : 1 ≤ jointProductOpNormSup S (m * T) := by
      have hpow := Real.rpow_le_rpow zero_le_one hjsr_le (Nat.cast_nonneg (m * T))
      rwa [Real.one_rpow, ← Real.rpow_mul (jointProductOpNormSup_nonneg S (m * T)),
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hmT_pos.ne'), Real.rpow_one] at hpow
    have hsup_le : jointProductOpNormSup S (m * T) ≤ M ^ T * (1 / 2 : ℝ) ^ m := by
      rw [jointProductOpNormSup_def]
      refine csSup_le ⟨‖(List.ofFn fun _ : Fin (m * T) ↦ A₀).prod‖,
        hι, ⟨A₀, hA₀⟩, hBdd, fun _ ↦ A₀, fun _ ↦ hA₀, rfl⟩ ?_
      rintro _ ⟨_, _, _, f, hf, rfl⟩
      let A : ℕ → Matrix ι ι ℝ := fun t ↦
        if ht : t < m * T then f ⟨m * T - 1 - t, by omega⟩ else A₀
      have hA_mem : ∀ t, A t ∈ S := fun t ↦ by
        dsimp only [A]
        split_ifs with ht
        · exact hf _
        · exact hA₀
      have hprod_eq : backwardProd A (m * T) 0 = (List.ofFn f).prod := by
        rw [backwardProd_eq_list_ofFn_prod]
        congr 1
        refine List.ofFn_inj.mpr (funext fun r ↦ ?_)
        have hr : m * T - 1 - r.val < m * T := by omega
        have hidx : (⟨m * T - 1 - (m * T - 1 - r.val), by omega⟩ : Fin (m * T)) = r := by
          ext; dsimp; omega
        simp only [A, hr, ↓reduceDIte, hidx]
      rw [← hprod_eq]
      have h := hchop (m * T) A hA_mem
      rwa [Nat.mul_div_cancel m (by omega : 0 < T)] at h
    exact hsup_ge1.trans hsup_le
  have htend : Tendsto (fun m : ℕ ↦ M ^ T * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (M ^ T)
  have hev : ∀ᶠ m in atTop, 1 ≤ m ∧ M ^ T * (1 / 2 : ℝ) ^ m < 1 :=
    (eventually_ge_atTop 1).and (htend.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨m, hm1, hmlt⟩ := hev.exists
  linarith [hsup_bound m hm1]

/-- **Uniform exponential decay of backward products**: if `S` is a bounded set of square real
matrices and `Matrix.jointSpectralRadius S < δ` with `0 < δ`, there exists `C > 0` such that
`‖backwardProd A t 0‖ ≤ C * δ ^ t` for every sequence `A` in `S` and every `t : ℕ`. -/
theorem exists_backwardProd_norm_le_pow_of_jointSpectralRadius_lt
    {S : Set (Matrix ι ι ℝ)} (hS : Bornology.IsBounded S) {δ : ℝ}
    (hδ_gt : jointSpectralRadius S < δ) (hδ_pos : 0 < δ) :
    ∃ C > 0, ∀ A : ℕ → Matrix ι ι ℝ, (∀ t, A t ∈ S) → ∀ t : ℕ,
      ‖backwardProd A t 0‖ ≤ C * δ ^ t := by
  have htend := tendsto_jointSpectralRadius_opNorm S
  have hev : ∀ᶠ t in atTop, 1 ≤ t ∧ jointProductOpNormSup S t ^ (t : ℝ)⁻¹ < δ :=
    (eventually_ge_atTop 1).and (htend.eventually (gt_mem_nhds hδ_gt))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let N₀ : ℕ := max 1 N
  have hN₀_pos : 0 < N₀ := by positivity
  let C : ℝ := max 1 ((Finset.range N₀).sup' ⟨0, Finset.mem_range.mpr hN₀_pos⟩
    (fun s ↦ jointProductOpNormSup S s / δ ^ s))
  have hC1 : 1 ≤ C := le_max_left _ _
  refine ⟨C, zero_lt_one.trans_le hC1, fun A hA t ↦ ?_⟩
  by_cases ht0 : t = 0
  · subst ht0
    simp only [backwardProd_self, pow_zero, mul_one]
    exact norm_one_matrix_le_one.trans hC1
  · have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
    have hstep := norm_backwardProd_le_jointProductOpNormSup hS hA 0 ht_pos
    rw [zero_add] at hstep
    by_cases htN : t < N₀
    · have hle_C : jointProductOpNormSup S t / δ ^ t ≤ C :=
        (Finset.le_sup' (fun s ↦ jointProductOpNormSup S s / δ ^ s)
          (Finset.mem_range.mpr htN)).trans (le_max_right 1 _)
      have hsup_le : jointProductOpNormSup S t ≤ C * δ ^ t :=
        (div_le_iff₀ (pow_pos hδ_pos t)).mp hle_C
      exact hstep.trans hsup_le
    · push Not at htN
      have htge : N ≤ t := (le_max_right 1 N).trans htN
      have hlt_δ : jointProductOpNormSup S t ^ (t : ℝ)⁻¹ < δ := (hN t htge).2
      have hsup_le : jointProductOpNormSup S t ≤ δ ^ t :=
        (rpow_inv_nat_le_iff (jointProductOpNormSup_nonneg S t) hδ_pos.le ht_pos).mp hlt_δ.le
      calc ‖backwardProd A t 0‖
          ≤ jointProductOpNormSup S t := hstep
        _ ≤ 1 * δ ^ t := by rw [one_mul]; exact hsup_le
        _ ≤ C * δ ^ t := mul_le_mul_of_nonneg_right hC1 (pow_nonneg hδ_pos.le t)

/-- **Joint spectral radius criterion for compact matrix product convergence**
(Berger–Wang 1992; Daubechies–Lagarias 1992): for any compact subset `S` of `Matrix ι ι ℝ`,
`Matrix.jointSpectralRadius S < 1` if and only if every infinite backward product from `S`
converges to `0`. -/
theorem jointSpectralRadius_lt_one_iff_forall_tendsto_backwardProd_zero
    {S : Set (Matrix ι ι ℝ)} (hK : IsCompact S) :
    jointSpectralRadius S < 1 ↔
      ∀ A : ℕ → Matrix ι ι ℝ, (∀ t, A t ∈ S) →
        Tendsto (fun t ↦ backwardProd A t 0) atTop (𝓝 0) := by
  constructor
  · intro hlt A hA
    let δ : ℝ := (jointSpectralRadius S + 1) / 2
    have hjsr_nn : 0 ≤ jointSpectralRadius S := jointSpectralRadius_nonneg S
    have hδ_gt : jointSpectralRadius S < δ := by dsimp [δ]; linarith
    have hδ_lt1 : δ < 1 := by dsimp [δ]; linarith
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨C, _, hbound⟩ :=
      exists_backwardProd_norm_le_pow_of_jointSpectralRadius_lt hK.isBounded hδ_gt hδ_pos
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    simp only [sub_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (hbound A hA) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hδ_pos.le hδ_lt1).const_mul C
  · intro hall
    by_contra hge
    push Not at hge
    obtain ⟨A, hA, hnot⟩ :=
      exists_not_tendsto_backwardProd_zero_of_one_le_jointSpectralRadius hK hge
    exact hnot (hall A hA)

end WordBridge

end Matrix
