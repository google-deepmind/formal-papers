module

public import PaperLib.Analysis.OperatorAlgebraClassification.PimsnerWold

/-!
# Universal Property and Shift Endomorphism of `PVToeplitz`

Establishes the universal property (`PVToeplitz.liftRep`, `PVToeplitz.lift`,
`PVToeplitz.continuous_lift`, `PVToeplitz.ext_of_generators`) via left-multiplier
normal-form graph closure, and constructs `PVToeplitz.shiftAut` ($\gamma$) and
`PVToeplitz.beta1` ($\beta_1(x) = V \gamma(x) V^*$).

## Main declarations

- `PVToeplitz.ext_of_generators`: uniqueness of unital $*$-homomorphisms out of
  `PVToeplitz π α` determined on `baseIncl` and `iso`.
- `liftRep_exists`, `liftRep_graph_unique`, `PVToeplitz.liftRep`, `PVToeplitz.liftRep_baseIncl`,
  `PVToeplitz.liftRep_iso`: Hilbert-space universal property via closed-graph approximation.
- `PVToeplitz.liftOfIsometry`, `spectralGNSRep`, `isometry_spectralGNSRep`, `PVToeplitz.lift`,
  `PVToeplitz.lift_baseIncl`, `PVToeplitz.lift_iso`, `PVToeplitz.continuous_lift`: full universal
  property into arbitrary unital $C^*$-algebras and pointwise continuity of continuous families.
- `PVToeplitz.shiftAut`, `PVToeplitz.beta1`, `PVToeplitz.sym_beta1`,
  `PVToeplitz.baseIncl_eq_compactTopLeft_add_beta1`, `PVToeplitz.compactTopLeft_mul_beta1`:
  shift endomorphism $\gamma$ and corner shift $\beta_1(x) = V \gamma(x) V^*$ with symbol and
  orthogonality identities.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder Topology InnerProductSpace

namespace CStarAlgebra

/-! ### Section 4: Universal Property, Continuity, and Shift Endomorphism -/

section PVUniversal

private lemma mem_iSup_compactEmbed_pv {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) {y : HilbertSeq H →L[ℂ] HilbertSeq H}
    (hy : y ∈ (⨆ k : ℕ, (compactEmbed π (k + 1)).range :
      NonUnitalStarSubalgebra ℂ (HilbertSeq H →L[ℂ] HilbertSeq H))) :
    ∃ (n : ℕ) (M : NonUnitalMatrix (n + 1) A), compactEmbed π (n + 1) M = y := by
  have hmono : Monotone (fun k : ℕ ↦ (compactEmbed π (k + 1)).range) := by
    intro k m hkm x ⟨M, hM⟩
    exact ⟨nonUnitalMatrixPad (Nat.add_le_add_right hkm 1) M, by
      rw [← hM]
      exact DFunLike.congr_fun (compactEmbed_comp_pad π (Nat.add_le_add_right hkm 1)) M⟩
  have hdir : Directed (· ≤ ·) (fun k : ℕ ↦ (compactEmbed π (k + 1)).range) := hmono.directed_le
  let U : NonUnitalStarSubalgebra ℂ (HilbertSeq H →L[ℂ] HilbertSeq H) :=
    { carrier := ⋃ k : ℕ, ((compactEmbed π (k + 1)).range : Set (HilbertSeq H →L[ℂ] HilbertSeq H))
      add_mem' := fun {u v} hu hv ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
        obtain ⟨m, him, hjm⟩ := hdir i j
        exact Set.mem_iUnion.mpr ⟨m, add_mem (him hi) (hjm hj)⟩
      zero_mem' := Set.mem_iUnion.mpr ⟨0, zero_mem (compactEmbed π 1).range⟩
      mul_mem' := fun {u v} hu hv ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
        obtain ⟨m, him, hjm⟩ := hdir i j
        exact Set.mem_iUnion.mpr ⟨m, mul_mem (him hi) (hjm hj)⟩
      smul_mem' := fun c {u} hu ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
        exact Set.mem_iUnion.mpr ⟨i, SMulMemClass.smul_mem c hi⟩
      star_mem' := fun {u} hu ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
        exact Set.mem_iUnion.mpr ⟨i, star_mem hi⟩ }
  have hle : (⨆ k : ℕ, (compactEmbed π (k + 1)).range) ≤ U :=
    iSup_le fun k _ hz ↦ Set.mem_iUnion.mpr ⟨k, hz⟩
  obtain ⟨n, M, hM⟩ := Set.mem_iUnion.mp (hle hy)
  exact ⟨n, M, hM⟩

private lemma dense_toeplitzNormalForm {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra A]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) :
    Dense {x : PVToeplitz π α | ∃ (c : ℤ →₀ A) (N : ℕ) (M : Fin N → Fin N → A),
      x = toeplitzPoly (PVToeplitz.baseIncl π α) (PVToeplitz.iso π α) c +
        toeplitzCompact (PVToeplitz.baseIncl π α) (PVToeplitz.iso π α) N M} := by
  rw [Metric.dense_iff]
  intro x ε hε
  let k : HilbertSeq H →L[ℂ] HilbertSeq H :=
    PVToeplitz.op π α x - pvToeplitzSection π α (PVToeplitz.sym π α x)
  have hk_mem : k ∈ compactSubalgebra (toNonUnitalRep π) := x.property
  obtain ⟨b, hb_ball, ⟨c, rfl⟩⟩ := Metric.dense_iff.mp (CrossedProductZ.dense_range_poly π α)
    (PVToeplitz.sym π α x) (ε / 3) (by positivity)
  have hb_norm : ‖CrossedProductZ.poly π α c - PVToeplitz.sym π α x‖ < ε / 3 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hb_ball
  obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp hk_mem (ε / 3) (by positivity)
  obtain ⟨n, K, rfl⟩ := mem_iSup_compactEmbed_pv (toNonUnitalRep π) hy_mem
  let M : Fin (n + 1) → Fin (n + 1) → A := fun i j ↦ (nonUnitalMatrixVal (n + 1) A K i j).snd
  let z : PVToeplitz π α :=
    toeplitzPoly (PVToeplitz.baseIncl π α) (PVToeplitz.iso π α) c +
      toeplitzCompact (PVToeplitz.baseIncl π α) (PVToeplitz.iso π α) (n + 1) M
  refine ⟨z, ?_, ⟨c, n + 1, M, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm, PVToeplitz.norm_eq_max, max_lt_iff]
  constructor
  · have hop_z : PVToeplitz.op π α z =
        pvToeplitzSection π α (CrossedProductZ.poly π α c) +
          compactEmbed (toNonUnitalRep π) (n + 1) K := by
      change PVToeplitz.op π α (toeplitzPoly _ _ c) +
        PVToeplitz.op π α (toeplitzCompact _ _ (n + 1) M) = _
      rw [op_toeplitzPoly_pv, op_toeplitzCompact_pv]; rfl
    have hop_diff : PVToeplitz.op π α (z - x) =
        pvToeplitzSection π α (CrossedProductZ.poly π α c - PVToeplitz.sym π α x) +
          (compactEmbed (toNonUnitalRep π) (n + 1) K - k) := by
      rw [PVToeplitz.op_sub, hop_z, pvToeplitzSection_sub]; dsimp only [k]; abel
    rw [hop_diff]
    have h1 : ‖pvToeplitzSection π α (CrossedProductZ.poly π α c - PVToeplitz.sym π α x)‖ <
        ε / 3 :=
      lt_of_le_of_lt (norm_pvToeplitzSection_le π α _) hb_norm
    have h2 : ‖compactEmbed (toNonUnitalRep π) (n + 1) K - k‖ < ε / 3 := by
      rw [dist_comm, dist_eq_norm] at hy_dist; exact hy_dist
    exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)
  · have hsym_z : PVToeplitz.sym π α z = CrossedProductZ.poly π α c := by
      change PVToeplitz.sym π α (toeplitzPoly _ _ c) +
        PVToeplitz.sym π α (toeplitzCompact _ _ (n + 1) M) = _
      rw [sym_toeplitzPoly_pv, sym_toeplitzCompact_pv, add_zero]
    rw [PVToeplitz.sym_sub, hsym_z]
    linarith

/-- Uniqueness of unital $*$-homomorphisms out of `PVToeplitz π α` determined by their values
on `baseIncl a` and `iso`. -/
theorem PVToeplitz.ext_of_generators {H A B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [CStarAlgebra A] [CStarAlgebra B]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A)
    {φ ψ : PVToeplitz π α →⋆ₐ[ℂ] B}
    (hbase : ∀ a, φ (PVToeplitz.baseIncl π α a) = ψ (PVToeplitz.baseIncl π α a))
    (hiso : φ (PVToeplitz.iso π α) = ψ (PVToeplitz.iso π α)) :
    φ = ψ := by
  have heq_closed : IsClosed {x : PVToeplitz π α | φ x = ψ x} :=
    isClosed_eq (map_continuous φ) (map_continuous ψ)
  have hpow : ∀ k : ℤ, φ (isoPow (PVToeplitz.iso π α) k) = ψ (isoPow (PVToeplitz.iso π α) k) := by
    intro k
    cases k with
    | ofNat m =>
      change φ (PVToeplitz.iso π α ^ m) = ψ (PVToeplitz.iso π α ^ m)
      rw [map_pow, map_pow, hiso]
    | negSucc m =>
      change φ (star (PVToeplitz.iso π α) ^ (m + 1)) = ψ (star (PVToeplitz.iso π α) ^ (m + 1))
      rw [map_pow, map_pow, map_star, map_star, hiso]
  refine StarAlgHom.ext fun x ↦ ?_
  refine closure_minimal (fun y hy ↦ ?_) heq_closed (dense_toeplitzNormalForm π α x)
  obtain ⟨c, N, M, rfl⟩ := hy
  change φ _ = ψ _
  rw [map_add, map_add]
  congr 1
  · rw [toeplitzPoly_def, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, map_mul, hpow k, hbase]
  · rw [toeplitzCompact_def, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_mul, map_sub, map_one, map_pow, map_star, hiso, hbase]

/-! #### One-sided normal-form algebra helpers (universe-polymorphic) -/

private lemma smul_toeplitzPoly {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ρ : A →⋆ₐ[ℂ] B) (W : B) (z : ℂ) (c : ℤ →₀ A) :
    z • toeplitzPoly ρ W c = toeplitzPoly ρ W (z • c) := by
  rw [toeplitzPoly_def, toeplitzPoly_def, Finsupp.sum, Finsupp.sum, Finset.smul_sum]
  have hsub : (z • c).support ⊆ c.support := Finsupp.support_smul
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k _ ↦ by rw [smul_apply, map_smul, mul_smul_comm]
  · intro k _ hnot
    have h0 : (z • c) k = 0 := Finsupp.notMem_support_iff.mp hnot
    rw [smul_apply] at h0
    rw [← mul_smul_comm, ← map_smul, h0, map_zero, mul_zero]

private lemma smul_toeplitzCompact {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ρ : A →⋆ₐ[ℂ] B) (W : B) (z : ℂ) (N : ℕ) (M : Fin N → Fin N → A) :
    z • toeplitzCompact ρ W N M = toeplitzCompact ρ W N (fun i j ↦ z • M i j) := by
  simp only [toeplitzCompact_def, Finset.smul_sum, map_smul, mul_smul_comm, smul_mul_assoc]

private lemma toeplitzPoly_add {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ρ : A →⋆ₐ[ℂ] B) (W : B) (c₁ c₂ : ℤ →₀ A) :
    toeplitzPoly ρ W c₁ + toeplitzPoly ρ W c₂ = toeplitzPoly ρ W (c₁ + c₂) := by
  rw [toeplitzPoly_def, toeplitzPoly_def, toeplitzPoly_def]
  exact (Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [map_add, mul_add])).symm

private lemma sum_fin_pad {B : Type*} [AddCommMonoid B] {K N : ℕ} (hKN : K ≤ N)
    (f : Fin N → B) (hf : ∀ i : Fin N, ¬ i.val < K → f i = 0) :
    ∑ i : Fin K, f ⟨i.val, lt_of_lt_of_le i.isLt hKN⟩ = ∑ i : Fin N, f i := by
  cases K with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact (Finset.sum_eq_zero fun i _ ↦ hf i (Nat.not_lt_zero _)).symm
  | succ K =>
    rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin N ↦ i.val < K + 1) Finset.univ)
      (fun i _ hi ↦ hf i fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))]
    refine Finset.sum_nbij' (fun i : Fin (K + 1) ↦ ⟨i.val, lt_of_lt_of_le i.isLt hKN⟩)
      (fun i : Fin N ↦ if hi : i.val < K + 1 then ⟨i.val, hi⟩ else ⟨0, Nat.zero_lt_succ K⟩)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i _ ↦ by ext; simp [i.isLt])
      (fun i hi ↦ by have h := (Finset.mem_filter.mp hi).2; ext; simp [h])
      (fun _ _ ↦ rfl)

private lemma toeplitzCompact_pad {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ρ : A →⋆ₐ[ℂ] B) (W : B) {K N : ℕ} (hKN : K ≤ N) (M₀ : Fin K → Fin K → A) :
    toeplitzCompact ρ W K M₀ = toeplitzCompact ρ W N (fun i j ↦
      if hi : i.val < K then if hj : j.val < K then M₀ ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0) := by
  simp only [toeplitzCompact_def]
  rw [← sum_fin_pad hKN
    (fun i : Fin N ↦ ∑ j : Fin N, W ^ i.val *
      ρ (if hi : i.val < K then if hj : j.val < K then M₀ ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0) *
      (1 - W * star W) * star W ^ j.val)
    (fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← sum_fin_pad hKN
    (fun j : Fin N ↦ W ^ i.val *
      ρ (if hi : i.val < K then if hj : j.val < K then M₀ ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0) *
      (1 - W * star W) * star W ^ j.val)
    (fun j hj ↦ by simp [i.isLt, hj])]
  refine Finset.sum_congr rfl fun j _ ↦ by simp [i.isLt, j.isLt]

private lemma mul_base_toeplitzElem {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (α : A ≃⋆ₐ[ℂ] A) (ρ : A →⋆ₐ[ℂ] B) (W : B) (hcov : ∀ x, W * ρ x = ρ (α x) * W)
    (a : A) (c : ℤ →₀ A) (N : ℕ) (M : Fin N → Fin N → A) :
    ρ a * (toeplitzPoly ρ W c + toeplitzCompact ρ W N M) =
      toeplitzPoly ρ W (Finsupp.onFinset c.support (fun k ↦ autZp α (-k) a * c k) fun k hk ↦ by
          by_contra hnot
          exact hk (by rw [Finsupp.notMem_support_iff.mp hnot, mul_zero])) +
        toeplitzCompact ρ W N (fun i j ↦ autZp α (-(i.val : ℤ)) a * M i j) := by
  let c' : ℤ →₀ A := Finsupp.onFinset c.support (fun k ↦ autZp α (-k) a * c k) fun k hk ↦ by
    by_contra hnot
    exact hk (by rw [Finsupp.notMem_support_iff.mp hnot, mul_zero])
  rw [mul_add]
  congr 1
  · rw [toeplitzPoly_def, toeplitzPoly_def, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    have hsub : c'.support ⊆ c.support := Finsupp.support_onFinset_subset
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hswap : ρ a * isoPow W k = isoPow W k * ρ (autZp α (-k) a) := by
        have h := covariant_isoPow_mul α ρ W hcov k (autZp α (-k) a)
        simp only [← autZp_add, add_neg_cancel, autPow_zero_apply] at h
        exact h.symm
      rw [← mul_assoc, hswap, mul_assoc, ← map_mul]; rfl
    · intro k _ hnot
      have h0 : c' k = 0 := Finsupp.notMem_support_iff.mp hnot
      have hswap : ρ a * isoPow W k = isoPow W k * ρ (autZp α (-k) a) := by
        have h := covariant_isoPow_mul α ρ W hcov k (autZp α (-k) a)
        simp only [← autZp_add, add_neg_cancel, autPow_zero_apply] at h
        exact h.symm
      rw [← mul_assoc, hswap, mul_assoc, ← map_mul]
      change isoPow W k * ρ (c' k) = 0
      rw [h0, map_zero, mul_zero]
  · simp only [toeplitzCompact_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hswap : ρ a * W ^ i.val = W ^ i.val * ρ (autZp α (-(i.val : ℤ)) a) := by
      have h := covariant_isoPow_mul α ρ W hcov (i.val : ℤ) (autZp α (-(i.val : ℤ)) a)
      simp only [isoPow_ofNat, ← autZp_add, add_neg_cancel, autPow_zero_apply] at h
      exact h.symm
    calc ρ a * (W ^ i.val * ρ (M i j) * (1 - W * star W) * star W ^ j.val)
        = (ρ a * W ^ i.val) * ρ (M i j) * (1 - W * star W) * star W ^ j.val := by noncomm_ring
      _ = W ^ i.val * (ρ (autZp α (-(i.val : ℤ)) a) * ρ (M i j)) *
            (1 - W * star W) * star W ^ j.val := by rw [hswap]; noncomm_ring
      _ = W ^ i.val * ρ (autZp α (-(i.val : ℤ)) a * M i j) *
            (1 - W * star W) * star W ^ j.val := by rw [← map_mul]

private lemma mul_iso_toeplitzCompact {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ρ : A →⋆ₐ[ℂ] B) (W : B) (N : ℕ) (M : Fin N → Fin N → A) :
    W * toeplitzCompact ρ W N M =
      toeplitzPoly ρ W 0 + toeplitzCompact ρ W (N + 1) (fun i j ↦
        if hi : 0 < i.val then
          if hj : j.val < N then M ⟨i.val - 1, by omega⟩ ⟨j.val, hj⟩ else 0
        else 0) := by
  let M' : Fin (N + 1) → Fin (N + 1) → A := fun i j ↦
    if hi : 0 < i.val then if hj : j.val < N then M ⟨i.val - 1, by omega⟩ ⟨j.val, hj⟩ else 0 else 0
  change W * toeplitzCompact ρ W N M = toeplitzPoly ρ W 0 + toeplitzCompact ρ W (N + 1) M'
  rw [toeplitzPoly_def, Finsupp.sum_zero_index, zero_add]
  simp only [toeplitzCompact_def, Finset.mul_sum]
  rw [Fin.sum_univ_succ]
  have h0 : ∑ j : Fin (N + 1),
      W ^ (0 : Fin (N + 1)).val * ρ (M' 0 j) * (1 - W * star W) * star W ^ j.val = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [M']
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_castSucc]
  have hlast : W ^ i.succ.val * ρ (M' i.succ (Fin.last N)) * (1 - W * star W) *
      star W ^ (Fin.last N).val = 0 := by
    simp [M']
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hM' : M' i.succ j.castSucc = M i j := by simp [M', j.isLt]
  rw [hM', Fin.val_succ, Fin.val_castSucc, pow_succ']
  noncomm_ring

private lemma mul_iso_monomial_neg {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (α : A ≃⋆ₐ[ℂ] A) (ρ : A →⋆ₐ[ℂ] B) (W : B) (hcov : ∀ x, W * ρ x = ρ (α x) * W)
    (m : ℕ) (a : A) :
    W * (isoPow W (Int.negSucc m) * ρ a) =
      toeplitzPoly ρ W (Finsupp.single (-(m : ℤ)) a) +
        toeplitzCompact ρ W (m + 1) (fun i j ↦
          if i = ⟨0, Nat.zero_lt_succ m⟩ ∧ j = ⟨m, Nat.lt_succ_self m⟩ then
            -autZp α (-(m : ℤ)) a
          else 0) := by
  let i0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
  let jm : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  let M_m : Fin (m + 1) → Fin (m + 1) → A := fun i j ↦
    if i = i0 ∧ j = jm then -autZp α (-(m : ℤ)) a else 0
  rw [toeplitzPoly_def, Finsupp.sum_single_index (by simp), isoPow_neg_ofNat]
  have hcomp_eq : toeplitzCompact ρ W (m + 1) M_m =
      -(ρ (autZp α (-(m : ℤ)) a) * (1 - W * star W) * star W ^ m) := by
    rw [toeplitzCompact_def, Finset.sum_eq_single i0]
    · rw [Finset.sum_eq_single jm]
      · simp [M_m, i0, jm]
      · intro j _ hj; simp [M_m, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ ↦ by simp [M_m, hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hcomp_eq]
  have hswap : star W ^ m * ρ a = ρ (autZp α (-(m : ℤ)) a) * star W ^ m := by
    simpa [isoPow_neg_ofNat] using covariant_isoPow_mul α ρ W hcov (-(m : ℤ)) a
  have hcommP : (1 - W * star W) * ρ (autZp α (-(m : ℤ)) a) =
      ρ (autZp α (-(m : ℤ)) a) * (1 - W * star W) := by
    have h1 := covariant_proj_comm α ρ W hcov 1 (autZp α (-(m : ℤ)) a)
    simp only [pow_one] at h1
    rw [sub_mul, one_mul, mul_sub, mul_one, h1]
  change W * (star W ^ (m + 1) * ρ a) = _
  rw [pow_succ']
  calc W * (star W * star W ^ m * ρ a)
      = (W * star W) * (star W ^ m * ρ a) := by noncomm_ring
    _ = (W * star W) * (ρ (autZp α (-(m : ℤ)) a) * star W ^ m) := by rw [hswap]
    _ = (1 - (1 - W * star W)) * (ρ (autZp α (-(m : ℤ)) a) * star W ^ m) := by noncomm_ring
    _ = ρ (autZp α (-(m : ℤ)) a) * star W ^ m -
          ((1 - W * star W) * ρ (autZp α (-(m : ℤ)) a)) * star W ^ m := by noncomm_ring
    _ = star W ^ m * ρ a +
          -(ρ (autZp α (-(m : ℤ)) a) * (1 - W * star W) * star W ^ m) := by
        rw [hcommP, ← hswap]; noncomm_ring

private lemma mul_star_iso_toeplitzCompact {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (α : A ≃⋆ₐ[ℂ] A) (ρ : A →⋆ₐ[ℂ] B) (W : B) (hW : star W * W = 1)
    (hcov : ∀ x, W * ρ x = ρ (α x) * W) (N : ℕ) (M : Fin N → Fin N → A) :
    star W * toeplitzCompact ρ W N M =
      toeplitzPoly ρ W 0 + toeplitzCompact ρ W N (fun i j ↦
        if hi : i.val + 1 < N then M ⟨i.val + 1, hi⟩ j else 0) := by
  let M' : Fin N → Fin N → A := fun i j ↦ if hi : i.val + 1 < N then M ⟨i.val + 1, hi⟩ j else 0
  change star W * toeplitzCompact ρ W N M = toeplitzPoly ρ W 0 + toeplitzCompact ρ W N M'
  rw [toeplitzPoly_def, Finsupp.sum_zero_index, zero_add]
  cases N with
  | zero => simp [toeplitzCompact_def]
  | succ n =>
    simp only [toeplitzCompact_def, Finset.mul_sum]
    conv_lhs => rw [Fin.sum_univ_succ]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    have h0 : ∑ j : Fin (n + 1),
        star W * (W ^ (0 : Fin (n + 1)).val * ρ (M 0 j) * (1 - W * star W) * star W ^ j.val) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hstP : star W * (1 - W * star W) = 0 := by
          rw [mul_sub, mul_one, ← mul_assoc, hW, one_mul, sub_self]
        calc star W * (W ^ (0 : Fin (n + 1)).val * ρ (M 0 j) * (1 - W * star W) * star W ^ j.val)
            = (star W * ρ (M 0 j)) * (1 - W * star W) * star W ^ j.val := by
                simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_mul]
                noncomm_ring
          _ = ρ (α.symm (M 0 j)) * (star W * (1 - W * star W)) * star W ^ j.val := by
              rw [covariant_star_iso α ρ W hcov]; noncomm_ring
          _ = 0 := by rw [hstP, mul_zero, zero_mul]
    have hlast : ∑ j : Fin (n + 1),
        W ^ (Fin.last n).val * ρ (M' (Fin.last n) j) * (1 - W * star W) * star W ^ j.val = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [M']
    rw [h0, zero_add, hlast, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hM' : M' i.castSucc j = M i.succ j := by simp [M', i.isLt]; rfl
    rw [hM', Fin.val_succ, Fin.val_castSucc, pow_succ']
    calc star W * (W * W ^ i.val * ρ (M i.succ j) * (1 - W * star W) * star W ^ j.val)
        = (star W * W) * W ^ i.val * ρ (M i.succ j) * (1 - W * star W) * star W ^ j.val := by
            noncomm_ring
      _ = W ^ i.val * ρ (M i.succ j) * (1 - W * star W) * star W ^ j.val := by rw [hW, one_mul]

private lemma mul_star_iso_monomial {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ρ : A →⋆ₐ[ℂ] B) (W : B) (hW : star W * W = 1) (k : ℤ) (a : A) :
    star W * (isoPow W k * ρ a) = toeplitzPoly ρ W (Finsupp.single (k - 1) a) + 0 := by
  rw [add_zero, toeplitzPoly_def, Finsupp.sum_single_index (by simp), ← mul_assoc]
  congr 1
  cases k with
  | ofNat m =>
    cases m with
    | zero =>
      change star W * W ^ 0 = star W ^ 1
      simp
    | succ m =>
      change star W * W ^ (m + 1) = isoPow W (((m + 1 : ℕ) : ℤ) - 1)
      have heq : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      rw [heq, isoPow_ofNat, pow_succ', ← mul_assoc, hW, one_mul]
  | negSucc m =>
    have heq : Int.negSucc m - 1 = Int.negSucc (m + 1) := by omega
    rw [heq]
    change star W * star W ^ (m + 1) = star W ^ (m + 2)
    rw [← pow_succ']

private lemma toeplitzNormalForm_closed_left_mul {A B₁ B₂ : Type*}
    [CStarAlgebra A] [CStarAlgebra B₁] [CStarAlgebra B₂]
    (α : A ≃⋆ₐ[ℂ] A) (ρ₁ : A →⋆ₐ[ℂ] B₁) (W₁ : B₁) (hW₁ : star W₁ * W₁ = 1)
    (hcov₁ : ∀ a, W₁ * ρ₁ a = ρ₁ (α a) * W₁)
    (ρ₂ : A →⋆ₐ[ℂ] B₂) (W₂ : B₂) (hW₂ : star W₂ * W₂ = 1)
    (hcov₂ : ∀ a, W₂ * ρ₂ a = ρ₂ (α a) * W₂) :
    ∀ x ∈ StarAlgebra.adjoin ℂ
        (Set.range (fun a : A ↦ (ρ₁ a, ρ₂ a)) ∪ {(W₁, W₂)}),
      ∃ (c : ℤ →₀ A) (N : ℕ) (M : Fin N → Fin N → A),
        x = (toeplitzPoly ρ₁ W₁ c + toeplitzCompact ρ₁ W₁ N M,
          toeplitzPoly ρ₂ W₂ c + toeplitzCompact ρ₂ W₂ N M) := by
  let elem (c : ℤ →₀ A) (N : ℕ) (M : Fin N → Fin N → A) : B₁ × B₂ :=
    (toeplitzPoly ρ₁ W₁ c + toeplitzCompact ρ₁ W₁ N M,
      toeplitzPoly ρ₂ W₂ c + toeplitzCompact ρ₂ W₂ N M)
  let S : Set (B₁ × B₂) := {p | ∃ c N M, p = elem c N M}
  have hzero_S : (0 : B₁ × B₂) ∈ S := ⟨0, 0, fun i _ ↦ i.elim0, by
    ext <;> simp [elem, toeplitzPoly_def, toeplitzCompact_def]⟩
  have hone_S : (1 : B₁ × B₂) ∈ S := ⟨Finsupp.single 0 1, 0, fun i _ ↦ i.elim0, by
    ext <;> simp [elem, toeplitzPoly_def, toeplitzCompact_def]⟩
  have hsmul_S : ∀ (z : ℂ) {p : B₁ × B₂}, p ∈ S → z • p ∈ S := by
    rintro z _ ⟨c, N, M, rfl⟩
    refine ⟨z • c, N, fun i j ↦ z • M i j, ?_⟩
    ext
    · change z • (toeplitzPoly ρ₁ W₁ c + toeplitzCompact ρ₁ W₁ N M) = _
      rw [smul_add, smul_toeplitzPoly, smul_toeplitzCompact]
    · change z • (toeplitzPoly ρ₂ W₂ c + toeplitzCompact ρ₂ W₂ N M) = _
      rw [smul_add, smul_toeplitzPoly, smul_toeplitzCompact]
  have hadd_S : ∀ {p q : B₁ × B₂}, p ∈ S → q ∈ S → p + q ∈ S := by
    rintro _ _ ⟨c₁, N₁, M₁, rfl⟩ ⟨c₂, N₂, M₂, rfl⟩
    let N := max N₁ N₂
    let M : Fin N → Fin N → A := fun i j ↦
      (if hi : i.val < N₁ then if hj : j.val < N₁ then M₁ ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0) +
      (if hi : i.val < N₂ then if hj : j.val < N₂ then M₂ ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0)
    refine ⟨c₁ + c₂, N, M, ?_⟩
    ext
    · change (toeplitzPoly ρ₁ W₁ c₁ + toeplitzCompact ρ₁ W₁ N₁ M₁) +
          (toeplitzPoly ρ₁ W₁ c₂ + toeplitzCompact ρ₁ W₁ N₂ M₂) = _
      rw [add_add_add_comm, toeplitzPoly_add,
        toeplitzCompact_pad ρ₁ W₁ (le_max_left N₁ N₂) M₁,
        toeplitzCompact_pad ρ₁ W₁ (le_max_right N₁ N₂) M₂]
      congr 1
      simp only [toeplitzCompact_def, M, ← Finset.sum_add_distrib, map_add, mul_add, add_mul]
      rfl
    · change (toeplitzPoly ρ₂ W₂ c₁ + toeplitzCompact ρ₂ W₂ N₁ M₁) +
          (toeplitzPoly ρ₂ W₂ c₂ + toeplitzCompact ρ₂ W₂ N₂ M₂) = _
      rw [add_add_add_comm, toeplitzPoly_add,
        toeplitzCompact_pad ρ₂ W₂ (le_max_left N₁ N₂) M₁,
        toeplitzCompact_pad ρ₂ W₂ (le_max_right N₁ N₂) M₂]
      congr 1
      simp only [toeplitzCompact_def, M, ← Finset.sum_add_distrib, map_add, mul_add, add_mul]
      rfl
  have hmul_base : ∀ (a : A) {p : B₁ × B₂}, p ∈ S → (ρ₁ a, ρ₂ a) * p ∈ S := by
    rintro a _ ⟨c, N, M, rfl⟩
    let c' : ℤ →₀ A := Finsupp.onFinset c.support (fun k ↦ autZp α (-k) a * c k) fun k hk ↦ by
      by_contra hnot
      exact hk (by rw [Finsupp.notMem_support_iff.mp hnot, mul_zero])
    refine ⟨c', N, fun i j ↦ autZp α (-(i.val : ℤ)) a * M i j, ?_⟩
    ext
    · exact mul_base_toeplitzElem α ρ₁ W₁ hcov₁ a c N M
    · exact mul_base_toeplitzElem α ρ₂ W₂ hcov₂ a c N M
  have hmul_W : ∀ {p : B₁ × B₂}, p ∈ S → (W₁, W₂) * p ∈ S := by
    rintro _ ⟨c, N, M, rfl⟩
    have hcomp_W : (W₁ * toeplitzCompact ρ₁ W₁ N M, W₂ * toeplitzCompact ρ₂ W₂ N M) ∈ S := by
      let M' : Fin (N + 1) → Fin (N + 1) → A := fun i j ↦
        if hi : 0 < i.val then
          if hj : j.val < N then M ⟨i.val - 1, by omega⟩ ⟨j.val, hj⟩ else 0
        else 0
      refine ⟨0, N + 1, M', ?_⟩
      ext
      · exact mul_iso_toeplitzCompact ρ₁ W₁ N M
      · exact mul_iso_toeplitzCompact ρ₂ W₂ N M
    have hmon_W : ∀ (k : ℤ) (a : A),
        (W₁ * (isoPow W₁ k * ρ₁ a), W₂ * (isoPow W₂ k * ρ₂ a)) ∈ S := fun k a ↦ by
      cases k with
      | ofNat m =>
        refine ⟨Finsupp.single ((m + 1 : ℕ) : ℤ) a, 0, fun i _ ↦ i.elim0, ?_⟩
        ext
        · change W₁ * (W₁ ^ m * ρ₁ a) = toeplitzPoly ρ₁ W₁ (Finsupp.single _ a) + 0
          rw [add_zero, toeplitzPoly_def, Finsupp.sum_single_index (by simp), isoPow_ofNat,
            pow_succ', mul_assoc]
        · change W₂ * (W₂ ^ m * ρ₂ a) = toeplitzPoly ρ₂ W₂ (Finsupp.single _ a) + 0
          rw [add_zero, toeplitzPoly_def, Finsupp.sum_single_index (by simp), isoPow_ofNat,
            pow_succ', mul_assoc]
      | negSucc m =>
        let M_m : Fin (m + 1) → Fin (m + 1) → A := fun i j ↦
          if i = ⟨0, Nat.zero_lt_succ m⟩ ∧ j = ⟨m, Nat.lt_succ_self m⟩ then
            -autZp α (-(m : ℤ)) a
          else 0
        refine ⟨Finsupp.single (-(m : ℤ)) a, m + 1, M_m, ?_⟩
        ext
        · exact mul_iso_monomial_neg α ρ₁ W₁ hcov₁ m a
        · exact mul_iso_monomial_neg α ρ₂ W₂ hcov₂ m a
    have hpoly_W : (W₁ * toeplitzPoly ρ₁ W₁ c, W₂ * toeplitzPoly ρ₂ W₂ c) ∈ S := by
      have hsum : ∀ s : Finset ℤ,
          (∑ k ∈ s, W₁ * (isoPow W₁ k * ρ₁ (c k)),
            ∑ k ∈ s, W₂ * (isoPow W₂ k * ρ₂ (c k))) ∈ S := fun s ↦ by
        induction s using Finset.cons_induction with
        | empty =>
          simpa only [Finset.sum_empty, Prod.mk_zero_zero] using hzero_S
        | cons k s hk ih =>
          simpa only [Finset.sum_cons, Prod.mk_add_mk] using hadd_S (hmon_W k (c k)) ih
      simpa only [toeplitzPoly_def, Finsupp.sum, Finset.mul_sum] using hsum c.support
    have hadd := hadd_S hpoly_W hcomp_W
    have heq : (W₁, W₂) * elem c N M =
        (W₁ * toeplitzPoly ρ₁ W₁ c, W₂ * toeplitzPoly ρ₂ W₂ c) +
          (W₁ * toeplitzCompact ρ₁ W₁ N M, W₂ * toeplitzCompact ρ₂ W₂ N M) := by
      ext <;> simp [elem, mul_add]
    rw [heq]; exact hadd
  have hmul_starW : ∀ {p : B₁ × B₂}, p ∈ S → (star W₁, star W₂) * p ∈ S := by
    rintro _ ⟨c, N, M, rfl⟩
    have hcomp_sW : (star W₁ * toeplitzCompact ρ₁ W₁ N M,
        star W₂ * toeplitzCompact ρ₂ W₂ N M) ∈ S := by
      let M' : Fin N → Fin N → A := fun i j ↦
        if hi : i.val + 1 < N then M ⟨i.val + 1, hi⟩ j else 0
      refine ⟨0, N, M', ?_⟩
      ext
      · exact mul_star_iso_toeplitzCompact α ρ₁ W₁ hW₁ hcov₁ N M
      · exact mul_star_iso_toeplitzCompact α ρ₂ W₂ hW₂ hcov₂ N M
    have hmon_sW : ∀ (k : ℤ) (a : A),
        (star W₁ * (isoPow W₁ k * ρ₁ a), star W₂ * (isoPow W₂ k * ρ₂ a)) ∈ S := fun k a ↦ by
      refine ⟨Finsupp.single (k - 1) a, 0, fun i _ ↦ i.elim0, ?_⟩
      ext
      · exact mul_star_iso_monomial ρ₁ W₁ hW₁ k a
      · exact mul_star_iso_monomial ρ₂ W₂ hW₂ k a
    have hpoly_sW : (star W₁ * toeplitzPoly ρ₁ W₁ c, star W₂ * toeplitzPoly ρ₂ W₂ c) ∈ S := by
      have hsum : ∀ s : Finset ℤ,
          (∑ k ∈ s, star W₁ * (isoPow W₁ k * ρ₁ (c k)),
            ∑ k ∈ s, star W₂ * (isoPow W₂ k * ρ₂ (c k))) ∈ S := fun s ↦ by
        induction s using Finset.cons_induction with
        | empty =>
          simpa only [Finset.sum_empty, Prod.mk_zero_zero] using hzero_S
        | cons k s hk ih =>
          simpa only [Finset.sum_cons, Prod.mk_add_mk] using hadd_S (hmon_sW k (c k)) ih
      simpa only [toeplitzPoly_def, Finsupp.sum, Finset.mul_sum] using hsum c.support
    have hadd := hadd_S hpoly_sW hcomp_sW
    have heq : (star W₁, star W₂) * elem c N M =
        (star W₁ * toeplitzPoly ρ₁ W₁ c, star W₂ * toeplitzPoly ρ₂ W₂ c) +
          (star W₁ * toeplitzCompact ρ₁ W₁ N M, star W₂ * toeplitzCompact ρ₂ W₂ N M) := by
      ext <;> simp [elem, mul_add]
    rw [heq]; exact hadd
  let A_left : StarSubalgebra ℂ (B₁ × B₂) :=
    { carrier := {g | g ∈ S ∧ ∀ y ∈ S, g * y ∈ S ∧ star g * y ∈ S}
      one_mem' := ⟨hone_S, fun y hy ↦
        ⟨by rw [one_mul]; exact hy, by rw [star_one, one_mul]; exact hy⟩⟩
      mul_mem' := fun {g₁ g₂} ⟨_, hg₁⟩ ⟨hg₂S, hg₂⟩ ↦
        ⟨(hg₁ g₂ hg₂S).1, fun y hy ↦
          ⟨by rw [mul_assoc]; exact (hg₁ _ (hg₂ y hy).1).1,
            by rw [star_mul, mul_assoc]; exact (hg₂ _ (hg₁ y hy).2).2⟩⟩
      zero_mem' := ⟨hzero_S, fun _ _ ↦
        ⟨by rw [zero_mul]; exact hzero_S, by rw [star_zero, zero_mul]; exact hzero_S⟩⟩
      add_mem' := fun {g₁ g₂} ⟨hg₁S, hg₁⟩ ⟨hg₂S, hg₂⟩ ↦
        ⟨hadd_S hg₁S hg₂S, fun y hy ↦
          ⟨by rw [add_mul]; exact hadd_S (hg₁ y hy).1 (hg₂ y hy).1,
            by rw [star_add, add_mul]; exact hadd_S (hg₁ y hy).2 (hg₂ y hy).2⟩⟩
      algebraMap_mem' := fun z ↦
        ⟨by rw [Algebra.algebraMap_eq_smul_one]; exact hsmul_S z hone_S,
          fun y hy ↦
            ⟨by rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; exact hsmul_S z hy,
              by rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, smul_mul_assoc, one_mul]
                 exact hsmul_S (star z) hy⟩⟩
      star_mem' := fun {g} ⟨_, hg⟩ ↦
        ⟨by simpa using (hg 1 hone_S).2, fun y hy ↦ ⟨(hg y hy).2, by simpa using (hg y hy).1⟩⟩ }
  have hle : StarAlgebra.adjoin ℂ (Set.range (fun a : A ↦ (ρ₁ a, ρ₂ a)) ∪ {(W₁, W₂)}) ≤ A_left := by
    rw [StarAlgebra.adjoin_le_iff]
    rintro p (⟨a, rfl⟩ | rfl)
    · refine ⟨by simpa using hmul_base a hone_S, fun y hy ↦ ⟨hmul_base a hy, ?_⟩⟩
      have hst : star (ρ₁ a, ρ₂ a) = (ρ₁ (star a), ρ₂ (star a)) := by
        ext <;> simp [map_star]
      rw [hst]; exact hmul_base (star a) hy
    · exact ⟨by simpa using hmul_W hone_S, fun y hy ↦ ⟨hmul_W hy, hmul_starW hy⟩⟩
  intro x hx
  exact (hle hx).1

private lemma liftRep_graph_bound {H K A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [CStarAlgebra A] {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π)
    (α : A ≃⋆ₐ[ℂ] A) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (W : K →L[ℂ] K)
    (hW : star W * W = 1) (hcov : ∀ a, W * ρ a = ρ (α a) * W)
    {p : PVToeplitz π α × (K →L[ℂ] K)}
    (hp : p ∈ (StarAlgebra.adjoin ℂ
      (Set.range (fun a : A ↦ (PVToeplitz.baseIncl π α a, ρ a)) ∪
        {(PVToeplitz.iso π α, W)})).topologicalClosure) :
    ‖p.2‖ ≤ ‖p.1‖ := by
  have hcl : IsClosed {q : PVToeplitz π α × (K →L[ℂ] K) | ‖q.2‖ ≤ ‖q.1‖} :=
    isClosed_le (continuous_norm.comp continuous_snd) (continuous_norm.comp continuous_fst)
  refine closure_minimal (fun q hq ↦ ?_) hcl hp
  obtain ⟨c, N, M, rfl⟩ := toeplitzNormalForm_closed_left_mul α
    (PVToeplitz.baseIncl π α) (PVToeplitz.iso π α) (PVToeplitz.star_iso_mul_iso π α)
    (PVToeplitz.iso_mul_baseIncl π α) ρ W hW hcov q hq
  exact norm_toeplitzElem_le hπ α ρ W hW hcov c N M

private lemma liftRep_graph_fst_dense {H K A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [CStarAlgebra A] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (α : A ≃⋆ₐ[ℂ] A) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (W : K →L[ℂ] K) :
    Dense (Prod.fst '' ((StarAlgebra.adjoin ℂ
      (Set.range (fun a : A ↦ (PVToeplitz.baseIncl π α a, ρ a)) ∪
        {(PVToeplitz.iso π α, W)}) :
      StarSubalgebra ℂ (PVToeplitz π α × (K →L[ℂ] K))) :
      Set (PVToeplitz π α × (K →L[ℂ] K)))) := by
  let G : Set (PVToeplitz π α × (K →L[ℂ] K)) :=
    Set.range (fun a : A ↦ (PVToeplitz.baseIncl π α a, ρ a)) ∪ {(PVToeplitz.iso π α, W)}
  let Γ : StarSubalgebra ℂ (PVToeplitz π α × (K →L[ℂ] K)) := StarAlgebra.adjoin ℂ G
  have hbase_mem : ∀ a : A, (PVToeplitz.baseIncl π α a, ρ a) ∈ Γ := fun a ↦
    StarAlgebra.subset_adjoin ℂ G (Set.mem_union_left _ ⟨a, rfl⟩)
  have hiso_mem : (PVToeplitz.iso π α, W) ∈ Γ :=
    StarAlgebra.subset_adjoin ℂ G (Set.mem_union_right _ rfl)
  have hpair_mul : ∀ {x₁ x₂ : PVToeplitz π α} {y₁ y₂ : K →L[ℂ] K},
      (x₁, y₁) ∈ Γ → (x₂, y₂) ∈ Γ → (x₁ * x₂, y₁ * y₂) ∈ Γ := fun h₁ h₂ ↦
    mul_mem h₁ h₂
  have hpair_add : ∀ {x₁ x₂ : PVToeplitz π α} {y₁ y₂ : K →L[ℂ] K},
      (x₁, y₁) ∈ Γ → (x₂, y₂) ∈ Γ → (x₁ + x₂, y₁ + y₂) ∈ Γ := fun h₁ h₂ ↦
    add_mem h₁ h₂
  have hpair_sub : ∀ {x₁ x₂ : PVToeplitz π α} {y₁ y₂ : K →L[ℂ] K},
      (x₁, y₁) ∈ Γ → (x₂, y₂) ∈ Γ → (x₁ - x₂, y₁ - y₂) ∈ Γ := fun h₁ h₂ ↦
    sub_mem h₁ h₂
  have hpair_star : ∀ {x : PVToeplitz π α} {y : K →L[ℂ] K},
      (x, y) ∈ Γ → (star x, star y) ∈ Γ := fun h ↦
    star_mem h
  have hpair_one : ((1 : PVToeplitz π α), (1 : K →L[ℂ] K)) ∈ Γ := one_mem Γ
  have hpair_pow : ∀ {x : PVToeplitz π α} {y : K →L[ℂ] K} (m : ℕ),
      (x, y) ∈ Γ → (x ^ m, y ^ m) ∈ Γ := fun m h ↦ by
    induction m with
    | zero => simpa only [pow_zero] using hpair_one
    | succ m ih => simpa only [pow_succ] using hpair_mul ih h
  have hpow_mem : ∀ k : ℤ, (isoPow (PVToeplitz.iso π α) k, isoPow W k) ∈ Γ := fun k ↦ by
    cases k with
    | ofNat m => exact hpair_pow m hiso_mem
    | negSucc m => exact hpair_pow (m + 1) (hpair_star hiso_mem)
  have hsum_pair : ∀ {ι : Type} (s : Finset ι) (f : ι → PVToeplitz π α)
      (g : ι → (K →L[ℂ] K)), (∀ i ∈ s, (f i, g i) ∈ Γ) →
      (∑ i ∈ s, f i, ∑ i ∈ s, g i) ∈ Γ := fun s f g hfg ↦ by
    induction s using Finset.cons_induction with
    | empty =>
      have h0 : ((0 : PVToeplitz π α), (0 : K →L[ℂ] K)) ∈ Γ := zero_mem Γ
      simpa only [Finset.sum_empty] using h0
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact hpair_add (hfg a (Finset.mem_cons_self a s))
        (ih fun i hi ↦ hfg i (Finset.mem_cons_of_mem hi))
  have hsub : {x : PVToeplitz π α | ∃ c N M,
      x = toeplitzPoly (PVToeplitz.baseIncl π α) (PVToeplitz.iso π α) c +
        toeplitzCompact (PVToeplitz.baseIncl π α) (PVToeplitz.iso π α) N M} ⊆
      Prod.fst '' (Γ : Set (PVToeplitz π α × (K →L[ℂ] K))) := by
    rintro _ ⟨c, N, M, rfl⟩
    refine ⟨(toeplitzPoly (PVToeplitz.baseIncl π α) (PVToeplitz.iso π α) c +
        toeplitzCompact (PVToeplitz.baseIncl π α) (PVToeplitz.iso π α) N M,
      toeplitzPoly ρ W c + toeplitzCompact ρ W N M), ?_, rfl⟩
    have hpoly_mem : (toeplitzPoly (PVToeplitz.baseIncl π α) (PVToeplitz.iso π α) c,
        toeplitzPoly ρ W c) ∈ Γ := by
      simp only [toeplitzPoly_def, Finsupp.sum]
      exact hsum_pair c.support
        (fun k ↦ isoPow (PVToeplitz.iso π α) k * PVToeplitz.baseIncl π α (c k))
        (fun k ↦ isoPow W k * ρ (c k)) fun k _ ↦ hpair_mul (hpow_mem k) (hbase_mem (c k))
    have hP : (1 - PVToeplitz.iso π α * star (PVToeplitz.iso π α), 1 - W * star W) ∈ Γ :=
      hpair_sub hpair_one (hpair_mul hiso_mem (hpair_star hiso_mem))
    have hcomp_mem : (toeplitzCompact (PVToeplitz.baseIncl π α) (PVToeplitz.iso π α) N M,
        toeplitzCompact ρ W N M) ∈ Γ := by
      simp only [toeplitzCompact_def]
      let f : Fin N → Fin N → PVToeplitz π α := fun i j ↦
        PVToeplitz.iso π α ^ i.val * PVToeplitz.baseIncl π α (M i j) *
          (1 - PVToeplitz.iso π α * star (PVToeplitz.iso π α)) * star (PVToeplitz.iso π α) ^ j.val
      let g : Fin N → Fin N → (K →L[ℂ] K) := fun i j ↦
        W ^ i.val * ρ (M i j) * (1 - W * star W) * star W ^ j.val
      change (∑ i : Fin N, ∑ j : Fin N, f i j, ∑ i : Fin N, ∑ j : Fin N, g i j) ∈ Γ
      exact hsum_pair Finset.univ (fun i ↦ ∑ j : Fin N, f i j) (fun i ↦ ∑ j : Fin N, g i j)
        fun i _ ↦ hsum_pair Finset.univ (f i) (g i) fun j _ ↦
          hpair_mul (hpair_mul (hpair_mul (hpair_pow i.val hiso_mem) (hbase_mem (M i j))) hP)
            (hpair_pow j.val (hpair_star hiso_mem))
    exact hpair_add hpoly_mem hcomp_mem
  exact (dense_toeplitzNormalForm π α).mono hsub

/-- Existence of a graph-closure image `T : K →L[ℂ] K` for every `x : PVToeplitz π α` under an
isometric covariant representation `(ρ, W)`. -/
lemma liftRep_exists {H K A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [CStarAlgebra A] {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π)
    (α : A ≃⋆ₐ[ℂ] A) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (W : K →L[ℂ] K)
    (hW : star W * W = 1) (hcov : ∀ a, W * ρ a = ρ (α a) * W) (x : PVToeplitz π α) :
    ∃ T : K →L[ℂ] K, (x, T) ∈ (StarAlgebra.adjoin ℂ
      (Set.range (fun a : A ↦ (PVToeplitz.baseIncl π α a, ρ a)) ∪
        {(PVToeplitz.iso π α, W)})).topologicalClosure := by
  let G : Set (PVToeplitz π α × (K →L[ℂ] K)) :=
    Set.range (fun a : A ↦ (PVToeplitz.baseIncl π α a, ρ a)) ∪ {(PVToeplitz.iso π α, W)}
  let Γ : StarSubalgebra ℂ (PVToeplitz π α × (K →L[ℂ] K)) := StarAlgebra.adjoin ℂ G
  let Γcl : StarSubalgebra ℂ (PVToeplitz π α × (K →L[ℂ] K)) := Γ.topologicalClosure
  have hΓcl_bound : ∀ p ∈ Γcl, ‖p.2‖ ≤ ‖p.1‖ := fun _ hp ↦
    liftRep_graph_bound hπ α ρ W hW hcov hp
  have hΓ_fst_dense : Dense (Prod.fst '' (Γ : Set (PVToeplitz π α × (K →L[ℂ] K)))) :=
    liftRep_graph_fst_dense π α ρ W
  have hseq : ∀ n : ℕ, ∃ p : PVToeplitz π α × (K →L[ℂ] K),
      p ∈ Γ ∧ ‖p.1 - x‖ < 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨y, hy_ball, ⟨p, hpΓ, rfl⟩⟩ := Metric.dense_iff.mp hΓ_fst_dense x
      (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨p, hpΓ, by simpa only [Metric.mem_ball, dist_eq_norm] using hy_ball⟩
  choose p hpΓ hpx using hseq
  have htend_x : Filter.Tendsto (fun n : ℕ ↦ (p n).1) Filter.atTop (nhds x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    exact lt_trans (hpx n) (lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1))
      hN)
  have hcauchy_x : CauchySeq fun n ↦ (p n).1 := htend_x.cauchySeq
  have hcauchy_T : CauchySeq fun n ↦ (p n).2 := by
    rw [Metric.cauchySeq_iff] at hcauchy_x ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy_x ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hsub : p m - p n ∈ Γcl :=
      StarSubalgebra.le_topologicalClosure Γ (sub_mem (hpΓ m) (hpΓ n))
    calc ‖(p m).2 - (p n).2‖ ≤ ‖(p m).1 - (p n).1‖ := hΓcl_bound (p m - p n) hsub
      _ < ε := by simpa only [dist_eq_norm] using hN m hm n hn
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete hcauchy_T
  exact ⟨T, mem_closure_of_tendsto (htend_x.prodMk_nhds hT) (Filter.Eventually.of_forall hpΓ)⟩

/-- Uniqueness (single-valuedness) of the closed graph defining `PVToeplitz.liftRep`. -/
lemma liftRep_graph_unique {H K A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [CStarAlgebra A] {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π)
    (α : A ≃⋆ₐ[ℂ] A) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (W : K →L[ℂ] K)
    (hW : star W * W = 1) (hcov : ∀ a, W * ρ a = ρ (α a) * W)
    {x : PVToeplitz π α} {T₁ T₂ : K →L[ℂ] K}
    (h1 : (x, T₁) ∈ (StarAlgebra.adjoin ℂ
      (Set.range (fun a : A ↦ (PVToeplitz.baseIncl π α a, ρ a)) ∪
        {(PVToeplitz.iso π α, W)})).topologicalClosure)
    (h2 : (x, T₂) ∈ (StarAlgebra.adjoin ℂ
      (Set.range (fun a : A ↦ (PVToeplitz.baseIncl π α a, ρ a)) ∪
        {(PVToeplitz.iso π α, W)})).topologicalClosure) :
    T₁ = T₂ := by
  have hdiff : (0, T₁ - T₂) ∈ (StarAlgebra.adjoin ℂ
      (Set.range (fun a : A ↦ (PVToeplitz.baseIncl π α a, ρ a)) ∪
        {(PVToeplitz.iso π α, W)})).topologicalClosure := by
    simpa only [Prod.mk_sub_mk, sub_self] using sub_mem h1 h2
  have hle := liftRep_graph_bound hπ α ρ W hW hcov hdiff
  simp only [norm_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- Universal property of `PVToeplitz π α` into $\mathcal{B}(K)$ for any Hilbert space $K$,
unital $*$-representation $\rho : A \to \mathcal{B}(K)$, and isometry $W \in \mathcal{B}(K)$
satisfying $W \rho(a) = \rho(\alpha(a)) W$. -/
noncomputable def PVToeplitz.liftRep {H K A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [CStarAlgebra A] {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π)
    (α : A ≃⋆ₐ[ℂ] A) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (W : K →L[ℂ] K)
    (hW : star W * W = 1) (hcov : ∀ a, W * ρ a = ρ (α a) * W) :
    PVToeplitz π α →⋆ₐ[ℂ] (K →L[ℂ] K) :=
  let Γcl := (StarAlgebra.adjoin ℂ
    (Set.range (fun a : A ↦ (PVToeplitz.baseIncl π α a, ρ a)) ∪
      {(PVToeplitz.iso π α, W)})).topologicalClosure
  let toFun (x : PVToeplitz π α) : K →L[ℂ] K := (liftRep_exists hπ α ρ W hW hcov x).choose
  have hmem : ∀ x, (x, toFun x) ∈ Γcl := fun x ↦ (liftRep_exists hπ α ρ W hW hcov x).choose_spec
  { toFun := toFun
    map_one' := liftRep_graph_unique hπ α ρ W hW hcov (hmem 1) (one_mem Γcl)
    map_mul' := fun x y ↦
      liftRep_graph_unique hπ α ρ W hW hcov (hmem (x * y)) (mul_mem (hmem x) (hmem y))
    map_zero' := liftRep_graph_unique hπ α ρ W hW hcov (hmem 0) (zero_mem Γcl)
    map_add' := fun x y ↦
      liftRep_graph_unique hπ α ρ W hW hcov (hmem (x + y)) (add_mem (hmem x) (hmem y))
    commutes' := fun z ↦
      liftRep_graph_unique hπ α ρ W hW hcov (hmem (algebraMap ℂ _ z)) (algebraMap_mem Γcl z)
    map_star' := fun x ↦
      liftRep_graph_unique hπ α ρ W hW hcov (hmem (star x)) (star_mem (hmem x)) }

private lemma PVToeplitz.liftRep_mem_graph {H K A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [CStarAlgebra A] {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π)
    (α : A ≃⋆ₐ[ℂ] A) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (W : K →L[ℂ] K)
    (hW : star W * W = 1) (hcov : ∀ a, W * ρ a = ρ (α a) * W) (x : PVToeplitz π α) :
    (x, PVToeplitz.liftRep hπ α ρ W hW hcov x) ∈
      (StarAlgebra.adjoin ℂ
        (Set.range (fun a : A ↦ (PVToeplitz.baseIncl π α a, ρ a)) ∪
          {(PVToeplitz.iso π α, W)})).topologicalClosure :=
  (liftRep_exists hπ α ρ W hW hcov x).choose_spec

/-- `PVToeplitz.liftRep` maps `PVToeplitz.baseIncl π α a` to `ρ a`. -/
@[simp] lemma PVToeplitz.liftRep_baseIncl {H K A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [CStarAlgebra A] {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π)
    (α : A ≃⋆ₐ[ℂ] A) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (W : K →L[ℂ] K)
    (hW : star W * W = 1) (hcov : ∀ a, W * ρ a = ρ (α a) * W) (a : A) :
    PVToeplitz.liftRep hπ α ρ W hW hcov (PVToeplitz.baseIncl π α a) = ρ a := by
  let G : Set (PVToeplitz π α × (K →L[ℂ] K)) :=
    Set.range (fun b : A ↦ (PVToeplitz.baseIncl π α b, ρ b)) ∪ {(PVToeplitz.iso π α, W)}
  let Γ := StarAlgebra.adjoin ℂ G
  exact liftRep_graph_unique hπ α ρ W hW hcov
    (PVToeplitz.liftRep_mem_graph hπ α ρ W hW hcov (PVToeplitz.baseIncl π α a))
    (StarSubalgebra.le_topologicalClosure Γ
      (StarAlgebra.subset_adjoin ℂ G (Set.mem_union_left _ ⟨a, rfl⟩)))

/-- `PVToeplitz.liftRep` maps the generating isometry `PVToeplitz.iso π α` to `W`. -/
@[simp] lemma PVToeplitz.liftRep_iso {H K A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [CStarAlgebra A] {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π)
    (α : A ≃⋆ₐ[ℂ] A) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (W : K →L[ℂ] K)
    (hW : star W * W = 1) (hcov : ∀ a, W * ρ a = ρ (α a) * W) :
    PVToeplitz.liftRep hπ α ρ W hW hcov (PVToeplitz.iso π α) = W := by
  let G : Set (PVToeplitz π α × (K →L[ℂ] K)) :=
    Set.range (fun b : A ↦ (PVToeplitz.baseIncl π α b, ρ b)) ∪ {(PVToeplitz.iso π α, W)}
  let Γ := StarAlgebra.adjoin ℂ G
  exact liftRep_graph_unique hπ α ρ W hW hcov
    (PVToeplitz.liftRep_mem_graph hπ α ρ W hW hcov (PVToeplitz.iso π α))
    (StarSubalgebra.le_topologicalClosure Γ
      (StarAlgebra.subset_adjoin ℂ G (Set.mem_union_right _ rfl)))

/-- When `(ρ, W)` factors through an isometric representation `ιB : B →⋆ₐ[ℂ] (K →L[ℂ] K)`, the
image of `PVToeplitz.liftRep` lands inside `Set.range ιB`. -/
lemma PVToeplitz.liftRep_mem_range_isometry {H K A B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [CStarAlgebra A] [CStarAlgebra B]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A)
    (ιB : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (hιB : Isometry ιB)
    (ρ : A →⋆ₐ[ℂ] B) (W : B)
    (hW' : star (ιB W) * ιB W = 1)
    (hcov' : ∀ a, ιB W * (ιB.comp ρ) a = (ιB.comp ρ) (α a) * ιB W)
    (x : PVToeplitz π α) :
    PVToeplitz.liftRep hπ α (ιB.comp ρ) (ιB W) hW' hcov' x ∈ Set.range ιB := by
  let Φrep := PVToeplitz.liftRep hπ α (ιB.comp ρ) (ιB W) hW' hcov'
  have hpre : IsClosed (Φrep ⁻¹' Set.range ιB) :=
    hιB.isClosedEmbedding.isClosed_range.preimage (map_continuous Φrep)
  have hpow : ∀ k : ℤ, Φrep (isoPow (PVToeplitz.iso π α) k) = ιB (isoPow W k) := fun k ↦ by
    cases k with
    | ofNat m =>
      change Φrep (PVToeplitz.iso π α ^ m) = ιB (W ^ m)
      rw [map_pow, map_pow, PVToeplitz.liftRep_iso]
    | negSucc m =>
      change Φrep (star (PVToeplitz.iso π α) ^ (m + 1)) = ιB (star W ^ (m + 1))
      rw [map_pow, map_star, map_pow, map_star, PVToeplitz.liftRep_iso]
  refine closure_minimal (fun y hy ↦ ?_) hpre (dense_toeplitzNormalForm π α x)
  obtain ⟨c, N, M, rfl⟩ := hy
  refine ⟨toeplitzPoly ρ W c + toeplitzCompact ρ W N M, ?_⟩
  rw [map_add, map_add]
  congr 1
  · rw [toeplitzPoly_def, toeplitzPoly_def, Finsupp.sum, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by
      rw [map_mul, map_mul, hpow k, PVToeplitz.liftRep_baseIncl]; rfl
  · rw [toeplitzCompact_def, toeplitzCompact_def, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [Φrep]
    simp only [map_mul, map_sub, map_one, map_pow, map_star, PVToeplitz.liftRep_iso,
      PVToeplitz.liftRep_baseIncl]
    rfl

/-- Lift a covariant isometric representation into a unital $C^*$-algebra $B$ with an isometric
Hilbert-space representation `ιB`. -/
noncomputable def PVToeplitz.liftOfIsometry {H K A B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [CStarAlgebra A] [CStarAlgebra B]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A)
    (ιB : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (hιB : Isometry ιB)
    (ρ : A →⋆ₐ[ℂ] B) (W : B) (hW : star W * W = 1) (hcov : ∀ a, W * ρ a = ρ (α a) * W) :
    PVToeplitz π α →⋆ₐ[ℂ] B :=
  let hW' : star (ιB W) * ιB W = 1 := by rw [← map_star, ← map_mul, hW, map_one]
  let hcov' : ∀ a, ιB W * (ιB.comp ρ) a = (ιB.comp ρ) (α a) * ιB W := fun a ↦ by
    change ιB W * ιB (ρ a) = ιB (ρ (α a)) * ιB W
    rw [← map_mul, ← map_mul, hcov a]
  let Φrep := PVToeplitz.liftRep hπ α (ιB.comp ρ) (ιB W) hW' hcov'
  let toFun (x : PVToeplitz π α) : B :=
    (PVToeplitz.liftRep_mem_range_isometry hπ α ιB hιB ρ W hW' hcov' x).choose
  have hspec : ∀ x, ιB (toFun x) = Φrep x := fun x ↦
    (PVToeplitz.liftRep_mem_range_isometry hπ α ιB hιB ρ W hW' hcov' x).choose_spec
  { toFun := toFun
    map_one' := hιB.injective (by rw [hspec, map_one, map_one])
    map_mul' := fun x y ↦ hιB.injective (by rw [hspec, map_mul, map_mul ιB, hspec, hspec])
    map_zero' := hιB.injective (by rw [hspec, map_zero, map_zero])
    map_add' := fun x y ↦ hιB.injective (by rw [hspec, map_add, map_add ιB, hspec, hspec])
    commutes' := fun z ↦ hιB.injective (by
      have h1 : Φrep (algebraMap ℂ _ z) = algebraMap ℂ _ z := Φrep.commutes z
      have h2 : ιB (algebraMap ℂ B z) = algebraMap ℂ _ z := ιB.commutes z
      rw [hspec, h1, h2])
    map_star' := fun x ↦ hιB.injective (by rw [hspec, map_star, map_star ιB, hspec]) }

/-- `PVToeplitz.liftOfIsometry` maps `PVToeplitz.baseIncl π α a` to `ρ a`. -/
lemma PVToeplitz.liftOfIsometry_baseIncl {H K A B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [CStarAlgebra A] [CStarAlgebra B]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A)
    (ιB : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (hιB : Isometry ιB)
    (ρ : A →⋆ₐ[ℂ] B) (W : B) (hW : star W * W = 1) (hcov : ∀ a, W * ρ a = ρ (α a) * W) (a : A) :
    PVToeplitz.liftOfIsometry hπ α ιB hιB ρ W hW hcov (PVToeplitz.baseIncl π α a) = ρ a := by
  apply hιB.injective
  have hW' : star (ιB W) * ιB W = 1 := by rw [← map_star, ← map_mul, hW, map_one]
  have hcov' : ∀ x, ιB W * (ιB.comp ρ) x = (ιB.comp ρ) (α x) * ιB W := fun x ↦ by
    change ιB W * ιB (ρ x) = ιB (ρ (α x)) * ιB W; rw [← map_mul, ← map_mul, hcov x]
  exact (PVToeplitz.liftRep_mem_range_isometry hπ α ιB hιB ρ W hW' hcov'
    (PVToeplitz.baseIncl π α a)).choose_spec.trans
    (PVToeplitz.liftRep_baseIncl hπ α (ιB.comp ρ) (ιB W) hW' hcov' a)

/-- `PVToeplitz.liftOfIsometry` maps the generating isometry `PVToeplitz.iso π α` to `W`. -/
lemma PVToeplitz.liftOfIsometry_iso {H K A B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [CStarAlgebra A] [CStarAlgebra B]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A)
    (ιB : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (hιB : Isometry ιB)
    (ρ : A →⋆ₐ[ℂ] B) (W : B) (hW : star W * W = 1) (hcov : ∀ a, W * ρ a = ρ (α a) * W) :
    PVToeplitz.liftOfIsometry hπ α ιB hιB ρ W hW hcov (PVToeplitz.iso π α) = W := by
  apply hιB.injective
  have hW' : star (ιB W) * ιB W = 1 := by rw [← map_star, ← map_mul, hW, map_one]
  have hcov' : ∀ x, ιB W * (ιB.comp ρ) x = (ιB.comp ρ) (α x) * ιB W := fun x ↦ by
    change ιB W * ιB (ρ x) = ιB (ρ (α x)) * ιB W; rw [← map_mul, ← map_mul, hcov x]
  exact (PVToeplitz.liftRep_mem_range_isometry hπ α ιB hιB ρ W hW' hcov'
    (PVToeplitz.iso π α)).choose_spec.trans
    (PVToeplitz.liftRep_iso hπ α (ιB.comp ρ) (ιB W) hW' hcov')

/-- Canonical faithful Hilbert-space representation of any unital $C^*$-algebra `B` equipped with
its spectral order. -/
noncomputable def spectralGNSRep (B : Type*) [CStarAlgebra B] :=
  @unitalGelfandNaimarkRep B _ (CStarAlgebra.spectralOrder B) (CStarAlgebra.spectralOrderedRing B)

/-- The canonical spectral GNS representation `spectralGNSRep B` is an isometry. -/
lemma isometry_spectralGNSRep (B : Type*) [CStarAlgebra B] : Isometry (spectralGNSRep B) :=
  @isometry_unitalGelfandNaimarkRep B _ (CStarAlgebra.spectralOrder B)
    (CStarAlgebra.spectralOrderedRing B)

/-- **Full universal property of `PVToeplitz π α`**: for ANY unital $C^*$-algebra $B$,
unital $*$-homomorphism $\rho : A \to B$, and isometry $W \in B$ ($W^* W = 1$) with
$W \rho(a) = \rho(\alpha(a)) W$, there is a unique unital $*$-homomorphism
$\Phi : \mathcal{T}(A, \alpha) \to B$ sending `baseIncl a ↦ ρ a` and `iso ↦ W`. -/
noncomputable def PVToeplitz.lift {H A B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [CStarAlgebra A] [CStarAlgebra B]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A)
    (ρ : A →⋆ₐ[ℂ] B) (W : B) (hW : star W * W = 1) (hcov : ∀ a, W * ρ a = ρ (α a) * W) :
    PVToeplitz π α →⋆ₐ[ℂ] B :=
  PVToeplitz.liftOfIsometry hπ α (spectralGNSRep B) (isometry_spectralGNSRep B) ρ W hW hcov

/-- `PVToeplitz.lift` maps `PVToeplitz.baseIncl π α a` to `ρ a`. -/
@[simp] lemma PVToeplitz.lift_baseIncl {H A B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [CStarAlgebra A] [CStarAlgebra B]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A)
    (ρ : A →⋆ₐ[ℂ] B) (W : B) (hW : star W * W = 1) (hcov : ∀ a, W * ρ a = ρ (α a) * W) (a : A) :
    PVToeplitz.lift hπ α ρ W hW hcov (PVToeplitz.baseIncl π α a) = ρ a :=
  PVToeplitz.liftOfIsometry_baseIncl hπ α (spectralGNSRep B) (isometry_spectralGNSRep B)
    ρ W hW hcov a

/-- `PVToeplitz.lift` maps the generating isometry `PVToeplitz.iso π α` to `W`. -/
@[simp] lemma PVToeplitz.lift_iso {H A B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [CStarAlgebra A] [CStarAlgebra B]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A)
    (ρ : A →⋆ₐ[ℂ] B) (W : B) (hW : star W * W = 1) (hcov : ∀ a, W * ρ a = ρ (α a) * W) :
    PVToeplitz.lift hπ α ρ W hW hcov (PVToeplitz.iso π α) = W :=
  PVToeplitz.liftOfIsometry_iso hπ α (spectralGNSRep B) (isometry_spectralGNSRep B) ρ W hW hcov

private lemma continuous_sum_finset_pv {ι X B : Type*} [TopologicalSpace X]
    [NormedAddCommGroup B] (s : Finset ι) (g : ι → X → B)
    (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous fun t ↦ ∑ i ∈ s, g i t := by
  induction s using Finset.cons_induction with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact Continuous.add (hg a (Finset.mem_cons_self a s))
      (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

/-- Pointwise continuity of a continuous family of `PVToeplitz.lift` homomorphisms. -/
theorem PVToeplitz.continuous_lift {H A B X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [CStarAlgebra A] [CStarAlgebra B] [TopologicalSpace X]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A)
    (ρ : X → (A →⋆ₐ[ℂ] B)) (W : X → B)
    (hW : ∀ t, star (W t) * W t = 1)
    (hcov : ∀ t a, W t * ρ t a = ρ t (α a) * W t)
    (hρ_cont : ∀ a, Continuous fun t ↦ ρ t a) (hW_cont : Continuous W)
    (x : PVToeplitz π α) :
    Continuous fun t ↦ PVToeplitz.lift hπ α (ρ t) (W t) (hW t) (hcov t) x := by
  let Φ (t : X) := PVToeplitz.lift hπ α (ρ t) (W t) (hW t) (hcov t)
  have hWpow_cont : ∀ k : ℤ, Continuous fun t ↦ isoPow (W t) k := fun k ↦ by
    cases k with
    | ofNat m => exact hW_cont.pow m
    | negSucc m => exact (continuous_star.comp hW_cont).pow (m + 1)
  have hΦ_pow : ∀ (t : X) (k : ℤ), Φ t (isoPow (PVToeplitz.iso π α) k) = isoPow (W t) k := by
    intro t k
    cases k with
    | ofNat m =>
      change Φ t (PVToeplitz.iso π α ^ m) = W t ^ m
      rw [map_pow, PVToeplitz.lift_iso]
    | negSucc m =>
      change Φ t (star (PVToeplitz.iso π α) ^ (m + 1)) = star (W t) ^ (m + 1)
      rw [map_pow, map_star, PVToeplitz.lift_iso]
  have hnorm_cont : ∀ (c : ℤ →₀ A) (N : ℕ) (M : Fin N → Fin N → A),
      Continuous fun t ↦ Φ t (toeplitzPoly (PVToeplitz.baseIncl π α) (PVToeplitz.iso π α) c +
        toeplitzCompact (PVToeplitz.baseIncl π α) (PVToeplitz.iso π α) N M) := fun c N M ↦ by
    have heq : (fun t ↦ Φ t (toeplitzPoly (PVToeplitz.baseIncl π α) (PVToeplitz.iso π α) c +
        toeplitzCompact (PVToeplitz.baseIncl π α) (PVToeplitz.iso π α) N M)) =
        fun t ↦ (∑ k ∈ c.support, isoPow (W t) k * ρ t (c k)) +
          ∑ i : Fin N, ∑ j : Fin N,
            W t ^ i.val * ρ t (M i j) * (1 - W t * star (W t)) * star (W t) ^ j.val := by
      funext t
      rw [map_add, toeplitzPoly_def, Finsupp.sum, map_sum, toeplitzCompact_def, map_sum]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, hΦ_pow, PVToeplitz.lift_baseIncl]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [Φ]
          simp only [map_mul, map_sub, map_one, map_pow, map_star, PVToeplitz.lift_iso,
            PVToeplitz.lift_baseIncl]
    rw [heq]
    refine Continuous.add
      (continuous_sum_finset_pv _ _ fun k _ ↦ (hWpow_cont k).mul (hρ_cont (c k))) ?_
    exact continuous_sum_finset_pv _ _ fun i _ ↦ continuous_sum_finset_pv _ _ fun j _ ↦
      (((hW_cont.pow i.val).mul (hρ_cont (M i j))).mul
        (continuous_const.sub (hW_cont.mul (continuous_star.comp hW_cont)))).mul
        ((continuous_star.comp hW_cont).pow j.val)
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨y, hy_ball, ⟨c, N, M, rfl⟩⟩ := Metric.dense_iff.mp (dense_toeplitzNormalForm π α)
    x (ε / 3) (by positivity)
  have hy_norm : ‖(toeplitzPoly (PVToeplitz.baseIncl π α) (PVToeplitz.iso π α) c +
      toeplitzCompact (PVToeplitz.baseIncl π α) (PVToeplitz.iso π α) N M) - x‖ < ε / 3 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hy_ball
  let z := toeplitzPoly (PVToeplitz.baseIncl π α) (PVToeplitz.iso π α) c +
    toeplitzCompact (PVToeplitz.baseIncl π α) (PVToeplitz.iso π α) N M
  have hcont_z := Metric.continuousAt_iff'.mp ((hnorm_cont c N M).continuousAt (x := t₀))
    (ε / 3) (by positivity)
  refine hcont_z.mono fun t ht ↦ ?_
  rw [dist_eq_norm] at ht ⊢
  have hsplit : Φ t x - Φ t₀ x = Φ t (x - z) + (Φ t z - Φ t₀ z) + Φ t₀ (z - x) := by
    simp only [map_sub]; abel
  have h1 : ‖Φ t (x - z)‖ < ε / 3 :=
    lt_of_le_of_lt ((NonUnitalStarAlgHom.norm_apply_le _ _).trans_eq (norm_sub_rev _ _)) hy_norm
  have h3 : ‖Φ t₀ (z - x)‖ < ε / 3 :=
    lt_of_le_of_lt (NonUnitalStarAlgHom.norm_apply_le _ _) hy_norm
  have htri1 : ‖Φ t x - Φ t₀ x‖ ≤ ‖Φ t (x - z) + (Φ t z - Φ t₀ z)‖ + ‖Φ t₀ (z - x)‖ := by
    rw [hsplit]; exact norm_add_le _ _
  have htri2 := norm_add_le (Φ t (x - z)) (Φ t z - Φ t₀ z)
  linarith

/-- Shift endomorphism $\gamma : \mathcal{T}(A, \alpha) \to_{\star a} \mathcal{T}(A, \alpha)$
sending $\iota(a) \mapsto \iota(\alpha^{-1}(a))$ and $V \mapsto V$. -/
noncomputable def PVToeplitz.shiftAut {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A) :
    PVToeplitz π α →⋆ₐ[ℂ] PVToeplitz π α :=
  PVToeplitz.lift hπ α ((PVToeplitz.baseIncl π α).comp α.symm.toStarAlgHom) (PVToeplitz.iso π α)
    (PVToeplitz.star_iso_mul_iso π α) fun a ↦ by
      change PVToeplitz.iso π α * PVToeplitz.baseIncl π α (α.symm a) =
        PVToeplitz.baseIncl π α (α.symm (α a)) * PVToeplitz.iso π α
      rw [PVToeplitz.iso_mul_baseIncl, α.apply_symm_apply, α.symm_apply_apply]

/-- `PVToeplitz.shiftAut` acts on `PVToeplitz.baseIncl π α a` by `α.symm`. -/
@[simp] lemma PVToeplitz.shiftAut_baseIncl {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A) (a : A) :
    PVToeplitz.shiftAut hπ α (PVToeplitz.baseIncl π α a) =
      PVToeplitz.baseIncl π α (α.symm a) :=
  PVToeplitz.lift_baseIncl hπ α _ _ _ _ a

/-- `PVToeplitz.shiftAut` fixes the generating isometry `PVToeplitz.iso π α`. -/
@[simp] lemma PVToeplitz.shiftAut_iso {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A) :
    PVToeplitz.shiftAut hπ α (PVToeplitz.iso π α) = PVToeplitz.iso π α :=
  PVToeplitz.lift_iso hπ α _ _ _ _

/-- Corner shift endomorphism $\beta_1(x) = V \gamma(x) V^*$ on $\mathcal{T}(A, \alpha)$. -/
noncomputable def PVToeplitz.beta1 {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A) :
    PVToeplitz π α →⋆ₙₐ[ℂ] PVToeplitz π α where
  toFun x := PVToeplitz.iso π α * PVToeplitz.shiftAut hπ α x * star (PVToeplitz.iso π α)
  map_zero' := by simp
  map_add' x y := by rw [map_add]; noncomm_ring
  map_smul' c x := by simp
  map_mul' x y := by
    rw [map_mul]
    calc PVToeplitz.iso π α * (PVToeplitz.shiftAut hπ α x * PVToeplitz.shiftAut hπ α y) *
            star (PVToeplitz.iso π α)
        = (PVToeplitz.iso π α * PVToeplitz.shiftAut hπ α x) * 1 *
            (PVToeplitz.shiftAut hπ α y * star (PVToeplitz.iso π α)) := by noncomm_ring
      _ = (PVToeplitz.iso π α * PVToeplitz.shiftAut hπ α x) *
            (star (PVToeplitz.iso π α) * PVToeplitz.iso π α) *
            (PVToeplitz.shiftAut hπ α y * star (PVToeplitz.iso π α)) := by
            rw [PVToeplitz.star_iso_mul_iso]
      _ = (PVToeplitz.iso π α * PVToeplitz.shiftAut hπ α x * star (PVToeplitz.iso π α)) *
            (PVToeplitz.iso π α * PVToeplitz.shiftAut hπ α y * star (PVToeplitz.iso π α)) := by
            noncomm_ring
  map_star' x := by rw [map_star, star_mul, star_mul, star_star, mul_assoc]

/-- The corner shift endomorphism `PVToeplitz.beta1` preserves the symbol quotient
`PVToeplitz.sym`. -/
lemma PVToeplitz.sym_beta1 {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A)
    (x : PVToeplitz π α) :
    PVToeplitz.sym π α (PVToeplitz.beta1 hπ α x) = PVToeplitz.sym π α x := by
  let ψ : PVToeplitz π α →⋆ₐ[ℂ] CrossedProductZ π α :=
    { toFun := fun y ↦ PVToeplitz.sym π α (PVToeplitz.beta1 hπ α y)
      map_one' := by
        change PVToeplitz.sym π α
          (PVToeplitz.iso π α * PVToeplitz.shiftAut hπ α 1 * star (PVToeplitz.iso π α)) = 1
        simp only [map_one, mul_one, PVToeplitz.sym_mul, PVToeplitz.sym_star, PVToeplitz.sym_iso,
          Unitary.mul_star_self_of_mem (CrossedProductZ.shift π α).property]
      map_mul' := fun y z ↦ by rw [map_mul, PVToeplitz.sym_mul]
      map_zero' := by rw [map_zero, PVToeplitz.sym_zero]
      map_add' := fun y z ↦ by rw [map_add, PVToeplitz.sym_add]
      commutes' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, PVToeplitz.sym_smul]
        change c • PVToeplitz.sym π α
          (PVToeplitz.iso π α * PVToeplitz.shiftAut hπ α 1 * star (PVToeplitz.iso π α)) = _
        simp only [map_one, mul_one, PVToeplitz.sym_mul, PVToeplitz.sym_star, PVToeplitz.sym_iso,
          Unitary.mul_star_self_of_mem (CrossedProductZ.shift π α).property,
          Algebra.algebraMap_eq_smul_one]
      map_star' := fun y ↦ by rw [map_star, PVToeplitz.sym_star] }
  have h : ψ = PVToeplitz.symHom π α := PVToeplitz.ext_of_generators π α
    (fun a ↦ by
      change PVToeplitz.sym π α
        (PVToeplitz.iso π α * PVToeplitz.shiftAut hπ α (PVToeplitz.baseIncl π α a) *
          star (PVToeplitz.iso π α)) = CrossedProductZ.incl π α a
      rw [PVToeplitz.shiftAut_baseIncl, PVToeplitz.iso_mul_baseIncl, α.apply_symm_apply]
      simp only [PVToeplitz.sym_mul, PVToeplitz.sym_star, PVToeplitz.sym_baseIncl,
        PVToeplitz.sym_iso, mul_assoc,
        Unitary.mul_star_self_of_mem (CrossedProductZ.shift π α).property, mul_one])
    (by
      change PVToeplitz.sym π α
        (PVToeplitz.iso π α * PVToeplitz.shiftAut hπ α (PVToeplitz.iso π α) *
          star (PVToeplitz.iso π α)) = (CrossedProductZ.shift π α : CrossedProductZ π α)
      rw [PVToeplitz.shiftAut_iso]
      simp only [PVToeplitz.sym_mul, PVToeplitz.sym_star, PVToeplitz.sym_iso, mul_assoc,
        Unitary.mul_star_self_of_mem (CrossedProductZ.shift π α).property, mul_one])
  exact DFunLike.congr_fun h x

/-- Orthogonal decomposition of `PVToeplitz.baseIncl π α a` into the top-left compact corner plus
`PVToeplitz.beta1 hπ α (PVToeplitz.baseIncl π α a)`. -/
lemma PVToeplitz.baseIncl_eq_compactTopLeft_add_beta1 {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A) (a : A) :
    PVToeplitz.baseIncl π α a =
      PVToeplitz.incl π α (compactTopLeft (toNonUnitalRep π) a) +
        PVToeplitz.beta1 hπ α (PVToeplitz.baseIncl π α a) := by
  rw [← PVToeplitz.baseIncl_mul_proj_eq_compactTopLeft]
  change PVToeplitz.baseIncl π α a =
    PVToeplitz.baseIncl π α a * (1 - PVToeplitz.iso π α * star (PVToeplitz.iso π α)) +
      PVToeplitz.iso π α * PVToeplitz.shiftAut hπ α (PVToeplitz.baseIncl π α a) *
        star (PVToeplitz.iso π α)
  rw [PVToeplitz.shiftAut_baseIncl, PVToeplitz.iso_mul_baseIncl, α.apply_symm_apply]
  noncomm_ring

/-- Orthogonality between the top-left compact ideal corner and the image of `PVToeplitz.beta1`. -/
lemma PVToeplitz.compactTopLeft_mul_beta1 {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A)
    (a : A) (x : PVToeplitz π α) :
    PVToeplitz.incl π α (compactTopLeft (toNonUnitalRep π) a) *
      PVToeplitz.beta1 hπ α x = 0 := by
  rw [← PVToeplitz.baseIncl_mul_proj_eq_compactTopLeft]
  change (PVToeplitz.baseIncl π α a * (1 - PVToeplitz.iso π α * star (PVToeplitz.iso π α))) *
    (PVToeplitz.iso π α * PVToeplitz.shiftAut hπ α x * star (PVToeplitz.iso π α)) = 0
  have hPV : (1 - PVToeplitz.iso π α * star (PVToeplitz.iso π α)) * PVToeplitz.iso π α = 0 := by
    rw [sub_mul, one_mul, mul_assoc, PVToeplitz.star_iso_mul_iso, mul_one, sub_self]
  calc PVToeplitz.baseIncl π α a * (1 - PVToeplitz.iso π α * star (PVToeplitz.iso π α)) *
          (PVToeplitz.iso π α * PVToeplitz.shiftAut hπ α x * star (PVToeplitz.iso π α))
      = PVToeplitz.baseIncl π α a *
          ((1 - PVToeplitz.iso π α * star (PVToeplitz.iso π α)) * PVToeplitz.iso π α) *
          PVToeplitz.shiftAut hπ α x * star (PVToeplitz.iso π α) := by noncomm_ring
    _ = 0 := by rw [hPV, mul_zero, zero_mul, zero_mul]

end PVUniversal

end CStarAlgebra
