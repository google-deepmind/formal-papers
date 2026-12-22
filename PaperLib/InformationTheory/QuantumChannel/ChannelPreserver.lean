module

public import PaperLib.InformationTheory.QuantumChannel.Defs

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Rank-One Uniform-Noise Preservers and Depolarizing Characterizations

Linear-algebraic rigidity for operators and quantum superoperators that preserve uniform noise on
rank-one projections and sharp projective measurements.

## Main declarations

- `LinearMap.eq_const_smul_of_forall_apply_eq_smul`: a linear endomorphism sending every nonzero
  vector to a scalar multiple of itself is a global scalar multiple of the identity.
- `Matrix.eq_depolarizingMap_of_forall_adjointMap_ketBraProj`: any `ℂ`-linear endomorphism of
  `Matrix n n ℂ` whose Hilbert–Schmidt adjoint maps every rank-one projection `ketBraProj v` to a
  uniformly noisy version `s • ketBraProj v + ((1 - s) / |n|) • 1` is a depolarizing map.
- `Matrix.partialTrace_depolarizing_iff`,
  `Matrix.isQuantumChannel_partialTrace_depolarizing_iff`,
  `Matrix.isQuantumChannel_partialTrace_eq_depolarizingMap_iff`: a bipartite cloning channel yields
  uniformly noisy marginals (or an approximate joint POVM) for every pair of sharp POVMs iff its
  partial traces are depolarizing channels.
- `Matrix.isQuantumInstrument_sum_depolarizing_iff`,
  `Matrix.isQuantumInstrument_sum_eq_depolarizingMap_iff`: a quantum instrument implementing a
  uniformly noisy version of `Q` yields an approximate joint POVM for every sharp target POVM `P`
  iff its total channel is a depolarizing channel.

## References

* C. Carmeli, T. Heinosaari, A. Toigo, *Postponing the choice: advantage of deferred
  measurements in quantum information processing*, arXiv:2502.19871 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate InnerProductSpace Kronecker MatrixOrder

namespace LinearMap

/-- **Pointwise scalar linear endomorphisms**: if `T : V →ₗ[𝕜] V` satisfies `T v = c(v) • v` for
every nonzero `v : V`, then `T` is a global scalar multiple `c₀ • id` of the identity. -/
theorem eq_const_smul_of_forall_apply_eq_smul {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V]
    [Module 𝕜 V] (T : V →ₗ[𝕜] V) (hT : ∀ v : V, v ≠ 0 → ∃ c : 𝕜, T v = c • v) :
    ∃ c₀ : 𝕜, ∀ v : V, T v = c₀ • v := by
  classical
  by_cases hV : ∀ v : V, v = 0
  · refine ⟨0, fun v ↦ ?_⟩
    rw [hV v, map_zero, smul_zero]
  · push Not at hV
    obtain ⟨v₀, hv₀⟩ := hV
    obtain ⟨c₀, hc₀⟩ := hT v₀ hv₀
    refine ⟨c₀, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · rw [hv, map_zero, smul_zero]
    · by_cases hdep : ∃ a : 𝕜, v = a • v₀
      · obtain ⟨a, rfl⟩ := hdep
        rw [map_smul, hc₀, smul_comm]
      · have hsum_ne : v + v₀ ≠ 0 := by
          intro hzero
          exact hdep ⟨-1, by simpa [neg_one_smul] using eq_neg_of_add_eq_zero_left hzero⟩
        obtain ⟨c₁, hc₁⟩ := hT v hv
        obtain ⟨c₂, hc₂⟩ := hT (v + v₀) hsum_ne
        have hlin : (c₂ - c₁) • v + (c₂ - c₀) • v₀ = 0 := by
          have hadd : c₁ • v + c₀ • v₀ = c₂ • (v + v₀) := by
            rw [← hc₁, ← hc₀, ← map_add, hc₂]
          have h1 : (c₂ - c₁) • v + (c₂ - c₀) • v₀ = c₂ • (v + v₀) - (c₁ • v + c₀ • v₀) := by
            rw [sub_smul, sub_smul, smul_add]; abel
          rw [h1, hadd, sub_self]
        have hc21 : c₂ - c₁ = 0 := by
          by_contra hne
          refine hdep ⟨-((c₂ - c₁)⁻¹ * (c₂ - c₀)), ?_⟩
          have hmul : (c₂ - c₁)⁻¹ • ((c₂ - c₁) • v + (c₂ - c₀) • v₀) = 0 := by
            rw [hlin, smul_zero]
          rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hne, one_smul] at hmul
          have hv_eq := eq_neg_of_add_eq_zero_left hmul
          rwa [← neg_smul] at hv_eq
        have hc12 : c₁ = c₂ := (sub_eq_zero.mp hc21).symm
        have hc20_v0 : (c₂ - c₀) • v₀ = 0 := by simpa [hc21] using hlin
        have hc20 : c₂ = c₀ := sub_eq_zero.mp ((smul_eq_zero.mp hc20_v0).resolve_right hv₀)
        rw [hc₁, hc12, hc20]

end LinearMap

namespace Matrix

section PreserverHelpers

private lemma adjointMap_partialTraceRightLinearMap_aux (m n : Type*) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m m ℂ) :
    adjointMap (partialTraceRightLinearMap m n) A = A ⊗ₖ (1 : Matrix n n ℂ) := by
  symm; refine Matrix.ext_iff_trace_mul_left.mpr fun Z ↦ ?_
  rw [trace_adjointMap_mul, partialTraceRightLinearMap_apply, ← trace_partialTraceRight,
    partialTraceRight_mul_kronecker_one]

private lemma adjointMap_partialTraceLeftLinearMap_aux (m n : Type*) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (B : Matrix n n ℂ) :
    adjointMap (partialTraceLeftLinearMap m n) B = (1 : Matrix m m ℂ) ⊗ₖ B := by
  symm; refine Matrix.ext_iff_trace_mul_left.mpr fun Z ↦ ?_
  rw [trace_adjointMap_mul, partialTraceLeftLinearMap_apply, ← trace_partialTraceLeft,
    partialTraceLeft_mul_one_kronecker]

private lemma kronecker_sum_right {ι m n : Type*} (s : Finset ι)
    (A : Matrix m m ℂ) (B : ι → Matrix n n ℂ) :
    A ⊗ₖ (∑ i ∈ s, B i) = ∑ i ∈ s, A ⊗ₖ B i := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.sum_apply, Finset.mul_sum]

private lemma sum_kronecker_left {ι m n : Type*} (s : Finset ι)
    (A : ι → Matrix m m ℂ) (B : Matrix n n ℂ) :
    (∑ i ∈ s, A i) ⊗ₖ B = ∑ i ∈ s, A i ⊗ₖ B := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.sum_apply, Finset.sum_mul]

/-- When `2 ≤ Fintype.card n`, `ketBraProj v` and `1` are `ℂ`-linearly independent for every unit
vector `v : EuclideanSpace ℂ n`. -/
theorem eq_zero_of_smul_ketBraProj_add_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) {v : EuclideanSpace ℂ n} (hv : ‖v‖ = 1) {c₁ c₂ : ℂ}
    (h : c₁ • ketBraProj v + c₂ • (1 : Matrix n n ℂ) = 0) : c₁ = 0 ∧ c₂ = 0 := by
  have htr : c₁ + c₂ * (Fintype.card n : ℂ) = 0 := by
    have h0 := congrArg Matrix.trace h
    simpa [trace_ketBraProj_of_norm_eq_one hv, smul_eq_mul] using h0
  have hmul : c₁ + c₂ = 0 := by
    have h0 := congrArg (fun M : Matrix n n ℂ ↦ (M * ketBraProj v).trace) h
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
      ketBraProj_mul_self_of_norm_eq_one hv, Matrix.zero_mul, trace_add, trace_smul,
      trace_ketBraProj_of_norm_eq_one hv, trace_zero, smul_eq_mul, mul_one] at h0
    exact h0
  have hd_sub : (Fintype.card n : ℂ) - 1 ≠ 0 := by
    intro hzero
    have heq : (Fintype.card n : ℂ) = (1 : ℕ) := by simpa using sub_eq_zero.mp hzero
    have hnat : Fintype.card n = 1 := Nat.cast_injective heq
    omega
  have hc₂ : c₂ = 0 := by
    have hprod : c₂ * ((Fintype.card n : ℂ) - 1) = 0 := by linear_combination htr - hmul
    exact (mul_eq_zero.mp hprod).resolve_right hd_sub
  exact ⟨by linear_combination hmul - hc₂, hc₂⟩

/-- If two `ℂ`-linear maps out of `Matrix n n ℂ` agree on `ketBraProj v` for every unit vector
`v : EuclideanSpace ℂ n`, then they are equal. -/
theorem eq_of_forall_apply_ketBraProj_eq {n m : Type*} [Fintype n]
    {Ψ₁ Ψ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ}
    (h : ∀ v : EuclideanSpace ℂ n, ‖v‖ = 1 → Ψ₁ (ketBraProj v) = Ψ₂ (ketBraProj v)) :
    Ψ₁ = Ψ₂ := by
  classical
  ext A p q
  have hsingle : ∀ i j : n, Ψ₁ (Matrix.single i j (1 : ℂ)) = Ψ₂ (Matrix.single i j (1 : ℂ)) := by
    intro i j
    let e : n → ℂ → EuclideanSpace ℂ n := EuclideanSpace.single
    have hdiag : ∀ k : n, Ψ₁ (Matrix.single k k (1 : ℂ)) = Ψ₂ (Matrix.single k k (1 : ℂ)) := by
      intro k
      have heq : ketBraProj (e k 1) = Matrix.single k k (1 : ℂ) := by
        ext a b
        simp only [e, ketBraProj_apply, PiLp.single_apply, Matrix.single_apply]
        by_cases ha : a = k
        · subst ha; by_cases hb : b = a <;> simp [hb, Ne.symm]
        · simp [ha, Ne.symm ha]
      rw [← heq]
      exact h (e k 1) (by simp [e])
    by_cases hij : i = j
    · subst hij; exact hdiag i
    · let c : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      have hc2 : ‖c‖ ^ 2 = (2⁻¹ : ℝ) := by
        dsimp only [c]
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2),
          inv_pow, Real.sq_sqrt (by norm_num)]
      have hc_sq : c * star c = (2⁻¹ : ℂ) := by
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc2]; norm_num
      let v := c • (e i 1 + e j 1)
      let w := c • (e i 1 + Complex.I • e j 1)
      have hortho : ⟪e i 1, e j 1⟫_ℂ = 0 := by simp [e, EuclideanSpace.inner_single_left, hij]
      have hortho_ji : ⟪e j 1, e i 1⟫_ℂ = 0 := by rw [← inner_conj_symm, hortho, map_zero]
      have hei : ⟪e i 1, e i 1⟫_ℂ = 1 := by simp [e]
      have hej : ⟪e j 1, e j 1⟫_ℂ = 1 := by simp [e]
      have hunit (u : EuclideanSpace ℂ n) (hu : ⟪u, u⟫_ℂ = 1) : ‖u‖ = 1 := by
        rw [inner_self_eq_norm_sq_to_K] at hu
        have h2 : ‖u‖ ^ 2 = 1 := Complex.ofReal_injective (by push_cast; exact hu)
        nlinarith [norm_nonneg u]
      have hv_norm : ‖v‖ = 1 := hunit v (by
        simp only [v, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
          hortho, hortho_ji, hei, hej, add_zero, zero_add]
        calc c * ((starRingEnd ℂ) c * 1 + (starRingEnd ℂ) c * 1) = (c * star c) * 2 := by
              rw [RCLike.star_def]; ring
          _ = 1 := by rw [hc_sq]; norm_num)
      have hw_norm : ‖w‖ = 1 := hunit w (by
        simp only [w, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
          hortho, hortho_ji, hei, hej, mul_zero, add_zero, zero_add, mul_one, Complex.conj_I]
        calc c * ((starRingEnd ℂ) c + Complex.I * ((starRingEnd ℂ) c * -Complex.I))
            = (c * star c) * (1 - Complex.I * Complex.I) := by rw [RCLike.star_def]; ring
          _ = 1 := by rw [hc_sq, Complex.I_mul_I]; norm_num)
      have hdecomp : Matrix.single i j (1 : ℂ) = ketBraProj v + Complex.I • ketBraProj w -
          ((1 + Complex.I) / 2 : ℂ) • (Matrix.single i i 1 + Matrix.single j j 1) := by
        ext a b
        set d1 : ℂ := if a = i then 1 else 0
        set d2 : ℂ := if a = j then 1 else 0
        set e1 : ℂ := if b = i then 1 else 0
        set e2 : ℂ := if b = j then 1 else 0
        have hs (r s : n) : Matrix.single r s (1 : ℂ) a b =
            (if a = r then (1 : ℂ) else 0) * (if b = s then 1 else 0) := by
          by_cases hr : a = r <;> by_cases hs' : b = s <;> simp [hr, hs', eq_comm]
        have hstar (P : Prop) [Decidable P] :
            star (if P then (1 : ℂ) else 0) = if P then 1 else 0 := by split_ifs <;> simp
        have hv_ab : ketBraProj v a b = (c * star c) * ((d1 + d2) * (e1 + e2)) := by
          simp only [v, e, ketBraProj_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
            PiLp.single_apply, star_mul', star_add, hstar, d1, d2, e1, e2]; ring
        have hw_ab : ketBraProj w a b =
            (c * star c) * ((d1 + Complex.I * d2) * (e1 - Complex.I * e2)) := by
          simp only [w, e, ketBraProj_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
            PiLp.single_apply, star_mul', star_add, hstar, RCLike.star_def, Complex.conj_I,
            d1, d2, e1, e2]; rw [← RCLike.star_def]; ring
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hs i j,
          hs i i, hs j j, hv_ab, hw_ab, hc_sq, show d1 = if a = i then 1 else 0 from rfl,
          show d2 = if a = j then 1 else 0 from rfl, show e1 = if b = i then 1 else 0 from rfl,
          show e2 = if b = j then 1 else 0 from rfl]
        have hI3 : Complex.I ^ 3 = -Complex.I := by
          calc Complex.I ^ 3 = (Complex.I * Complex.I) * Complex.I := by ring
            _ = -Complex.I := by rw [Complex.I_mul_I]; ring
        ring_nf; rw [hI3]; ring_nf; rw [Complex.I_sq]; ring
      rw [hdecomp]
      simp only [map_sub, map_add, map_smul, h v hv_norm, h w hw_norm, hdiag i, hdiag j]
  have hA : A = ∑ i : n, ∑ j : n, A i j • Matrix.single i j (1 : ℂ) := by
    ext a b; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  have hmap : Ψ₁ A = Ψ₂ A := by
    conv_lhs => rw [hA]
    conv_rhs => rw [hA]
    simp only [map_sum, map_smul, hsingle]
  exact congrFun (congrFun hmap p) q

/-- In dimension `1`, every depolarizing map equals the identity map. -/
theorem depolarizingMap_eq_id_of_card_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : Fintype.card n = 1) (r : ℝ) : depolarizingMap n r = LinearMap.id := by
  have hsub : Subsingleton n := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  ext A i j
  have htr : A.trace = A i j := by
    simp only [Matrix.trace, Matrix.diag, Finset.sum_eq_single i
      (fun k _ hki ↦ absurd (Subsingleton.elim k i) hki)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    rw [Subsingleton.elim j i]
  simp only [depolarizingMap_apply, hcard, Nat.cast_one, div_one, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, LinearMap.id_apply, smul_eq_mul, htr,
    Subsingleton.elim i j, ↓reduceIte, mul_one]
  exact_mod_cast (by ring : r * A j j + (1 - r) * A j j = A j j)

/-- When `2 ≤ Fintype.card n`, `depolarizingMap n` is injective in the parameter `r : ℝ`. -/
theorem depolarizingMap_injective {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) : Function.Injective (depolarizingMap n) := by
  intro r₁ r₂ hr
  have hnt : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i₀⟩ := hnt
  let v : EuclideanSpace ℂ n := EuclideanSpace.single i₀ 1
  have hv : ‖v‖ = 1 := by simp [v]
  have heval := congrArg (fun Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ ↦ Φ (ketBraProj v)) hr
  simp only [depolarizingMap_apply, trace_ketBraProj_of_norm_eq_one hv, one_smul] at heval
  let d : ℝ := Fintype.card n
  have hdiff : ((r₁ - r₂ : ℝ) : ℂ) • ketBraProj v +
      ((((1 - r₁) / d - (1 - r₂) / d : ℝ) : ℂ)) • (1 : Matrix n n ℂ) = 0 := by
    have hsub := sub_eq_zero.mpr heval
    have hrearr : ((r₁ : ℂ) • ketBraProj v + (((1 - r₁) / d : ℝ) : ℂ) • 1) -
        ((r₂ : ℂ) • ketBraProj v + (((1 - r₂) / d : ℝ) : ℂ) • 1) =
        ((r₁ - r₂ : ℝ) : ℂ) • ketBraProj v +
          ((((1 - r₁) / d - (1 - r₂) / d : ℝ) : ℂ)) • (1 : Matrix n n ℂ) := by
      push_cast
      rw [sub_smul, sub_smul]
      abel
    rw [← hrearr]
    exact hsub
  obtain ⟨h1, _⟩ := eq_zero_of_smul_ketBraProj_add_smul_one hcard hv hdiff
  have hre : r₁ - r₂ = 0 := Complex.ofReal_injective (by simpa using h1)
  linarith

end PreserverHelpers

section RankOnePreserver

private lemma inner_self_eq_one_iff_norm_eq_one {n : Type*} [Fintype n] (v : EuclideanSpace ℂ n) :
    ⟪v, v⟫_ℂ = 1 ↔ ‖v‖ = 1 := by
  rw [inner_self_eq_norm_sq_to_K]
  constructor
  · intro h
    have hsq : ‖v‖ ^ 2 = 1 := Complex.ofReal_injective (by push_cast; exact h)
    nlinarith [norm_nonneg v]
  · intro hv
    simp [hv]

private lemma ketBraProj_sum_perp_of_orthonormal {n : Type*} [Fintype n]
    {u₀ u₁ : EuclideanSpace ℂ n} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (horth : ⟪u₀, u₁⟫_ℂ = 0)
    {α β : ℂ} (hnorm : ‖α • u₀ + β • u₁‖ = 1) :
    let ξ := α • u₀ + β • u₁
    let ξp := (-star β) • u₀ + (star α) • u₁
    ‖ξp‖ = 1 ∧ ⟪ξp, ξ⟫_ℂ = 0 ∧
      ketBraProj ξ + ketBraProj ξp = ketBraProj u₀ + ketBraProj u₁ := by
  intro ξ ξp
  have horth' : ⟪u₁, u₀⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
  have hu₀_in : ⟪u₀, u₀⟫_ℂ = 1 := (inner_self_eq_one_iff_norm_eq_one u₀).mpr hu₀
  have hu₁_in : ⟪u₁, u₁⟫_ℂ = 1 := (inner_self_eq_one_iff_norm_eq_one u₁).mpr hu₁
  have hab : α * star α + β * star β = 1 := by
    have hξ : ⟪ξ, ξ⟫_ℂ = 1 := (inner_self_eq_one_iff_norm_eq_one ξ).mpr hnorm
    simp only [ξ, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      hu₀_in, hu₁_in, horth, horth', mul_zero, add_zero, zero_add, mul_one] at hξ
    calc α * star α + β * star β = star α * α + star β * β := by
          rw [RCLike.star_def]; ring
      _ = star α * α + star β * β := by rfl
      _ = 1 := by simpa [RCLike.star_def, mul_comm] using hξ
  have hperp_norm : ‖ξp‖ = 1 := (inner_self_eq_one_iff_norm_eq_one ξp).mp (by
    simp only [ξp, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      hu₀_in, hu₁_in, horth, horth', mul_zero, add_zero, zero_add, mul_one,
      RCLike.star_def, map_neg, starRingEnd_self_apply]
    rw [← RCLike.star_def]
    linear_combination hab)
  have hperp_in : ⟪ξp, ξ⟫_ℂ = 0 := by
    simp only [ξp, ξ, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      hu₀_in, hu₁_in, horth, horth', mul_zero, add_zero, zero_add, mul_one,
      RCLike.star_def, map_neg, starRingEnd_self_apply]
    ring
  refine ⟨hperp_norm, hperp_in, ?_⟩
  ext i j
  simp only [ξ, ξp, Matrix.add_apply, ketBraProj_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, star_add, star_mul', star_neg, star_star]
  calc (α * u₀ i + β * u₁ i) * (star α * star (u₀ j) + star β * star (u₁ j)) +
        (-star β * u₀ i + star α * u₁ i) * (-β * star (u₀ j) + α * star (u₁ j))
      = (α * star α + β * star β) * (u₀ i * star (u₀ j) + u₁ i * star (u₁ j)) := by ring
    _ = u₀ i * star (u₀ j) + u₁ i * star (u₁ j) := by rw [hab, one_mul]

/-- **Characterization of rank-1 uniform-noise preservers**: if a `ℂ`-linear map
`Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ` has Hilbert–Schmidt adjoint sending every rank-one
projection `ketBraProj v` (`‖v‖ = 1`) to a uniform noisy combination
`s(v) • ketBraProj v + ((1 - s(v)) / |n|) • 1`, then `Φ = depolarizingMap n s₀` for some global
scalar `s₀ : ℝ`. -/
theorem eq_depolarizingMap_of_forall_adjointMap_ketBraProj {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hΦ : ∀ v : EuclideanSpace ℂ n, ‖v‖ = 1 →
      ∃ s : ℝ, adjointMap Φ (ketBraProj v) =
        (s : ℂ) • ketBraProj v + (((1 - s) / (Fintype.card n : ℝ) : ℝ) : ℂ) • 1) :
    ∃ s₀ : ℝ, Φ = depolarizingMap n s₀ := by
  classical
  let Ψ := adjointMap Φ
  suffices hgoal : ∃ s₀ : ℝ, ∀ v : EuclideanSpace ℂ n, ‖v‖ = 1 →
      Ψ (ketBraProj v) = depolarizingMap n s₀ (ketBraProj v) by
    obtain ⟨s₀, hs₀⟩ := hgoal
    have hΨ_eq : Ψ = depolarizingMap n s₀ := eq_of_forall_apply_ketBraProj_eq hs₀
    refine ⟨s₀, ?_⟩
    calc Φ = adjointMap Ψ := (adjointMap_adjointMap Φ).symm
      _ = adjointMap (depolarizingMap n s₀) := by rw [hΨ_eq]
      _ = depolarizingMap n s₀ := adjointMap_depolarizingMap n s₀
  by_cases hcard1 : Fintype.card n = 1
  · have hsub : Subsingleton n := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hunit_eq_one : ∀ v : EuclideanSpace ℂ n, ‖v‖ = 1 → ketBraProj v = 1 := by
      intro v hv
      obtain ⟨i₀⟩ := ‹Nonempty n›
      have hv_norm : v i₀ * star (v i₀) = 1 := by
        have htr := trace_ketBraProj_of_norm_eq_one hv
        simpa [Matrix.trace, Matrix.diag, Finset.sum_eq_single i₀
          (fun k _ hki ↦ absurd (Subsingleton.elim k i₀) hki)
          (fun hi ↦ absurd (Finset.mem_univ i₀) hi)] using htr
      ext i j
      simpa [ketBraProj_apply, Matrix.one_apply, Subsingleton.elim i i₀,
        Subsingleton.elim j i₀] using hv_norm
    obtain ⟨i₀⟩ := ‹Nonempty n›
    let e₀ : EuclideanSpace ℂ n := EuclideanSpace.single i₀ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    obtain ⟨s, hs⟩ := hΦ e₀ he₀
    have hΨ1 : Ψ 1 = 1 := by
      have hr1 := hunit_eq_one e₀ he₀
      rw [hr1] at hs
      change Ψ 1 = (s : ℂ) • (1 : Matrix n n ℂ) + (((1 - s) / (Fintype.card n : ℝ) : ℝ) : ℂ) • 1
        at hs
      rw [hs, hcard1, Nat.cast_one, div_one, ← add_smul]
      have hc : (s : ℂ) + ((1 - s : ℝ) : ℂ) = 1 := by push_cast; ring
      rw [hc, one_smul]
    refine ⟨1, fun v hv ↦ ?_⟩
    rw [hunit_eq_one v hv, hΨ1, depolarizingMap_one, LinearMap.id_apply]
  · -- Case `2 ≤ Fintype.card n`: shared 2-plane analysis, then `card = 2` vs `3 ≤ card`.
    have hcard2 : 2 ≤ Fintype.card n := by
      have hpos : 0 < Fintype.card n := Fintype.card_pos
      omega
    let d : ℝ := Fintype.card n
    have hd_pos : 0 < d := by dsimp only [d]; exact_mod_cast (by omega : 0 < Fintype.card n)
    have hd_ne : d ≠ 0 := hd_pos.ne'
    let sOf (v : EuclideanSpace ℂ n) : ℝ := if hv : ‖v‖ = 1 then (hΦ v hv).choose else 0
    have hsOf (v : EuclideanSpace ℂ n) (hv : ‖v‖ = 1) :
        Ψ (ketBraProj v) = (sOf v : ℂ) • ketBraProj v + (((1 - sOf v) / d : ℝ) : ℂ) • 1 := by
      simp only [sOf, hv, ↓reduceDIte]
      exact (hΦ v hv).choose_spec
    have hsOf_unique {v : EuclideanSpace ℂ n} (hv : ‖v‖ = 1) {s : ℝ}
        (hs : Ψ (ketBraProj v) = (s : ℂ) • ketBraProj v + (((1 - s) / d : ℝ) : ℂ) • 1) :
        s = sOf v := by
      have hsub := sub_eq_zero.mpr ((hsOf v hv).symm.trans hs)
      have hlin : ((sOf v - s : ℝ) : ℂ) • ketBraProj v +
          ((((1 - sOf v) / d - (1 - s) / d : ℝ) : ℂ)) • (1 : Matrix n n ℂ) = 0 := by
        have hrearr : ((sOf v : ℂ) • ketBraProj v + (((1 - sOf v) / d : ℝ) : ℂ) • 1) -
            ((s : ℂ) • ketBraProj v + (((1 - s) / d : ℝ) : ℂ) • 1) =
            ((sOf v - s : ℝ) : ℂ) • ketBraProj v +
              ((((1 - sOf v) / d - (1 - s) / d : ℝ) : ℂ)) • (1 : Matrix n n ℂ) := by
          push_cast; rw [sub_smul, sub_smul]; abel
        rw [← hrearr]; exact hsub
      obtain ⟨h1, _⟩ := eq_zero_of_smul_ketBraProj_add_smul_one hcard2 hv hlin
      have hre : sOf v - s = 0 := Complex.ofReal_injective (by simpa using h1)
      linarith
    have hone_lin : ∀ w : EuclideanSpace ℂ n, (1 : Matrix n n ℂ).toEuclideanLin w = w := by
      intro w; ext k; simp [toEuclideanLin]
    have hlin_comb : ∀ (c₁ c₂ c₃ : ℂ) (w₁ w₂ v : EuclideanSpace ℂ n),
        (c₁ • ketBraProj w₁ + c₂ • ketBraProj w₂ + c₃ • (1 : Matrix n n ℂ)).toEuclideanLin v =
          (c₁ * ⟪w₁, v⟫_ℂ) • w₁ + (c₂ * ⟪w₂, v⟫_ℂ) • w₂ + c₃ • v := by
      intro c₁ c₂ c₃ w₁ w₂ v
      rw [map_add, map_add, map_smul, map_smul, map_smul, LinearMap.add_apply, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        toEuclideanLin_ketBraProj_apply, toEuclideanLin_ketBraProj_apply, hone_lin,
        smul_smul, smul_smul]
    have hplane : ∀ {u₀ u₁ : EuclideanSpace ℂ n}, ‖u₀‖ = 1 → ‖u₁‖ = 1 → ⟪u₀, u₁⟫_ℂ = 0 →
        sOf u₀ = sOf u₁ ∧
          (∀ ξ : EuclideanSpace ℂ n,
            ξ ∈ Submodule.span ℂ ({u₀, u₁} : Set (EuclideanSpace ℂ n)) → ‖ξ‖ = 1 →
            ((2 + (d - 2) * sOf ξ) / d : ℝ) = ((2 + (d - 2) * sOf u₀) / d : ℝ)) := by
      intro u₀ u₁ hu₀ hu₁ hortho
      let P : Matrix n n ℂ := ketBraProj u₀ + ketBraProj u₁
      let V : Submodule ℂ (EuclideanSpace ℂ n) := Submodule.span ℂ ({u₀, u₁} : Set _)
      have hact_unit : ∀ ξ : EuclideanSpace ℂ n, ξ ∈ V → ‖ξ‖ = 1 →
          ∃ ξp ∈ V, ‖ξp‖ = 1 ∧ ⟪ξp, ξ⟫_ℂ = 0 ∧
            (Ψ P).toEuclideanLin ξ =
              ((sOf ξ + (2 - sOf ξ - sOf ξp) / d : ℝ) : ℂ) • ξ ∧
            (Ψ P).toEuclideanLin ξp =
              ((sOf ξp + (2 - sOf ξ - sOf ξp) / d : ℝ) : ℂ) • ξp := by
        intro ξ hξV hξn
        obtain ⟨α, β, hab⟩ := Submodule.mem_span_pair.mp hξV
        have hξ_eq : ξ = α • u₀ + β • u₁ := hab.symm
        have hξn' : ‖α • u₀ + β • u₁‖ = 1 := hξ_eq ▸ hξn
        obtain ⟨hpn, hpin, hp_sum⟩ := ketBraProj_sum_perp_of_orthonormal hu₀ hu₁ hortho hξn'
        let ξp := (-star β) • u₀ + (star α) • u₁
        have hξpV : ξp ∈ V := Submodule.mem_span_pair.mpr ⟨-star β, star α, rfl⟩
        have hP_eq : P = ketBraProj ξ + ketBraProj ξp := by
          rw [hξ_eq]; exact hp_sum.symm
        have hΨP : Ψ P = (sOf ξ : ℂ) • ketBraProj ξ + (sOf ξp : ℂ) • ketBraProj ξp +
            (((2 - sOf ξ - sOf ξp) / d : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
          rw [hP_eq, map_add, hsOf ξ hξn, hsOf ξp hpn]
          have hcoeff : ((1 - sOf ξ) / d + (1 - sOf ξp) / d : ℝ) =
              (2 - sOf ξ - sOf ξp) / d := by ring
          calc ((sOf ξ : ℂ) • ketBraProj ξ + (((1 - sOf ξ) / d : ℝ) : ℂ) • 1) +
                ((sOf ξp : ℂ) • ketBraProj ξp + (((1 - sOf ξp) / d : ℝ) : ℂ) • 1)
              = (sOf ξ : ℂ) • ketBraProj ξ + (sOf ξp : ℂ) • ketBraProj ξp +
                  ((((1 - sOf ξ) / d : ℝ) : ℂ) + (((1 - sOf ξp) / d : ℝ) : ℂ)) •
                    (1 : Matrix n n ℂ) := by rw [add_smul]; abel
            _ = (sOf ξ : ℂ) • ketBraProj ξ + (sOf ξp : ℂ) • ketBraProj ξp +
                  (((2 - sOf ξ - sOf ξp) / d : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
                congr 2; exact_mod_cast hcoeff
        have hξp_in : ⟪ξp, ξ⟫_ℂ = 0 := hξ_eq ▸ hpin
        have hξ_in' : ⟪ξ, ξp⟫_ℂ = 0 := by rw [← inner_conj_symm, hξp_in, map_zero]
        have hξ_self : ⟪ξ, ξ⟫_ℂ = 1 := (inner_self_eq_one_iff_norm_eq_one ξ).mpr hξn
        have hξp_self : ⟪ξp, ξp⟫_ℂ = 1 := (inner_self_eq_one_iff_norm_eq_one ξp).mpr hpn
        have h1 : (Ψ P).toEuclideanLin ξ =
            ((sOf ξ + (2 - sOf ξ - sOf ξp) / d : ℝ) : ℂ) • ξ := by
          rw [hΨP, hlin_comb, hξ_self, hξp_in, mul_one, mul_zero, zero_smul, add_zero, ← add_smul]
          congr 1; push_cast; ring
        have h2 : (Ψ P).toEuclideanLin ξp =
            ((sOf ξp + (2 - sOf ξ - sOf ξp) / d : ℝ) : ℂ) • ξp := by
          rw [hΨP, hlin_comb, hξ_in', hξp_self, mul_zero, zero_smul, zero_add, mul_one, ← add_smul]
          congr 1; push_cast; ring
        exact ⟨ξp, hξpV, hpn, hξp_in, h1, h2⟩
      have hV_eig : ∀ x : EuclideanSpace ℂ n, x ∈ V → ∃ c : ℂ, (Ψ P).toEuclideanLin x = c • x := by
        intro x hxV
        by_cases hx0 : x = 0
        · exact ⟨0, by rw [hx0, map_zero, smul_zero]⟩
        · have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
          let x_unit := ((‖x‖ : ℂ)⁻¹) • x
          have hx_unit_mem : x_unit ∈ V := Submodule.smul_mem V _ hxV
          have hx_unit_norm : ‖x_unit‖ = 1 := by
            simp only [x_unit, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (norm_nonneg x)]
            exact inv_mul_cancel₀ hxnorm
          obtain ⟨xp, _, _, _, hx_act, _⟩ := hact_unit x_unit hx_unit_mem hx_unit_norm
          refine ⟨((sOf x_unit + (2 - sOf x_unit - sOf xp) / d : ℝ) : ℂ), ?_⟩
          have hx_eq : x = (‖x‖ : ℂ) • x_unit := by
            simp only [x_unit, smul_smul]
            have hmul : (‖x‖ : ℂ) * (‖x‖ : ℂ)⁻¹ = 1 := by
              exact_mod_cast mul_inv_cancel₀ hxnorm
            rw [hmul, one_smul]
          conv_lhs => rw [hx_eq, map_smul, hx_act, smul_comm, ← hx_eq]
      have hV_inv : ∀ x : EuclideanSpace ℂ n, x ∈ V → (Ψ P).toEuclideanLin x ∈ V := by
        intro x hxV
        obtain ⟨c, hc⟩ := hV_eig x hxV
        rw [hc]; exact Submodule.smul_mem V c hxV
      let T : V →ₗ[ℂ] V :=
        { toFun := fun x ↦ ⟨(Ψ P).toEuclideanLin x.val, hV_inv x.val x.property⟩
          map_add' := fun x y ↦ Subtype.ext ((Ψ P).toEuclideanLin.map_add x.val y.val)
          map_smul' := fun c x ↦ Subtype.ext ((Ψ P).toEuclideanLin.map_smul c x.val) }
      have hT_pt : ∀ x : V, x ≠ 0 → ∃ c : ℂ, T x = c • x := by
        intro x hx0
        obtain ⟨c, hc⟩ := hV_eig x.val x.property
        exact ⟨c, Subtype.ext hc⟩
      obtain ⟨c₀, hc₀⟩ := LinearMap.eq_const_smul_of_forall_apply_eq_smul T hT_pt
      have hlin_c₀ : ∀ x ∈ V, (Ψ P).toEuclideanLin x = c₀ • x := fun x hx ↦
        congrArg Subtype.val (hc₀ ⟨x, hx⟩)
      have hc₀_unit : ∀ ξ : EuclideanSpace ℂ n, ξ ∈ V → ‖ξ‖ = 1 →
          c₀ = (((2 + (d - 2) * sOf ξ) / d : ℝ) : ℂ) := by
        intro ξ hξV hξn
        obtain ⟨ξp, hξpV, hpn, _, h1, h2⟩ := hact_unit ξ hξV hξn
        have hξ_ne : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξn]; exact one_ne_zero)
        have hξp_ne : ξp ≠ 0 := norm_ne_zero_iff.mp (by rw [hpn]; exact one_ne_zero)
        have hc1 : ((sOf ξ + (2 - sOf ξ - sOf ξp) / d : ℝ) : ℂ) = c₀ :=
          smul_left_injective ℂ hξ_ne (h1.symm.trans (hlin_c₀ ξ hξV))
        have hc2 : ((sOf ξp + (2 - sOf ξ - sOf ξp) / d : ℝ) : ℂ) = c₀ :=
          smul_left_injective ℂ hξp_ne (h2.symm.trans (hlin_c₀ ξp hξpV))
        have hs_eq : sOf ξ = sOf ξp := by
          have hre := Complex.ofReal_injective (hc1.trans hc2.symm)
          linarith
        have hcalc : sOf ξ + (2 - sOf ξ - sOf ξp) / d = (2 + (d - 2) * sOf ξ) / d := by
          rw [hs_eq]; field_simp [hd_ne]; ring
        rw [← hc1, hcalc]
      have hu₀V : u₀ ∈ V := Submodule.subset_span (Set.mem_insert u₀ {u₁})
      have hu₁V : u₁ ∈ V := Submodule.subset_span (Set.mem_insert_of_mem u₀ (Set.mem_singleton u₁))
      have hcu₀ := hc₀_unit u₀ hu₀V hu₀
      have hcu₁ := hc₀_unit u₁ hu₁V hu₁
      have hs01 : sOf u₀ = sOf u₁ := by
        have hPsiP : Ψ P = (sOf u₀ : ℂ) • ketBraProj u₀ + (sOf u₁ : ℂ) • ketBraProj u₁ +
            (((2 - sOf u₀ - sOf u₁) / d : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
          rw [show P = ketBraProj u₀ + ketBraProj u₁ from rfl, map_add, hsOf u₀ hu₀, hsOf u₁ hu₁]
          have hcoeff : ((1 - sOf u₀) / d + (1 - sOf u₁) / d : ℝ) =
              (2 - sOf u₀ - sOf u₁) / d := by ring
          calc ((sOf u₀ : ℂ) • ketBraProj u₀ + (((1 - sOf u₀) / d : ℝ) : ℂ) • 1) +
                ((sOf u₁ : ℂ) • ketBraProj u₁ + (((1 - sOf u₁) / d : ℝ) : ℂ) • 1)
              = (sOf u₀ : ℂ) • ketBraProj u₀ + (sOf u₁ : ℂ) • ketBraProj u₁ +
                  ((((1 - sOf u₀) / d : ℝ) : ℂ) + (((1 - sOf u₁) / d : ℝ) : ℂ)) •
                    (1 : Matrix n n ℂ) := by rw [add_smul]; abel
            _ = (sOf u₀ : ℂ) • ketBraProj u₀ + (sOf u₁ : ℂ) • ketBraProj u₁ +
                  (((2 - sOf u₀ - sOf u₁) / d : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
                congr 2; exact_mod_cast hcoeff
        have hu₀_in : ⟪u₀, u₀⟫_ℂ = 1 := (inner_self_eq_one_iff_norm_eq_one u₀).mpr hu₀
        have hu₁_in : ⟪u₁, u₁⟫_ℂ = 1 := (inner_self_eq_one_iff_norm_eq_one u₁).mpr hu₁
        have hortho' : ⟪u₁, u₀⟫_ℂ = 0 := by rw [← inner_conj_symm, hortho, map_zero]
        have hP_u₀ : (Ψ P).toEuclideanLin u₀ =
            ((sOf u₀ + (2 - sOf u₀ - sOf u₁) / d : ℝ) : ℂ) • u₀ := by
          rw [hPsiP, hlin_comb, hu₀_in, hortho', mul_one, mul_zero, zero_smul, add_zero, ← add_smul]
          congr 1; push_cast; ring
        have hP_u₁ : (Ψ P).toEuclideanLin u₁ =
            ((sOf u₁ + (2 - sOf u₀ - sOf u₁) / d : ℝ) : ℂ) • u₁ := by
          rw [hPsiP, hlin_comb, hortho, hu₁_in, mul_zero, zero_smul, zero_add, mul_one, ← add_smul]
          congr 1; push_cast; ring
        have hu₀_ne : u₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₀]; exact one_ne_zero)
        have hu₁_ne : u₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₁]; exact one_ne_zero)
        have hc_u₀ : ((sOf u₀ + (2 - sOf u₀ - sOf u₁) / d : ℝ) : ℂ) = c₀ :=
          smul_left_injective ℂ hu₀_ne (hP_u₀.symm.trans (hlin_c₀ u₀ hu₀V))
        have hc_u₁ : ((sOf u₁ + (2 - sOf u₀ - sOf u₁) / d : ℝ) : ℂ) = c₀ :=
          smul_left_injective ℂ hu₁_ne (hP_u₁.symm.trans (hlin_c₀ u₁ hu₁V))
        have hre2 := Complex.ofReal_injective (hc_u₀.trans hc_u₁.symm)
        linarith
      refine ⟨hs01, fun ξ hξV hξn ↦ ?_⟩
      exact Complex.ofReal_injective ((hc₀_unit ξ hξV hξn).symm.trans hcu₀)
    -- Now split on `Fintype.card n = 2` vs `3 ≤ Fintype.card n`:
    rcases Nat.eq_or_lt_of_le hcard2 with hcard_eq2 | hcard3
    · have hcard2' : Fintype.card n = 2 := hcard_eq2.symm
      have hd2 : d = 2 := by dsimp only [d]; exact_mod_cast hcard2'
      let e : n ≃ Fin 2 := Fintype.equivFinOfCardEq hcard2'
      let i₀ : n := e.symm 0
      let i₁ : n := e.symm 1
      have hi01 : i₀ ≠ i₁ := by
        intro h
        have h01 : (0 : Fin 2) = 1 := e.symm.injective h
        exact absurd h01 (by decide)
      -- Step 1: `Ψ 1 = 1`
      let b0 := EuclideanSpace.basisFun n ℂ
      have hb0_0 : ‖b0 i₀‖ = 1 := b0.orthonormal.norm_eq_one i₀
      have hb0_1 : ‖b0 i₁‖ = 1 := b0.orthonormal.norm_eq_one i₁
      have hb0_orth : ⟪b0 i₀, b0 i₁⟫_ℂ = 0 := b0.orthonormal.inner_eq_zero hi01
      have hs_b0 : sOf (b0 i₀) = sOf (b0 i₁) := (hplane hb0_0 hb0_1 hb0_orth).1
      have hsum1 : ketBraProj (b0 i₀) + ketBraProj (b0 i₁) = 1 := by
        have hs := sum_ketBraProj_orthonormalBasis b0
        rw [← Equiv.sum_comp e.symm (fun k ↦ ketBraProj (b0 k)), Fin.sum_univ_two] at hs
        exact hs
      have hΨ1 : Ψ 1 = 1 := by
        conv_lhs => rw [← hsum1, map_add, hsOf (b0 i₀) hb0_0, hsOf (b0 i₁) hb0_1, ← hs_b0]
        have hcoeff : ((1 - sOf (b0 i₀)) / d + (1 - sOf (b0 i₀)) / d : ℝ) =
            1 - sOf (b0 i₀) := by rw [hd2]; ring
        calc ((sOf (b0 i₀) : ℂ) • ketBraProj (b0 i₀) +
                (((1 - sOf (b0 i₀)) / d : ℝ) : ℂ) • 1) +
              ((sOf (b0 i₀) : ℂ) • ketBraProj (b0 i₁) +
                (((1 - sOf (b0 i₀)) / d : ℝ) : ℂ) • 1)
            = (sOf (b0 i₀) : ℂ) • (ketBraProj (b0 i₀) + ketBraProj (b0 i₁)) +
                ((((1 - sOf (b0 i₀)) / d : ℝ) : ℂ) +
                  (((1 - sOf (b0 i₀)) / d : ℝ) : ℂ)) • (1 : Matrix n n ℂ) := by
              rw [smul_add, add_smul]; abel
          _ = (sOf (b0 i₀) : ℂ) • 1 + ((1 - sOf (b0 i₀) : ℝ) : ℂ) • 1 := by
              rw [hsum1]; congr 2; exact_mod_cast hcoeff
          _ = 1 := by
              rw [← add_smul]
              have h1 : (sOf (b0 i₀) : ℂ) + ((1 - sOf (b0 i₀) : ℝ) : ℂ) = 1 := by
                push_cast; ring
              rw [h1, one_smul]
      -- Step 2: Restrict `Ψ` to traceless Hermitian matrices `H₀`.
      let H₀ : Submodule ℝ (Matrix n n ℂ) :=
        { carrier := {A : Matrix n n ℂ | A.IsHermitian ∧ A.trace = 0}
          zero_mem' := ⟨Matrix.isHermitian_zero, by simp⟩
          add_mem' := fun ha hb ↦ ⟨ha.1.add hb.1, by rw [Matrix.trace_add, ha.2, hb.2, add_zero]⟩
          smul_mem' := fun c _ ha ↦
            ⟨Matrix.IsHermitian.ext fun i j ↦ by simp [Complex.real_smul, ha.1.apply i j],
             by rw [Matrix.trace_smul, ha.2, smul_zero]⟩ }
      have hreal_smul : ∀ (r : ℝ) (M : Matrix n n ℂ), (r : ℂ) • M = r • M := fun r M ↦ by
        ext i j; simp [Complex.real_smul]
      have hH₀_eig : ∀ A : Matrix n n ℂ, A ∈ H₀ → ∃ c : ℝ, Ψ A = c • A := by
        intro A ⟨hA, hAtr⟩
        let b := hA.eigenvectorBasis
        let μ := hA.eigenvalues
        have hμ_sum : μ i₀ + μ i₁ = 0 := by
          have htr : A.trace = ∑ k, (μ k : ℂ) := hA.trace_eq_sum_eigenvalues
          rw [← Equiv.sum_comp e.symm (fun k ↦ (μ k : ℂ)), Fin.sum_univ_two, hAtr] at htr
          exact Complex.ofReal_injective (by push_cast; exact htr.symm)
        have hμ1 : μ i₁ = -μ i₀ := eq_neg_of_add_eq_zero_right hμ_sum
        have hA_eq : A = (μ i₀ : ℂ) • (ketBraProj (b i₀) - ketBraProj (b i₁)) := by
          refine Matrix.toEuclideanLin.injective (b.toBasis.ext fun k ↦ ?_)
          have hbo := orthonormal_iff_ite.mp b.orthonormal
          have hAk : A.toEuclideanLin (b k) = (μ k : ℂ) • b k := by
            ext p
            have hmv := congrFun (hA.mulVec_eigenvectorBasis k) p
            simpa [toLpLin_apply, b, μ, Complex.real_smul] using hmv
          simp only [OrthonormalBasis.coe_toBasis]
          rw [hAk, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
            toEuclideanLin_ketBraProj_apply, toEuclideanLin_ketBraProj_apply]
          simp only [hbo]
          have hk : k = i₀ ∨ k = i₁ := by
            have h01 : e k = 0 ∨ e k = 1 := by omega
            rcases h01 with h0 | h1
            · left; exact e.injective (by simpa [i₀] using h0)
            · right; exact e.injective (by simpa [i₁] using h1)
          rcases hk with rfl | rfl
          · simp [hi01.symm]
          · simp [hi01, hμ1, smul_neg]
        have hb0 : ‖b i₀‖ = 1 := b.orthonormal.norm_eq_one i₀
        have hb1 : ‖b i₁‖ = 1 := b.orthonormal.norm_eq_one i₁
        have hb_orth : ⟪b i₀, b i₁⟫_ℂ = 0 := b.orthonormal.inner_eq_zero hi01
        have hs_b : sOf (b i₀) = sOf (b i₁) := (hplane hb0 hb1 hb_orth).1
        refine ⟨sOf (b i₀), ?_⟩
        conv_lhs => rw [hA_eq, map_smul, map_sub, hsOf (b i₀) hb0, hsOf (b i₁) hb1, ← hs_b]
        have hsub : ((sOf (b i₀) : ℂ) • ketBraProj (b i₀) +
              (((1 - sOf (b i₀)) / d : ℝ) : ℂ) • 1) -
            ((sOf (b i₀) : ℂ) • ketBraProj (b i₁) +
              (((1 - sOf (b i₀)) / d : ℝ) : ℂ) • 1) =
            (sOf (b i₀) : ℂ) • (ketBraProj (b i₀) - ketBraProj (b i₁)) := by
          rw [smul_sub]; abel
        rw [hsub, smul_comm, ← hA_eq, hreal_smul]
      have hH₀_inv : ∀ A : Matrix n n ℂ, A ∈ H₀ → Ψ A ∈ H₀ := by
        intro A hA
        obtain ⟨c, hc⟩ := hH₀_eig A hA
        rw [hc]; exact H₀.smul_mem c hA
      let T₀ : H₀ →ₗ[ℝ] H₀ :=
        { toFun := fun A ↦ ⟨Ψ A.val, hH₀_inv A.val A.property⟩
          map_add' := fun A B ↦ Subtype.ext (Ψ.map_add A.val B.val)
          map_smul' := fun c A ↦ Subtype.ext (by
            change Ψ (c • A.val) = c • Ψ A.val
            rw [← hreal_smul c A.val, ← hreal_smul c (Ψ A.val), Ψ.map_smul]) }
      have hT₀_pt : ∀ A : H₀, A ≠ 0 → ∃ c : ℝ, T₀ A = c • A := by
        intro A _
        obtain ⟨c, hc⟩ := hH₀_eig A.val A.property
        exact ⟨c, Subtype.ext hc⟩
      obtain ⟨s₀, hs₀⟩ := LinearMap.eq_const_smul_of_forall_apply_eq_smul T₀ hT₀_pt
      refine ⟨s₀, fun v hv ↦ ?_⟩
      let Av : Matrix n n ℂ := ketBraProj v - ((2⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ)
      have hAv_mem : Av ∈ H₀ := by
        refine ⟨(isHermitian_ketBraProj v).sub ?_, ?_⟩
        · exact Matrix.isHermitian_one.smul (by simp : IsSelfAdjoint ((2⁻¹ : ℝ) : ℂ))
        · simp [Av, trace_ketBraProj_of_norm_eq_one hv, hcard2']
      have hΨ_Av : Ψ Av = (s₀ : ℂ) • Av := by
        have h := congrArg Subtype.val (hs₀ ⟨Av, hAv_mem⟩)
        dsimp only [T₀] at h
        rw [hreal_smul]
        exact h
      have hsplit : ketBraProj v = Av + ((2⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
        simp [Av]
      conv_lhs => rw [hsplit, map_add, map_smul, hΨ_Av, hΨ1]
      rw [depolarizingMap_apply, trace_ketBraProj_of_norm_eq_one hv, one_smul]
      have hcoeff : (((1 - s₀) / (Fintype.card n : ℝ) : ℝ) : ℂ) =
          ((2⁻¹ : ℝ) : ℂ) - (s₀ : ℂ) * ((2⁻¹ : ℝ) : ℂ) := by
        rw [hcard2']; push_cast; ring
      simp only [Av, smul_sub, smul_smul, hcoeff, sub_smul]
      abel
    · -- Case `3 ≤ Fintype.card n`: compare any unit `v` with a fixed reference unit vector `v₀`.
      have hd_sub2 : d - 2 ≠ 0 := by
        have h3 : (3 : ℝ) ≤ d := by dsimp only [d]; exact_mod_cast hcard3
        linarith
      obtain ⟨i₀⟩ := ‹Nonempty n›
      let v₀ : EuclideanSpace ℂ n := EuclideanSpace.single i₀ 1
      have hv₀ : ‖v₀‖ = 1 := by simp [v₀]
      refine ⟨sOf v₀, fun v hv ↦ ?_⟩
      have hss : sOf v = sOf v₀ := by
        by_cases hproj : ketBraProj v = ketBraProj v₀
        · have h1 : Ψ (ketBraProj v₀) =
              (sOf v : ℂ) • ketBraProj v₀ + (((1 - sOf v) / d : ℝ) : ℂ) • 1 := by
            rw [← hproj]; exact hsOf v hv
          exact hsOf_unique hv₀ h1
        · let w : EuclideanSpace ℂ n := v - ⟪v₀, v⟫_ℂ • v₀
          have hw : w ≠ 0 := by
            intro hw0
            have hv_eq : v = ⟪v₀, v⟫_ℂ • v₀ := sub_eq_zero.mp hw0
            have hnorm_in : ‖⟪v₀, v⟫_ℂ‖ = 1 := by
              have h1 := congrArg norm hv_eq
              rw [hv, norm_smul, hv₀, mul_one] at h1
              exact h1.symm
            apply hproj
            rw [hv_eq, ketBraProj_smul, hnorm_in]
            simp
          have hw_norm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
          let u₁ : EuclideanSpace ℂ n := ((‖w‖ : ℂ)⁻¹) • w
          have hu₁ : ‖u₁‖ = 1 := by
            simp only [u₁, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (norm_nonneg w)]
            exact inv_mul_cancel₀ hw_norm
          have horth : ⟪v₀, u₁⟫_ℂ = 0 := by
            have hv₀_in : ⟪v₀, v₀⟫_ℂ = 1 := (inner_self_eq_one_iff_norm_eq_one v₀).mpr hv₀
            rw [inner_smul_right, inner_sub_right, inner_smul_right, hv₀_in]
            ring
          have hv_mem : v ∈ Submodule.span ℂ ({v₀, u₁} : Set (EuclideanSpace ℂ n)) := by
            refine Submodule.mem_span_pair.mpr ⟨⟪v₀, v⟫_ℂ, (‖w‖ : ℂ), ?_⟩
            have hmul : (‖w‖ : ℂ) • u₁ = w := by
              simp only [u₁, smul_smul]
              have hc : (‖w‖ : ℂ) * (‖w‖ : ℂ)⁻¹ = 1 := by exact_mod_cast mul_inv_cancel₀ hw_norm
              rw [hc, one_smul]
            rw [hmul]
            dsimp only [w]
            abel
          have hfrac := (hplane hv₀ hu₁ horth).2 v hv_mem hv
          have hdiff : (d - 2) * (sOf v - sOf v₀) / d = 0 := by
            calc (d - 2) * (sOf v - sOf v₀) / d
                = (2 + (d - 2) * sOf v) / d - (2 + (d - 2) * sOf v₀) / d := by ring
              _ = 0 := sub_eq_zero.mpr hfrac
          have hmul0 : (d - 2) * (sOf v - sOf v₀) = 0 := by
            have := congrArg (· * d) hdiff
            simpa [div_mul_cancel₀ _ hd_ne] using this
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hd_sub2)
      rw [hsOf v hv, hss, depolarizingMap_apply, trace_ketBraProj_of_norm_eq_one hv, one_smul]

end RankOnePreserver

section ClonerAndInstrumentChar

private lemma exists_orthonormalBasis_extending_unit {n : Type*} [Fintype n] [Nonempty n]
    {v : EuclideanSpace ℂ n} (hv : ‖v‖ = 1) :
    ∃ b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n), ∃ i₀ : n, b i₀ = v := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty n›
  let s : Set n := {i₀}
  let f : n → EuclideanSpace ℂ n := fun _ ↦ v
  have hsub : Subsingleton s := ⟨fun a b ↦ Subtype.ext (by
    have ha := a.property; have hb :=
        b.property; simp only [s, Set.mem_singleton_iff] at ha hb; rw [ha, hb])⟩
  have horth : Orthonormal ℂ (s.domRestrict f) :=
    orthonormal_subsingleton_iff.mpr fun _ ↦ hv
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  exact ⟨b, i₀, hb i₀ (Set.mem_singleton i₀)⟩

private lemma depolarizingMap_param_eq_of_eval {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {r₀ r : ℝ} (hcard2 : 2 ≤ Fintype.card n)
    {Q : n → Matrix n n ℂ} (hQ : IsSharpPOVM Q)
    (heval : ∀ x, depolarizingMap n r₀ (Q x) = uniformNoisyMeter Q r x) : r₀ = r := by
  obtain ⟨b, hb⟩ := (isSharpPOVM_iff_exists_orthonormalBasis Q).mp hQ
  obtain ⟨x₀⟩ := show Nonempty n from inferInstance
  have hev := heval x₀
  rw [← uniformNoisyMeter_eq_depolarizingMap_of_sharp hQ] at hev
  have hv : ‖b x₀‖ = 1 := b.orthonormal.norm_eq_one x₀
  have hQx₀ : Q x₀ = ketBraProj (b x₀) := hb x₀
  have hdiff : ((r₀ - r : ℝ) : ℂ) • ketBraProj (b x₀) +
      ((((1 - r₀) / (Fintype.card n : ℝ) - (1 - r) / (Fintype.card n : ℝ) : ℝ) : ℂ)) •
        (1 : Matrix n n ℂ) = 0 := by
    have hsub := sub_eq_zero.mpr hev
    simp only [uniformNoisyMeter_apply, hQx₀] at hsub
    have hrearr : ((r₀ : ℂ) • ketBraProj (b x₀) +
          (((1 - r₀) / (Fintype.card n : ℝ) : ℝ) : ℂ) • 1) -
        ((r : ℂ) • ketBraProj (b x₀) +
          (((1 - r) / (Fintype.card n : ℝ) : ℝ) : ℂ) • 1) =
        ((r₀ - r : ℝ) : ℂ) • ketBraProj (b x₀) +
          ((((1 - r₀) / (Fintype.card n : ℝ) - (1 - r) / (Fintype.card n : ℝ) : ℝ) : ℂ)) •
            (1 : Matrix n n ℂ) := by
      push_cast; rw [sub_smul, sub_smul]; abel
    rw [← hrearr]; exact hsub
  obtain ⟨h1, _⟩ := eq_zero_of_smul_ketBraProj_add_smul_one hcard2 hv hdiff
  exact sub_eq_zero.mp (Complex.ofReal_injective (by simpa using h1))

private lemma eq_depolarizingMap_of_forall_sharp {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {r : ℝ}
    (hΦ : ∀ Q : n → Matrix n n ℂ, IsSharpPOVM Q →
      ∀ x, adjointMap Φ (Q x) = uniformNoisyMeter Q r x) :
    Φ = depolarizingMap n r := by
  have hunit : ∀ v : EuclideanSpace ℂ n, ‖v‖ = 1 →
      ∃ r' : ℝ, adjointMap Φ (ketBraProj v) =
        (r' : ℂ) • ketBraProj v + (((1 - r') / (Fintype.card n : ℝ) : ℝ) : ℂ) • 1 := by
    intro v hv
    obtain ⟨b, i₀, hi₀⟩ := exists_orthonormalBasis_extending_unit hv
    let Q : n → Matrix n n ℂ := fun x ↦ ketBraProj (b x)
    have hQ : IsSharpPOVM Q := (isSharpPOVM_iff_exists_orthonormalBasis Q).mpr ⟨b, fun _ ↦ rfl⟩
    refine ⟨r, ?_⟩
    have hQx := hΦ Q hQ i₀
    simp only [Q, hi₀, uniformNoisyMeter_apply] at hQx
    exact hQx
  obtain ⟨r₀, hr₀⟩ := eq_depolarizingMap_of_forall_adjointMap_ketBraProj Φ hunit
  by_cases hcard1 : Fintype.card n = 1
  · rw [hr₀, depolarizingMap_eq_id_of_card_eq_one hcard1 r₀,
      depolarizingMap_eq_id_of_card_eq_one hcard1 r]
  · have hcard2 : 2 ≤ Fintype.card n := by
      have hpos : 0 < Fintype.card n := Fintype.card_pos
      omega
    let b := EuclideanSpace.basisFun n ℂ
    let Q : n → Matrix n n ℂ := fun x ↦ ketBraProj (b x)
    have hQ : IsSharpPOVM Q := (isSharpPOVM_iff_exists_orthonormalBasis Q).mpr ⟨b, fun _ ↦ rfl⟩
    have heq : r₀ = r := depolarizingMap_param_eq_of_eval hcard2 hQ fun x ↦ by
      rw [← adjointMap_depolarizingMap, ← hr₀]
      exact hΦ Q hQ x
    rw [hr₀, heq]

private lemma adjointMap_partialTrace_depolarizing_of_forall {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : ∀ Q : n → Matrix n n ℂ, IsSharpPOVM Q →
      ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ ∀ x, adjointMap Φ (Q x) = uniformNoisyMeter Q r x) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ Φ = depolarizingMap n r := by
  have hunit : ∀ v : EuclideanSpace ℂ n, ‖v‖ = 1 →
      ∃ r : ℝ, adjointMap Φ (ketBraProj v) =
        (r : ℂ) • ketBraProj v + (((1 - r) / (Fintype.card n : ℝ) : ℝ) : ℂ) • 1 := by
    intro v hv
    obtain ⟨b, i₀, hi₀⟩ := exists_orthonormalBasis_extending_unit hv
    let Q : n → Matrix n n ℂ := fun x ↦ ketBraProj (b x)
    have hQ : IsSharpPOVM Q := (isSharpPOVM_iff_exists_orthonormalBasis Q).mpr ⟨b, fun _ ↦ rfl⟩
    obtain ⟨r, _, _, hr⟩ := hΦ Q hQ
    refine ⟨r, ?_⟩
    have hQx := hr i₀
    simp only [Q, hi₀, uniformNoisyMeter_apply] at hQx
    exact hQx
  obtain ⟨r₀, hr₀⟩ := eq_depolarizingMap_of_forall_adjointMap_ketBraProj Φ hunit
  by_cases hcard1 : Fintype.card n = 1
  · refine ⟨1, zero_le_one, le_rfl, ?_⟩
    rw [hr₀, depolarizingMap_eq_id_of_card_eq_one hcard1 r₀, depolarizingMap_one]
  · have hcard2 : 2 ≤ Fintype.card n := by
      have hpos : 0 < Fintype.card n := Fintype.card_pos
      omega
    let b := EuclideanSpace.basisFun n ℂ
    let Q : n → Matrix n n ℂ := fun x ↦ ketBraProj (b x)
    have hQ : IsSharpPOVM Q := (isSharpPOVM_iff_exists_orthonormalBasis Q).mpr ⟨b, fun _ ↦ rfl⟩
    obtain ⟨r, hr0, hr1, hr⟩ := hΦ Q hQ
    have heq : r₀ = r := depolarizingMap_param_eq_of_eval hcard2 hQ fun x ↦ by
      rw [← adjointMap_depolarizingMap, ← hr₀]
      exact hr x
    rw [heq] at hr₀
    exact ⟨r, hr0, hr1, hr₀⟩

/-- **Marginal cloning-map uniform-noise characterization**: a linear map `Γ` produces uniformly
noisy marginals of every pair of sharp POVMs on its two subsystems iff both partial-trace
marginals of `Γ` are depolarizing maps with parameters in `[0, 1]`. -/
theorem partialTrace_depolarizing_iff {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (Γ : Matrix n n ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ) :
    (∀ (Q P : n → Matrix n n ℂ), IsSharpPOVM Q → IsSharpPOVM P →
      ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
        (∀ x, adjointMap Γ (Q x ⊗ₖ 1) = uniformNoisyMeter Q s x) ∧
        (∀ y, adjointMap Γ (1 ⊗ₖ P y) = uniformNoisyMeter P t y)) ↔
      ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
        partialTraceRightLinearMap n n ∘ₗ Γ = depolarizingMap n s ∧
        partialTraceLeftLinearMap n n ∘ₗ Γ = depolarizingMap n t := by
  constructor
  · intro h
    have hR : ∀ Q : n → Matrix n n ℂ, IsSharpPOVM Q →
        ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
          ∀ x, adjointMap (partialTraceRightLinearMap n n ∘ₗ Γ) (Q x) =
            uniformNoisyMeter Q s x := by
      intro Q hQ
      obtain ⟨s, _, hs0, hs1, _, _, hsQ, _⟩ := h Q Q hQ hQ
      refine ⟨s, hs0, hs1, fun x ↦ ?_⟩
      rw [adjointMap_comp, LinearMap.comp_apply, adjointMap_partialTraceRightLinearMap_aux]
      exact hsQ x
    have hL : ∀ P : n → Matrix n n ℂ, IsSharpPOVM P →
        ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
          ∀ y, adjointMap (partialTraceLeftLinearMap n n ∘ₗ Γ) (P y) =
            uniformNoisyMeter P t y := by
      intro P hP
      obtain ⟨_, t, _, _, ht0, ht1, _, htP⟩ := h P P hP hP
      refine ⟨t, ht0, ht1, fun y ↦ ?_⟩
      rw [adjointMap_comp, LinearMap.comp_apply, adjointMap_partialTraceLeftLinearMap_aux]
      exact htP y
    obtain ⟨s, hs0, hs1, hRs⟩ := adjointMap_partialTrace_depolarizing_of_forall hR
    obtain ⟨t, ht0, ht1, hLt⟩ := adjointMap_partialTrace_depolarizing_of_forall hL
    exact ⟨s, t, hs0, hs1, ht0, ht1, hRs, hLt⟩
  · rintro ⟨s, t, hs0, hs1, ht0, ht1, hRs, hLt⟩ Q P hQ hP
    refine ⟨s, t, hs0, hs1, ht0, ht1, fun x ↦ ?_, fun y ↦ ?_⟩
    · rw [← adjointMap_partialTraceRightLinearMap_aux n n, ← LinearMap.comp_apply,
        ← adjointMap_comp, hRs, adjointMap_depolarizingMap,
        ← uniformNoisyMeter_eq_depolarizingMap_of_sharp hQ]
    · rw [← adjointMap_partialTraceLeftLinearMap_aux n n, ← LinearMap.comp_apply,
        ← adjointMap_comp, hLt, adjointMap_depolarizingMap,
        ← uniformNoisyMeter_eq_depolarizingMap_of_sharp hP]

/-- **Cloning-channel uniform-noise characterization**: for a bipartite quantum channel `Γ`, the
induced POVM `xy ↦ adjointMap Γ (Q xy.1 ⊗ₖ P xy.2)` is an approximate joint POVM for
`(Q_s, P_t)` (with `s, t ∈ [0, 1]`) for every pair of sharp POVMs `Q, P` iff
`partialTraceRightLinearMap n n ∘ₗ Γ = depolarizingMap n s` and
`partialTraceLeftLinearMap n n ∘ₗ Γ = depolarizingMap n t` for some `s, t ∈ [0, 1]`. -/
theorem isQuantumChannel_partialTrace_depolarizing_iff {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] {Γ : Matrix n n ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ}
    (hΓ : IsQuantumChannel Γ) :
    (∀ (Q P : n → Matrix n n ℂ), IsSharpPOVM Q → IsSharpPOVM P →
      ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
        IsPOVM (fun xy : n × n ↦ adjointMap Γ (Q xy.1 ⊗ₖ P xy.2)) ∧
        (∀ x, ∑ y : n, adjointMap Γ (Q x ⊗ₖ P y) = uniformNoisyMeter Q s x) ∧
        (∀ y, ∑ x : n, adjointMap Γ (Q x ⊗ₖ P y) = uniformNoisyMeter P t y)) ↔
      ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
        partialTraceRightLinearMap n n ∘ₗ Γ = depolarizingMap n s ∧
        partialTraceLeftLinearMap n n ∘ₗ Γ = depolarizingMap n t := by
  rw [← partialTrace_depolarizing_iff Γ]
  constructor
  · intro h Q P hQ hP
    obtain ⟨s, t, hs0, hs1, ht0, ht1, _, hm1, hm2⟩ := h Q P hQ hP
    refine ⟨s, t, hs0, hs1, ht0, ht1, fun x ↦ ?_, fun y ↦ ?_⟩
    · have hx := hm1 x
      rw [← map_sum, ← kronecker_sum_right, hP.isPOVM.sum_eq_one] at hx
      exact hx
    · have hy := hm2 y
      rw [← map_sum, ← sum_kronecker_left, hQ.isPOVM.sum_eq_one] at hy
      exact hy
  · intro h Q P hQ hP
    obtain ⟨s, t, hs0, hs1, ht0, ht1, hm1, hm2⟩ := h Q P hQ hP
    refine ⟨s, t, hs0, hs1, ht0, ht1, isPOVM_iff.mpr ⟨fun xy ↦ ?_, ?_⟩,
      fun x ↦ ?_, fun y ↦ ?_⟩
    · exact hΓ.isCompletelyPositiveMap.adjointMap.isPositiveMap
        ((hQ.isPOVM.posSemidef xy.1).kronecker (hP.isPOVM.posSemidef xy.2))
    · rw [Fintype.sum_prod_type]
      have hsum : ∀ x, ∑ y : n, adjointMap Γ (Q x ⊗ₖ P y) = uniformNoisyMeter Q s x := fun x ↦ by
        rw [← map_sum, ← kronecker_sum_right, hP.isPOVM.sum_eq_one, hm1 x]
      simp_rw [hsum]
      exact (isPOVM_uniformNoisyMeter hQ.isPOVM hs0 hs1).sum_eq_one
    · rw [← map_sum, ← kronecker_sum_right, hP.isPOVM.sum_eq_one, hm1 x]
    · rw [← map_sum, ← sum_kronecker_left, hQ.isPOVM.sum_eq_one, hm2 y]

/-- Fixed-parameter version of `isQuantumChannel_partialTrace_depolarizing_iff`: for fixed
`s, t : ℝ`, `Γ` induces a joint POVM for `(Q_s, P_t)` for all sharp POVMs `Q, P` iff
`partialTraceRightLinearMap n n ∘ₗ Γ = depolarizingMap n s` and
`partialTraceLeftLinearMap n n ∘ₗ Γ = depolarizingMap n t`. -/
theorem isQuantumChannel_partialTrace_eq_depolarizingMap_iff {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] {Γ : Matrix n n ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ}
    (hΓ : IsQuantumChannel Γ) (s t : ℝ) :
    (∀ (Q P : n → Matrix n n ℂ), IsSharpPOVM Q → IsSharpPOVM P →
      IsPOVM (fun xy : n × n ↦ adjointMap Γ (Q xy.1 ⊗ₖ P xy.2)) ∧
      (∀ x, ∑ y : n, adjointMap Γ (Q x ⊗ₖ P y) = uniformNoisyMeter Q s x) ∧
      (∀ y, ∑ x : n, adjointMap Γ (Q x ⊗ₖ P y) = uniformNoisyMeter P t y)) ↔
      partialTraceRightLinearMap n n ∘ₗ Γ = depolarizingMap n s ∧
        partialTraceLeftLinearMap n n ∘ₗ Γ = depolarizingMap n t := by
  constructor
  · intro h
    refine ⟨eq_depolarizingMap_of_forall_sharp fun Q hQ x ↦ ?_,
      eq_depolarizingMap_of_forall_sharp fun P hP y ↦ ?_⟩
    · obtain ⟨_, hm1, _⟩ := h Q Q hQ hQ
      rw [adjointMap_comp, LinearMap.comp_apply, adjointMap_partialTraceRightLinearMap_aux]
      have hx := hm1 x
      rw [← map_sum, ← kronecker_sum_right, hQ.isPOVM.sum_eq_one] at hx
      exact hx
    · obtain ⟨_, _, hm2⟩ := h P P hP hP
      rw [adjointMap_comp, LinearMap.comp_apply, adjointMap_partialTraceLeftLinearMap_aux]
      have hy := hm2 y
      rw [← map_sum, ← sum_kronecker_left, hP.isPOVM.sum_eq_one] at hy
      exact hy
  · rintro ⟨hRs, hLt⟩ Q P hQ hP
    refine ⟨isPOVM_iff.mpr ⟨fun xy ↦ ?_, ?_⟩, fun x ↦ ?_, fun y ↦ ?_⟩
    · exact hΓ.isCompletelyPositiveMap.adjointMap.isPositiveMap
        ((hQ.isPOVM.posSemidef xy.1).kronecker (hP.isPOVM.posSemidef xy.2))
    · rw [Fintype.sum_prod_type]
      have hx : ∀ x, ∑ y : n, adjointMap Γ (Q x ⊗ₖ P y) = adjointMap Γ (Q x ⊗ₖ 1) :=
        fun x ↦ by rw [← map_sum, ← kronecker_sum_right, hP.isPOVM.sum_eq_one]
      simp_rw [hx]
      rw [← map_sum, ← sum_kronecker_left, hQ.isPOVM.sum_eq_one, Matrix.one_kronecker_one]
      exact (isTracePreservingMap_iff_adjointMap_one _).mp hΓ.isTracePreservingMap
    · rw [← map_sum, ← kronecker_sum_right, hP.isPOVM.sum_eq_one,
        ← adjointMap_partialTraceRightLinearMap_aux n n, ← LinearMap.comp_apply,
        ← adjointMap_comp, hRs, adjointMap_depolarizingMap,
        ← uniformNoisyMeter_eq_depolarizingMap_of_sharp hQ]
    · rw [← map_sum, ← sum_kronecker_left, hQ.isPOVM.sum_eq_one,
        ← adjointMap_partialTraceLeftLinearMap_aux n n, ← LinearMap.comp_apply,
        ← adjointMap_comp, hLt, adjointMap_depolarizingMap,
        ← uniformNoisyMeter_eq_depolarizingMap_of_sharp hP]

/-- **Sequential-instrument uniform-noise characterization**: if a quantum instrument `J`
implements `uniformNoisyMeter Q s` (`s ∈ [0, 1]`) for a sharp POVM `Q`, then the sequential
measurement `(x, y) ↦ adjointMap (J x) (P y)` is an approximate joint POVM for `(Q_s, P_t)` for
every sharp POVM `P` iff `∑ x, J x = depolarizingMap n t` for some `t ∈ [0, 1]`. -/
theorem isQuantumInstrument_sum_depolarizing_iff {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] [Nonempty n] {Q : X → Matrix n n ℂ} (hQ : IsSharpPOVM Q)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)} (hJ : IsQuantumInstrument J)
    (hJs : ∀ x, adjointMap (J x) 1 = uniformNoisyMeter Q s x) :
    (∀ (P : n → Matrix n n ℂ), IsSharpPOVM P → ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      IsPOVM (fun xy : X × n ↦ adjointMap (J xy.1) (P xy.2)) ∧
      (∀ x, ∑ y : n, adjointMap (J x) (P y) = uniformNoisyMeter Q s x) ∧
      (∀ y, ∑ x : X, adjointMap (J x) (P y) = uniformNoisyMeter P t y)) ↔
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∑ x, J x = depolarizingMap n t := by
  constructor
  · intro h
    refine adjointMap_partialTrace_depolarizing_of_forall fun P hP ↦ ?_
    obtain ⟨t, ht0, ht1, _, _, hm2⟩ := h P hP
    refine ⟨t, ht0, ht1, fun y ↦ ?_⟩
    rw [adjointMap_sum, LinearMap.sum_apply]
    exact hm2 y
  · rintro ⟨t, ht0, ht1, hsum⟩ P hP
    refine ⟨t, ht0, ht1, isPOVM_iff.mpr ⟨fun xy ↦ ?_, ?_⟩, fun x ↦ ?_, fun y ↦ ?_⟩
    · exact (hJ.isCompletelyPositiveMap xy.1).adjointMap.isPositiveMap
        (hP.isPOVM.posSemidef xy.2)
    · rw [Fintype.sum_prod_type]
      simp_rw [← map_sum, hP.isPOVM.sum_eq_one, hJs]
      exact (isPOVM_uniformNoisyMeter hQ.isPOVM hs0 hs1).sum_eq_one
    · rw [← map_sum, hP.isPOVM.sum_eq_one, hJs x]
    · rw [← LinearMap.sum_apply, ← adjointMap_sum, hsum, adjointMap_depolarizingMap,
        ← uniformNoisyMeter_eq_depolarizingMap_of_sharp hP]

/-- Fixed-parameter version of `isQuantumInstrument_sum_depolarizing_iff`: for fixed `t : ℝ`, `J`
produces a joint POVM for `(Q_s, P_t)` for every sharp POVM `P` iff
`∑ x, J x = depolarizingMap n t`. -/
theorem isQuantumInstrument_sum_eq_depolarizingMap_iff {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] [Nonempty n] {Q : X → Matrix n n ℂ} {s t : ℝ}
    {J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)} (hJ : IsQuantumInstrument J)
    (hJs : ∀ x, adjointMap (J x) 1 = uniformNoisyMeter Q s x) :
    (∀ (P : n → Matrix n n ℂ), IsSharpPOVM P →
      IsPOVM (fun xy : X × n ↦ adjointMap (J xy.1) (P xy.2)) ∧
      (∀ x, ∑ y : n, adjointMap (J x) (P y) = uniformNoisyMeter Q s x) ∧
      (∀ y, ∑ x : X, adjointMap (J x) (P y) = uniformNoisyMeter P t y)) ↔
      ∑ x, J x = depolarizingMap n t := by
  constructor
  · intro h
    refine eq_depolarizingMap_of_forall_sharp fun P hP y ↦ ?_
    obtain ⟨_, _, hm2⟩ := h P hP
    rw [adjointMap_sum, LinearMap.sum_apply]
    exact hm2 y
  · intro hsum P hP
    refine ⟨isPOVM_iff.mpr ⟨fun xy ↦ ?_, ?_⟩, fun x ↦ ?_, fun y ↦ ?_⟩
    · exact (hJ.isCompletelyPositiveMap xy.1).adjointMap.isPositiveMap
        (hP.isPOVM.posSemidef xy.2)
    · rw [Fintype.sum_prod_type]
      simp_rw [← map_sum, hP.isPOVM.sum_eq_one]
      exact hJ.meter.sum_eq_one
    · rw [← map_sum, hP.isPOVM.sum_eq_one, hJs x]
    · rw [← LinearMap.sum_apply, ← adjointMap_sum, hsum, adjointMap_depolarizingMap,
        ← uniformNoisyMeter_eq_depolarizingMap_of_sharp hP]

end ClonerAndInstrumentChar

end Matrix
