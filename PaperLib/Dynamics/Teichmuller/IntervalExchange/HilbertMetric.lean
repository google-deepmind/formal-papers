module

public import PaperLib.Dynamics.Teichmuller.IntervalExchange.Induction

/-!
# Projective Hilbert-Ratio Contraction and Non-Vacuity Witnesses

Formalizes positive-cone mapping properties of nonnegative matrices, the projective Hilbert ratio
`R(x, y) = (max_α (x_α / y_α)) / (min_α (x_α / y_α))` on `ℝ_{>0}^𝒜`, Birkhoff's projective
contraction estimate `R(M x, M y) - 1 ≤ (1 - 1 / K) (R(x, y) - 1)` for positive matrices
`1 ≤ M_{α, β} ≤ K`, and concrete `Fin 2` witnesses for irreducibility, positivity, active
Rauzy–Veech induction steps, and strict projective ratios.

## Main declarations

* `Dynamics.isPosLengthVec_mulVec_of_nonneg_row_pos`, `Dynamics.isPosLengthVec_mulVec_of_one_le`:
  positive-cone preservation by nonnegative row-positive and strictly positive matrices.
* `Dynamics.hilbertProjRatio`, `Dynamics.one_le_hilbertProjRatio`,
  `Dynamics.hilbertProjRatio_eq_one_iff`: projective Hilbert ratio and collinearity criterion.
* `Dynamics.hilbertProjRatio_mulVec_sub_one_le`, `Dynamics.hilbertProjRatio_mulVec_le_sq`,
  `Dynamics.hilbertProjRatio_mulVec_contraction`: monotonicity, uniform cone diameter bound `K^2`,
  and Birkhoff strict contraction.
* `Dynamics.exists_fin_two_isIrreduciblePermPair_and_not`,
  `Dynamics.exists_fin_two_rauzyVeech_and_hilbert_witness`: nontrivial `Fin 2` witnesses.

## References

* Przemysław Berk, Frank Trujillo, *Rigidity for piece-wise smooth circle maps and certain
  GIETs*, arXiv:2210.14886 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace Dynamics

section ConeMapping
variable {𝒜 : Type*} [Fintype 𝒜]
/-- Any nonnegative matrix `A` with no zero rows maps `ℝ_{>0}^𝒜` into `ℝ_{>0}^𝒜`. -/
theorem isPosLengthVec_mulVec_of_nonneg_row_pos {A : Matrix 𝒜 𝒜 ℝ}
    (hA_nonneg : ∀ α β, 0 ≤ A α β) (hA_row : ∀ α, ∃ β, 0 < A α β)
    {x : 𝒜 → ℝ} (hx : IsPosLengthVec x) : IsPosLengthVec (A *ᵥ x) := fun α ↦ by
  obtain ⟨β₀, hβ₀⟩ := hA_row α; simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_pos' (fun β _ ↦ mul_nonneg (hA_nonneg α β) (hx β).le)
    ⟨β₀, Finset.mem_univ β₀, mul_pos hβ₀ (hx β₀)⟩

/-- Any matrix `M` with `1 ≤ M_{α, β}` maps `ℝ_{≥ 0}^𝒜 \ {0}` into `ℝ_{>0}^𝒜`. -/
theorem isPosLengthVec_mulVec_of_one_le {M : Matrix 𝒜 𝒜 ℝ}
    (hM_low : ∀ α β, 1 ≤ M α β) {u : 𝒜 → ℝ} (hu_nonneg : ∀ β, 0 ≤ u β) (hu_ne : u ≠ 0) :
    IsPosLengthVec (M *ᵥ u) := by
  have hex : ∃ β₀ : 𝒜, 0 < u β₀ := by
    by_contra hall; push Not at hall
    exact hu_ne (funext fun β ↦ le_antisymm (hall β) (hu_nonneg β))
  obtain ⟨β₀, hβ₀⟩ := hex; intro α; simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_pos' (fun β _ ↦ mul_nonneg (zero_le_one.trans (hM_low α β)) (hu_nonneg β))
    ⟨β₀, Finset.mem_univ β₀, mul_pos (zero_lt_one.trans_le (hM_low α β₀)) hβ₀⟩
end ConeMapping
section HilbertContraction
variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
/-- Projective Hilbert ratio `R(x, y) = (max_α (x_α / y_α)) / (min_α (x_α / y_α))`. -/
noncomputable def hilbertProjRatio (x y : 𝒜 → ℝ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty fun α ↦ x α / y α) /
    (Finset.univ.inf' Finset.univ_nonempty fun α ↦ x α / y α)

/-- Definitional formula for `Dynamics.hilbertProjRatio`. -/
lemma hilbertProjRatio_def (x y : 𝒜 → ℝ) : hilbertProjRatio x y =
    (Finset.univ.sup' Finset.univ_nonempty fun α ↦ x α / y α) /
      (Finset.univ.inf' Finset.univ_nonempty fun α ↦ x α / y α) := rfl

/-- The minimum coordinate ratio `min_α (x_α / y_α)` is strictly positive for positive vectors. -/
lemma inf_div_pos {x y : 𝒜 → ℝ} (hx : IsPosLengthVec x) (hy : IsPosLengthVec y) :
    0 < Finset.univ.inf' Finset.univ_nonempty fun α ↦ x α / y α :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun α _ ↦ div_pos (hx α) (hy α)

private lemma inf'_le_sup' (f : 𝒜 → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f ≤ Finset.univ.sup' Finset.univ_nonempty f := by
  obtain ⟨α₀⟩ := ‹Nonempty 𝒜›
  exact (Finset.inf'_le f (Finset.mem_univ α₀)).trans (Finset.le_sup' f (Finset.mem_univ α₀))

/-- For positive vectors `x, y ∈ ℝ_{>0}^𝒜`, `1 ≤ hilbertProjRatio x y`. -/
theorem one_le_hilbertProjRatio {x y : 𝒜 → ℝ} (hx : IsPosLengthVec x) (hy : IsPosLengthVec y) :
    1 ≤ hilbertProjRatio x y := by
  rw [hilbertProjRatio_def, one_le_div (inf_div_pos hx hy)]; exact inf'_le_sup' _

/-- Collinearity: `hilbertProjRatio x y = 1 ↔ ∃ c > 0, x = c • y` for `x, y ∈ ℝ_{>0}^𝒜`. -/
theorem hilbertProjRatio_eq_one_iff {x y : 𝒜 → ℝ} (hx : IsPosLengthVec x)
    (hy : IsPosLengthVec y) : hilbertProjRatio x y = 1 ↔ ∃ c : ℝ, 0 < c ∧ x = c • y := by
  let f : 𝒜 → ℝ := fun α ↦ x α / y α
  have hrMin : 0 < Finset.univ.inf' Finset.univ_nonempty f := inf_div_pos hx hy
  rw [hilbertProjRatio_def, div_eq_one_iff_eq hrMin.ne']
  refine ⟨fun heq ↦ ⟨Finset.univ.inf' Finset.univ_nonempty f, hrMin, funext fun α ↦ ?_⟩, ?_⟩
  · have hdiv : x α / y α = Finset.univ.inf' Finset.univ_nonempty f := le_antisymm
      ((Finset.le_sup' f (Finset.mem_univ α)).trans heq.le) (Finset.inf'_le f (Finset.mem_univ α))
    simpa only [Pi.smul_apply, smul_eq_mul] using (div_eq_iff (hy α).ne').mp hdiv
  · rintro ⟨c, _, rfl⟩; obtain ⟨α₀⟩ := ‹Nonempty 𝒜›
    have hsup : (Finset.univ.sup' Finset.univ_nonempty fun α ↦ (c • y) α / y α) = c :=
      le_antisymm (Finset.sup'_le _ _ fun α _ ↦ by simp [mul_div_cancel_right₀ c (hy α).ne'])
        ((by simp [mul_div_cancel_right₀ c (hy α₀).ne'] : c ≤ (c • y) α₀ / y α₀).trans
          (Finset.le_sup' (fun α ↦ (c • y) α / y α) (Finset.mem_univ α₀)))
    have hinf : (Finset.univ.inf' Finset.univ_nonempty fun α ↦ (c • y) α / y α) = c :=
      le_antisymm ((Finset.inf'_le (fun α ↦ (c • y) α / y α) (Finset.mem_univ α₀)).trans
          (by simp [mul_div_cancel_right₀ c (hy α₀).ne']))
        (Finset.le_inf' _ _ fun α _ ↦ by simp [mul_div_cancel_right₀ c (hy α).ne'])
    rw [hsup, hinf]

private lemma hilbertProjRatio_le_of_bounds {x y : 𝒜 → ℝ} {a b : ℝ} (ha : 0 < a)
    (hbd : ∀ α, a ≤ x α / y α ∧ x α / y α ≤ b) : hilbertProjRatio x y ≤ b / a := by
  let g : 𝒜 → ℝ := fun α ↦ x α / y α
  have hsup := Finset.sup'_le Finset.univ_nonempty g fun α _ ↦ (hbd α).2
  have hinf := Finset.le_inf' Finset.univ_nonempty g fun α _ ↦ (hbd α).1
  have hb : 0 ≤ b := (ha.le.trans (hinf.trans (inf'_le_sup' g))).trans hsup
  rw [hilbertProjRatio_def]
  exact (div_le_div_of_nonneg_right hsup (ha.trans_le hinf).le).trans
    (div_le_div_of_nonneg_left hb ha hinf)

/-- Projective monotonicity `R(A x, A y) - 1 ≤ R(x, y) - 1` for nonnegative row-positive `A`. -/
theorem hilbertProjRatio_mulVec_sub_one_le {A : Matrix 𝒜 𝒜 ℝ} (hA_nonneg : ∀ α β, 0 ≤ A α β)
    (hA_row : ∀ α, ∃ β, 0 < A α β) {x y : 𝒜 → ℝ} (hx : IsPosLengthVec x) (hy : IsPosLengthVec y) :
    hilbertProjRatio (A *ᵥ x) (A *ᵥ y) - 1 ≤ hilbertProjRatio x y - 1 := by
  let f : 𝒜 → ℝ := fun β ↦ x β / y β
  let rMin := Finset.univ.inf' Finset.univ_nonempty f
  let rMax := Finset.univ.sup' Finset.univ_nonempty f
  have hAy := isPosLengthVec_mulVec_of_nonneg_row_pos hA_nonneg hA_row hy
  have hrat : hilbertProjRatio (A *ᵥ x) (A *ᵥ y) ≤ rMax / rMin :=
    hilbertProjRatio_le_of_bounds (inf_div_pos hx hy) fun α ↦ by
      have hx_le : ∀ β : 𝒜, rMin * y β ≤ x β ∧ x β ≤ rMax * y β := fun β ↦
        ⟨(le_div_iff₀ (hy β)).mp (Finset.inf'_le f (Finset.mem_univ β)),
         (div_le_iff₀ (hy β)).mp (Finset.le_sup' f (Finset.mem_univ β))⟩
      refine ⟨(le_div_iff₀ (hAy α)).mpr ?_, (div_le_iff₀ (hAy α)).mpr ?_⟩ <;>
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum] <;>
        refine Finset.sum_le_sum fun β _ ↦ ?_
      · linarith [mul_le_mul_of_nonneg_left (hx_le β).1 (hA_nonneg α β)]
      · linarith [mul_le_mul_of_nonneg_left (hx_le β).2 (hA_nonneg α β)]
  rw [hilbertProjRatio_def (x := x) (y := y)]; linarith

/-- Uniform cone bound `R(M u, M w) ≤ K^2` when `1 ≤ M_{α, β} ≤ K` and `u, w ∈ ℝ_{≥0}^𝒜 \ {0}`. -/
theorem hilbertProjRatio_mulVec_le_sq {M : Matrix 𝒜 𝒜 ℝ} {K : ℝ}
    (hM : ∀ α β, 1 ≤ M α β ∧ M α β ≤ K) {u w : 𝒜 → ℝ} (hu_nonneg : ∀ β, 0 ≤ u β) (hu_ne : u ≠ 0)
    (hw_nonneg : ∀ β, 0 ≤ w β) (hw_ne : w ≠ 0) :
    hilbertProjRatio (M *ᵥ u) (M *ᵥ w) ≤ K ^ 2 := by
  obtain ⟨α₀⟩ := ‹Nonempty 𝒜›
  have hK_pos : 0 < K := zero_lt_one.trans_le ((hM α₀ α₀).1.trans (hM α₀ α₀).2)
  have hM_bd : ∀ {v : 𝒜 → ℝ}, (∀ β, 0 ≤ v β) → v ≠ 0 →
      0 < ∑ β, v β ∧ ∀ α, (∑ β, v β) ≤ (M *ᵥ v) α ∧ (M *ᵥ v) α ≤ K * ∑ β, v β := by
    intro v hv_nn hv_ne
    have hex : ∃ β₀, 0 < v β₀ := by
      by_contra hall; push Not at hall
      exact hv_ne (funext fun β ↦ le_antisymm (hall β) (hv_nn β))
    obtain ⟨β₀, hβ₀⟩ := hex
    refine ⟨Finset.sum_pos' (fun β _ ↦ hv_nn β) ⟨β₀, Finset.mem_univ β₀, hβ₀⟩, fun α ↦ ?_⟩
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun β _ ↦ by
        simpa using mul_le_mul_of_nonneg_right (hM α β).1 (hv_nn β),
      Finset.sum_le_sum fun β _ ↦ mul_le_mul_of_nonneg_right (hM α β).2 (hv_nn β)⟩
  obtain ⟨hu_s, hMu⟩ := hM_bd hu_nonneg hu_ne; obtain ⟨hw_s, hMw⟩ := hM_bd hw_nonneg hw_ne
  refine (hilbertProjRatio_le_of_bounds (div_pos hu_s (mul_pos hK_pos hw_s)) fun α ↦
    ⟨(div_le_div_of_nonneg_right (hMu α).1 (mul_pos hK_pos hw_s).le).trans
      (div_le_div_of_nonneg_left (hu_s.le.trans (hMu α).1) (hw_s.trans_le (hMw α).1) (hMw α).2),
     (div_le_div_of_nonneg_right (hMu α).2 (hw_s.trans_le (hMw α).1).le).trans
      (div_le_div_of_nonneg_left (mul_pos hK_pos hu_s).le hw_s (hMw α).1)⟩).trans_eq ?_
  have := hu_s.ne'; have := hw_s.ne'; have := hK_pos.ne'; field_simp

/-- Strict projective Birkhoff contraction: if `1 ≤ M_{α, β} ≤ K`, then
`R(M x, M y) - 1 ≤ (1 - 1 / K) * (R(x, y) - 1)` for all `x, y ∈ ℝ_{>0}^𝒜`. -/
theorem hilbertProjRatio_mulVec_contraction {M : Matrix 𝒜 𝒜 ℝ} {K : ℝ}
    (hM : ∀ α β, 1 ≤ M α β ∧ M α β ≤ K) {x y : 𝒜 → ℝ} (hx : IsPosLengthVec x)
    (hy : IsPosLengthVec y) :
    hilbertProjRatio (M *ᵥ x) (M *ᵥ y) - 1 ≤ (1 - 1 / K) * (hilbertProjRatio x y - 1) := by
  obtain ⟨α₀⟩ := ‹Nonempty 𝒜›
  have hK_pos : 0 < K := zero_lt_one.trans_le ((hM α₀ α₀).1.trans (hM α₀ α₀).2)
  let f : 𝒜 → ℝ := fun β ↦ x β / y β
  let rMin := Finset.univ.inf' Finset.univ_nonempty f
  let rMax := Finset.univ.sup' Finset.univ_nonempty f
  have hrMin : 0 < rMin := inf_div_pos hx hy
  have hy_s : 0 < ∑ β, y β := Finset.sum_pos (fun β _ ↦ hy β) Finset.univ_nonempty
  have hx_bd : ∀ β, rMin * y β ≤ x β ∧ x β ≤ rMax * y β := fun β ↦
    ⟨(le_div_iff₀ (hy β)).mp (Finset.inf'_le f (Finset.mem_univ β)),
     (div_le_iff₀ (hy β)).mp (Finset.le_sup' f (Finset.mem_univ β))⟩
  let c : ℝ := ∑ β, (x β - rMin * y β); let d : ℝ := ∑ β, (rMax * y β - x β)
  have hc_nn : 0 ≤ c := Finset.sum_nonneg fun β _ ↦ sub_nonneg.mpr (hx_bd β).1
  have hd_nn : 0 ≤ d := Finset.sum_nonneg fun β _ ↦ sub_nonneg.mpr (hx_bd β).2
  have hcd : c + d = (rMax - rMin) * ∑ β, y β := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hMy_pos : ∀ α, 0 < (M *ᵥ y) α := isPosLengthVec_mulVec_of_one_le (fun α β ↦ (hM α β).1)
    hy.nonneg (fun hc ↦ (hy α₀).ne' (congrFun hc α₀))
  have hMy_le : ∀ α, (M *ᵥ y) α ≤ K * ∑ β, y β := fun α ↦ by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun β _ ↦ mul_le_mul_of_nonneg_right (hM α β).2 (hy β).le
  have hlin : ∀ α (v : 𝒜 → ℝ), (∀ β, 0 ≤ v β) → ∑ β, v β ≤ (M *ᵥ v) α := fun α v hv ↦
    Finset.sum_le_sum fun β _ ↦ by simpa using mul_le_mul_of_nonneg_right (hM α β).1 (hv β)
  have hrat := hilbertProjRatio_le_of_bounds
    (add_pos_of_pos_of_nonneg hrMin (div_nonneg hc_nn (mul_pos hK_pos hy_s).le))
    (x := M *ᵥ x) (y := M *ᵥ y) (b := rMax - d / (K * ∑ β, y β)) fun α ↦ by
      have h1 : c ≤ (M *ᵥ x) α - rMin * (M *ᵥ y) α := by
        have hs : (M *ᵥ fun β ↦ x β - rMin * y β) α = (M *ᵥ x) α - rMin * (M *ᵥ y) α := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
          exact congrArg₂ _ rfl (Finset.sum_congr rfl fun _ _ ↦ by ring)
        exact hs ▸ hlin α _ fun β ↦ sub_nonneg.mpr (hx_bd β).1
      have h2 : d ≤ rMax * (M *ᵥ y) α - (M *ᵥ x) α := by
        have hs : (M *ᵥ fun β ↦ rMax * y β - x β) α = rMax * (M *ᵥ y) α - (M *ᵥ x) α := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
          exact congrArg₂ _ (Finset.sum_congr rfl fun _ _ ↦ by ring) rfl
        exact hs ▸ hlin α _ fun β ↦ sub_nonneg.mpr (hx_bd β).2
      have hc_div := (div_le_div_of_nonneg_left hc_nn (hMy_pos α) (hMy_le α)).trans
        (div_le_div_of_nonneg_right h1 (hMy_pos α).le)
      have hd_div := (div_le_div_of_nonneg_left hd_nn (hMy_pos α) (hMy_le α)).trans
        (div_le_div_of_nonneg_right h2 (hMy_pos α).le)
      rw [sub_div, mul_div_cancel_right₀ rMin (hMy_pos α).ne'] at hc_div
      rw [sub_div, mul_div_cancel_right₀ rMax (hMy_pos α).ne'] at hd_div
      exact ⟨by linarith, by linarith⟩
  have ha_pos := add_pos_of_pos_of_nonneg hrMin (div_nonneg hc_nn (mul_pos hK_pos hy_s).le)
  have hba_nn : 0 ≤ (rMax - d / (K * ∑ β, y β)) - (rMin + c / (K * ∑ β, y β)) := by
    have := one_le_hilbertProjRatio (isPosLengthVec_mulVec_of_one_le (fun α β ↦ (hM α β).1)
      hx.nonneg fun hc ↦ (hx α₀).ne' (congrFun hc α₀)) hMy_pos
    have h1 := (one_le_div ha_pos).mp (this.trans hrat); linarith
  have hsum_d : c / (K * ∑ β, y β) + d / (K * ∑ β, y β) = (1 / K) * (rMax - rMin) := by
    rw [← add_div, hcd]; have := hy_s.ne'; have := hK_pos.ne'; field_simp
  have hsub1 : (rMax - d / (K * ∑ β, y β)) / (rMin + c / (K * ∑ β, y β)) - 1 ≤
      ((1 - 1 / K) * (rMax - rMin)) / rMin := by
    rw [div_sub_one ha_pos.ne']
    exact (div_le_div_of_nonneg_left hba_nn hrMin
      (le_add_of_nonneg_right (div_nonneg hc_nn (mul_pos hK_pos hy_s).le))).trans
      (div_le_div_of_nonneg_right (by linarith) hrMin.le)
  have hrhs : ((1 - 1 / K) * (rMax - rMin)) / rMin = (1 - 1 / K) * (hilbertProjRatio x y - 1) := by
    rw [hilbertProjRatio_def, mul_div_assoc, sub_div, div_self hrMin.ne']
  linarith
end HilbertContraction
section Witnesses
private lemma fin_two_swap_irreducible :
    let e : Fin 2 ≃ Fin (Fintype.card (Fin 2)) := finCongr (Fintype.card_fin 2).symm
    IsIrreduciblePermPair ⟨e, (Equiv.swap 0 1).trans e⟩ := by
  intro e; rw [isIrreduciblePermPair_iff]; intro k hk1 hk2 heq
  obtain rfl : k = 1 := by change k < 2 at hk2; omega
  have hmem := Set.ext_iff.mp heq 0; simp [e] at hmem

/-- Nontrivial positive and negative witnesses for `IsIrreduciblePermPair` on `Fin 2`. -/
theorem exists_fin_two_isIrreduciblePermPair_and_not :
    (∃ π : PermPair (Fin 2), IsIrreduciblePermPair π) ∧
      (∃ π : PermPair (Fin 2), ¬ IsIrreduciblePermPair π) := by
  let e : Fin 2 ≃ Fin (Fintype.card (Fin 2)) := finCongr (Fintype.card_fin 2).symm
  refine ⟨⟨_, fin_two_swap_irreducible⟩, ⟨⟨e, e⟩, ?_⟩⟩
  rw [isIrreduciblePermPair_iff]; push Not; exact ⟨1, le_rfl, by decide, rfl⟩

/-- Nontrivial positive and negative witnesses for `IsPosLengthVec` on `Fin 2 → ℝ`, together with
an active Rauzy–Veech step witness and strict Hilbert projective ratio witness (`R > 1`). -/
theorem exists_fin_two_rauzyVeech_and_hilbert_witness :
    (∃ (π : PermPair (Fin 2)) (ℓ : Fin 2 → ℝ),
      2 ≤ Fintype.card (Fin 2) ∧ IsIrreduciblePermPair π ∧ IsPosLengthVec ℓ ∧
        ℓ (topRightLabel π) ≠ ℓ (botRightLabel π) ∧
        IsPosLengthVec (rauzyVeechStep π ℓ).2 ∧
        1 < hilbertProjRatio ℓ (rauzyVeechStep π ℓ).2) ∧
      (∃ ℓ : Fin 2 → ℝ, ¬ IsPosLengthVec ℓ) := by
  let e : Fin 2 ≃ Fin (Fintype.card (Fin 2)) := finCongr (Fintype.card_fin 2).symm
  let π : PermPair (Fin 2) := ⟨e, (Equiv.swap 0 1).trans e⟩
  let ℓ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 3
  have hπ : IsIrreduciblePermPair π := fin_two_swap_irreducible
  have hℓ : IsPosLengthVec ℓ := fun i ↦ by fin_cases i <;> simp [ℓ]
  have htop : topRightLabel π = 1 :=
    π.top.injective (Fin.ext (by rw [coe_top_topRightLabel]; decide))
  have hbot : botRightLabel π = 0 :=
    π.bot.injective (Fin.ext (by rw [coe_bot_botRightLabel]; decide))
  have hgt : ℓ (botRightLabel π) < ℓ (topRightLabel π) := by rw [htop, hbot]; simp [ℓ]
  have hne : ℓ (topRightLabel π) ≠ ℓ (botRightLabel π) := ne_of_gt hgt
  have hℓ' : IsPosLengthVec (rauzyVeechStep π ℓ).2 := isPosLengthVec_rauzyVeechStep hℓ hne
  have hne_one : hilbertProjRatio ℓ (rauzyVeechStep π ℓ).2 ≠ 1 := by
    rw [ne_eq, hilbertProjRatio_eq_one_iff hℓ hℓ']; rintro ⟨c, _, hc⟩
    have h0 := congrFun hc 0; have h1 := congrFun hc 1
    rw [rauzyVeechStep_of_typeZero hgt] at h0 h1; dsimp only [Pi.smul_apply, smul_eq_mul] at h0 h1
    have h0' : rvZeroLen π ℓ 0 = 1 := by
      rw [rvZeroLen_of_ne π ℓ (by rw [htop]; decide)]; simp [ℓ]
    have h1' : rvZeroLen π ℓ 1 = 2 := by
      rw [← htop, rvZeroLen_topRightLabel, htop, hbot]; simp [ℓ]; norm_num
    rw [h0', show ℓ 0 = 1 by simp [ℓ]] at h0; rw [h1', show ℓ 1 = 3 by simp [ℓ]] at h1; linarith
  refine ⟨⟨π, ℓ, by decide, hπ, hℓ, hne, hℓ',
    lt_of_le_of_ne (one_le_hilbertProjRatio hℓ hℓ') hne_one.symm⟩, ⟨fun _ ↦ 0, ?_⟩⟩
  rw [isPosLengthVec_iff]; push Not; exact ⟨0, le_rfl⟩
end Witnesses

end Dynamics
