module

public import PaperLib.Combinatorics.Hypergraph.WastefulColoring.JointRetention

/-!
# Tuple Correlation Bounds and First-Moment Estimates for Wasteful Coloring

Derives pure and mixed punctured-star tuple correlation bounds and proves the first-moment bounds
for surviving list sizes and punctured surviving color-vertex degrees under
`nibbleMeasure H L ℓ D θ` on a linear `k`-uniform hypergraph `H`:

1. **Pure and mixed tuple correlation bounds**:
   `abs_measureReal_edgeRetains_and_forall_sub_le`,
   `abs_measureReal_forall_puncturedVertexRetains_sub_le`, and
   `abs_measureReal_colored_and_punctured_sub_le`.
2. **Main expectation estimates**:
   `integral_card_puncturedSurvivingList_ge`, `integral_card_survivingList_ge`, and
   `integral_puncturedSurvivingDegree_le`, together with a concrete `fanoHypergraph` expectation
   witness `integral_card_survivingList_fanoHypergraph_ge`.

## Main declarations

- `TauCeti.UniformHypergraph.abs_measureReal_edgeRetains_and_forall_sub_le`,
  `TauCeti.UniformHypergraph.abs_measureReal_forall_puncturedVertexRetains_sub_le`,
  `TauCeti.UniformHypergraph.abs_measureReal_colored_and_punctured_sub_le`,
  `TauCeti.UniformHypergraph.integral_card_puncturedSurvivingList_ge`,
  `TauCeti.UniformHypergraph.integral_card_survivingList_ge`,
  `TauCeti.UniformHypergraph.integral_puncturedSurvivingDegree_le`,
  `TauCeti.UniformHypergraph.integral_card_survivingList_fanoHypergraph_ge`.

## References

* Anish Gupta, *A rate for the average vacancy of uniformly random matchings in linear
  hypergraphs*, arXiv:2609.26133 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.UniformHypergraph

/-! ### 1. Pure and Mixed Punctured-Star Tuple Correlation Bounds -/

section TupleCorrelations

variable {k : ℕ} {V : Type*} [DecidableEq V]

/-- Correlation bound for one hyperedge retaining color `δ` together with a pairwise disjoint
family of hyperedges retaining a distinct color `γ`. -/
lemma abs_measureReal_edgeRetains_and_forall_sub_le [Fintype V]
    {H : UniformHypergraph k V} (hlin : H.IsLinear) {L : Finset V → Finset ℕ}
    {ℓ D : ℕ} {θ : ℝ} (hk : 1 ≤ k) (hℓ_big : 4 * (k + 1) ^ 4 ≤ ℓ)
    (hL : ∀ h ∈ H.edges, #(L h) = ℓ) (hD : ∀ v : V, ∀ η : ℕ, H.colorDegree L v η ≤ D)
    (hDℓ : D ≤ ℓ) (hθ0 : 0 ≤ θ) (hθ_half : θ ≤ 1 / 2)
    {f : Finset V} (hf : f ∈ H.edges) {δ γ : ℕ} (hδ : δ ∈ L f) (hγ_f : γ ∈ L f) (hne_col : δ ≠ γ)
    {S : Finset V} (hSk : #S ≤ k) (g : V → Finset V)
    (hg_mem : ∀ w ∈ S, g w ∈ H.edges ∧ g w ≠ f ∧ γ ∈ L (g w))
    (hg_disj : ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → Disjoint (g w₁) (g w₂)) :
    |(nibbleMeasure H L ℓ D θ).real
        {ω | edgeRetains H L ω f δ ∧ ∀ w ∈ S, edgeRetains H L ω (g w) γ} -
        (nibbleRetentionProb k ℓ D θ) ^ (#S + 1)| ≤
      (6 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ)) * (θ / (ℓ : ℝ)) *
        (nibbleRetentionProb k ℓ D θ) ^ #S := by
  have hℓ : 1 ≤ ℓ :=
    Nat.one_le_of_lt (lt_of_lt_of_le (by positivity : 0 < 4 * (k + 1) ^ 4) hℓ_big)
  have hθ1 : θ ≤ 1 := by linarith
  set q : ℝ := θ / (ℓ : ℝ)
  have hq0 : 0 ≤ q := div_nonneg hθ0 (Nat.cast_nonneg ℓ)
  have hq_le_inv : q ≤ 1 / (ℓ : ℝ) := by
    dsimp only [q]
    exact div_le_div_of_nonneg_right hθ1 (Nat.cast_nonneg ℓ)
  have hq_quart : q ≤ 1 / 4 := by
    dsimp only [q]
    have hℓ4 : (4 : ℝ) ≤ (ℓ : ℝ) := by
      have h1 : 4 ≤ 4 * (k + 1) ^ 4 := Nat.le_mul_of_pos_right 4 (by positivity)
      exact_mod_cast h1.trans hℓ_big
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  have h1q_pos : 0 < 1 - q := by linarith
  have h1q_le1 : 1 - q ≤ 1 := by linarith
  have h12q_nn : 0 ≤ 1 - 2 * q := by linarith
  let E_g := S.image g
  let N_f0 := H.colorConflictNeighbors L f δ
  let N_fn : V → Finset (Finset V) := fun w ↦ H.colorConflictNeighbors L (g w) γ
  let N_f := N_f0 \ E_g
  let U_γ0 := S.biUnion N_fn
  let U_γ := U_γ0.erase f
  have hcard_split1 : #(N_f \ U_γ) + #(N_f ∩ U_γ) = #N_f :=
    card_sdiff_add_card_inter N_f U_γ
  have hcard_split2 : #(U_γ \ N_f) + #(N_f ∩ U_γ) = #U_γ := by
    rw [inter_comm]
    exact card_sdiff_add_card_inter U_γ N_f
  have hsum_A : #(N_f \ U_γ) + #(U_γ \ N_f) + 2 * #(N_f ∩ U_γ) = #N_f + #U_γ := by omega
  have hNf_le : #N_f ≤ #N_f0 := card_le_card sdiff_subset
  have hUγ_le : #U_γ ≤ ∑ w ∈ S, #(N_fn w) :=
    (card_erase_le).trans card_biUnion_le
  have hA_le_total : #N_f + #U_γ ≤ #N_f0 + ∑ w ∈ S, #(N_fn w) :=
    add_le_add hNf_le hUγ_le
  have hNf0_le_Nf : #N_f0 ≤ #N_f + #S := by
    have h1 : #N_f0 ≤ #(N_f0 \ E_g) + #E_g := card_le_card_sdiff_add_card
    have h2 : #E_g ≤ #S := card_image_le
    dsimp only [N_f]
    omega
  have hsum_le_Uγ : ∑ w ∈ S, #(N_fn w) ≤ #U_γ + 1 + #S * (#S - 1) * k ^ 2 := by
    have h1 : ∑ w ∈ S, #(N_fn w) ≤ #U_γ0 + #S * (#S - 1) * k ^ 2 :=
      sum_card_le_card_biUnion_add_mul S N_fn fun w₁ hw₁ w₂ hw₂ hne ↦
        hlin.card_inter_colorConflictNeighbors_le (hg_mem w₁ hw₁).1 (hg_mem w₂ hw₂).1
          (hg_disj w₁ hw₁ w₂ hw₂ hne) L γ
    have h2 : #U_γ0 ≤ #U_γ + 1 := by
      dsimp only [U_γ]
      by_cases hmem : f ∈ U_γ0
      · have hc := card_erase_add_one hmem
        omega
      · rw [erase_eq_of_notMem hmem]
        omega
    omega
  let m' : ℕ := #S + 1 + #S * (#S - 1) * k ^ 2
  have htotal_le_A : #N_f0 + ∑ w ∈ S, #(N_fn w) ≤ (#N_f + #U_γ) + m' := by
    dsimp only [m']
    omega
  have hm'_le : m' ≤ (k + 1) ^ 4 := by
    dsimp only [m']
    have h1 : #S ≤ k := hSk
    have h2 : #S * (#S - 1) ≤ k ^ 2 := by
      calc #S * (#S - 1) ≤ k * k := Nat.mul_le_mul hSk (by omega)
        _ = k ^ 2 := (sq k).symm
    have h3 : #S * (#S - 1) * k ^ 2 ≤ k ^ 4 := by
      calc #S * (#S - 1) * k ^ 2 ≤ k ^ 2 * k ^ 2 := Nat.mul_le_mul_right _ h2
        _ = k ^ 4 := by ring
    have h4 : k + 1 + k ^ 4 ≤ (k + 1) ^ 4 := by
      calc k + 1 + k ^ 4 ≤ k ^ 4 + 4 * k + 1 := by omega
        _ ≤ k ^ 4 + 4 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1 := by
            have hk3 : 0 ≤ 4 * k ^ 3 + 6 * k ^ 2 := by positivity
            omega
        _ = (k + 1) ^ 4 := by ring
    omega
  have hprod_kD :
      ((1 - q) ^ (k * D - #N_f0) * ∏ w ∈ S, (1 - q) ^ (k * D - #(N_fn w))) *
        (1 - q) ^ (#N_f0 + ∑ w ∈ S, #(N_fn w)) = (1 - q) ^ ((#S + 1) * (k * D)) := by
    rw [pow_add]
    have h1 : (1 - q) ^ (k * D - #N_f0) * (1 - q) ^ #N_f0 = (1 - q) ^ (k * D) := by
      rw [← pow_add, Nat.sub_add_cancel
        (card_colorConflictNeighbors_le hf fun v _ ↦ hD v δ)]
    have h2 : (∏ w ∈ S, (1 - q) ^ (k * D - #(N_fn w))) * (1 - q) ^ (∑ w ∈ S, #(N_fn w)) =
        (1 - q) ^ (#S * (k * D)) := by
      rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
      have heach : ∀ w ∈ S,
          (1 - q) ^ (k * D - #(N_fn w)) * (1 - q) ^ #(N_fn w) = (1 - q) ^ (k * D) := by
        intro w hw
        rw [← pow_add, Nat.sub_add_cancel
          (card_colorConflictNeighbors_le (hg_mem w hw).1 fun v _ ↦ hD v γ)]
      rw [prod_congr rfl heach, prod_const, ← pow_mul, mul_comm]
    calc ((1 - q) ^ (k * D - #N_f0) * ∏ w ∈ S, (1 - q) ^ (k * D - #(N_fn w))) *
          ((1 - q) ^ #N_f0 * (1 - q) ^ (∑ w ∈ S, #(N_fn w)))
        = ((1 - q) ^ (k * D - #N_f0) * (1 - q) ^ #N_f0) *
            ((∏ w ∈ S, (1 - q) ^ (k * D - #(N_fn w))) * (1 - q) ^ (∑ w ∈ S, #(N_fn w))) := by ring
      _ = (1 - q) ^ (k * D) * (1 - q) ^ (#S * (k * D)) := by rw [h1, h2]
      _ = (1 - q) ^ ((#S + 1) * (k * D)) := by
          rw [← pow_add]
          congr 1
          ring
  have hp_ret_pow : (nibbleRetentionProb k ℓ D θ) ^ (#S + 1) =
      q ^ (#S + 1) * ((1 - q) ^ (k * D - #N_f0) * ∏ w ∈ S, (1 - q) ^ (k * D - #(N_fn w))) *
        (1 - q) ^ (#N_f0 + ∑ w ∈ S, #(N_fn w)) := by
    rw [mul_assoc, hprod_kD, nibbleRetentionProb_def, mul_pow, ← pow_mul,
      mul_comm (k * D) (#S + 1)]
  rw [measureReal_edgeRetains_and_forall_same_color hk hℓ hL hθ0 hθ1 hf hδ hγ_f hne_col S g
    hg_mem hg_disj]
  set base : ℝ := q ^ (#S + 1) *
    ((1 - q) ^ (k * D - #N_f0) * ∏ w ∈ S, (1 - q) ^ (k * D - #(N_fn w)))
  have hbase_nn : 0 ≤ base :=
    mul_nonneg (pow_nonneg hq0 _)
      (mul_nonneg (pow_nonneg h1q_pos.le _) (prod_nonneg fun _ _ ↦ pow_nonneg h1q_pos.le _))
  set P_joint : ℝ := base * (1 - q) ^ (#(N_f \ U_γ) + #(U_γ \ N_f)) * (1 - 2 * q) ^ #(N_f ∩ U_γ)
  have hPj_le_A : P_joint ≤ base * (1 - q) ^ (#N_f + #U_γ) := by
    have h12_le_sq : 1 - 2 * q ≤ (1 - q) ^ 2 := by nlinarith [sq_nonneg q]
    calc P_joint
        ≤ base * (1 - q) ^ (#(N_f \ U_γ) + #(U_γ \ N_f)) *
            ((1 - q) ^ 2) ^ #(N_f ∩ U_γ) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h12q_nn h12_le_sq _)
            (mul_nonneg hbase_nn (pow_nonneg h1q_pos.le _))
      _ = base * (1 - q) ^ (#(N_f \ U_γ) + #(U_γ \ N_f) + 2 * #(N_f ∩ U_γ)) := by
          rw [mul_assoc, ← pow_mul, ← pow_add]
      _ = base * (1 - q) ^ (#N_f + #U_γ) := by rw [hsum_A]
  have hm'q : (m' : ℝ) * q ≤ 1 / 2 := by
    dsimp only [q]
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
    rw [← mul_div_assoc, div_le_iff₀ hℓ_pos]
    have hmR : (m' : ℝ) ≤ ((k + 1 : ℕ) ^ 4 : ℝ) := by exact_mod_cast hm'_le
    have hℓR : (4 : ℝ) * ((k + 1 : ℕ) ^ 4 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_big
    nlinarith
  have hpow_up : (1 - q) ^ (#N_f + #U_γ) ≤
      (1 - q) ^ (#N_f0 + ∑ w ∈ S, #(N_fn w)) * ((1 - q) ^ m')⁻¹ := by
    rw [le_mul_inv_iff₀ (pow_pos h1q_pos m'), ← pow_add]
    exact pow_le_pow_of_le_one h1q_pos.le h1q_le1 htotal_le_A
  have hpret_nn : 0 ≤ (nibbleRetentionProb k ℓ D θ) ^ (#S + 1) :=
    pow_nonneg (mul_nonneg hq0 (pow_nonneg h1q_pos.le _)) _
  have hpret_le_q : nibbleRetentionProb k ℓ D θ ≤ q := by
    rw [nibbleRetentionProb_def]
    exact mul_le_of_le_one_right hq0 (pow_le_one₀ h1q_pos.le h1q_le1)
  have hup_diff : P_joint - (nibbleRetentionProb k ℓ D θ) ^ (#S + 1) ≤
      (6 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ)) * q * (nibbleRetentionProb k ℓ D θ) ^ #S := by
    have hPj_le2 : P_joint ≤ (nibbleRetentionProb k ℓ D θ) ^ (#S + 1) * ((1 - q) ^ m')⁻¹ := by
      calc P_joint ≤ base * (1 - q) ^ (#N_f + #U_γ) := hPj_le_A
        _ ≤ base * ((1 - q) ^ (#N_f0 + ∑ w ∈ S, #(N_fn w)) * ((1 - q) ^ m')⁻¹) :=
            mul_le_mul_of_nonneg_left hpow_up hbase_nn
        _ = (nibbleRetentionProb k ℓ D θ) ^ (#S + 1) * ((1 - q) ^ m')⁻¹ := by
            rw [hp_ret_pow]
            ring
    have hinv_le := pow_inv_sub_one_le hq0 hm'q
    have h1 : P_joint - (nibbleRetentionProb k ℓ D θ) ^ (#S + 1) ≤
        2 * (m' : ℝ) * q * (nibbleRetentionProb k ℓ D θ) ^ (#S + 1) := by
      nlinarith [mul_le_mul_of_nonneg_left hinv_le hpret_nn]
    have h2 : 2 * (m' : ℝ) * q * (nibbleRetentionProb k ℓ D θ) ^ (#S + 1) ≤
        (6 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ)) * q * (nibbleRetentionProb k ℓ D θ) ^ #S := by
      rw [pow_succ]
      have hmR : (m' : ℝ) ≤ ((k + 1 : ℝ) ^ 4) := by exact_mod_cast hm'_le
      have hpretS_nn : 0 ≤ (nibbleRetentionProb k ℓ D θ) ^ #S :=
        pow_nonneg (mul_nonneg hq0 (pow_nonneg h1q_pos.le _)) _
      calc 2 * (m' : ℝ) * q * ((nibbleRetentionProb k ℓ D θ) ^ #S * nibbleRetentionProb k ℓ D θ)
          = (2 * (m' : ℝ) * nibbleRetentionProb k ℓ D θ) *
              (q * (nibbleRetentionProb k ℓ D θ) ^ #S) := by ring
        _ ≤ (6 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ)) * (q * (nibbleRetentionProb k ℓ D θ) ^ #S) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hq0 hpretS_nn)
            have h3 : nibbleRetentionProb k ℓ D θ ≤ 1 / (ℓ : ℝ) := hpret_le_q.trans hq_le_inv
            have h4 : 2 * (m' : ℝ) ≤ 6 * ((k + 1 : ℝ) ^ 4) := by
              nlinarith [show (0 : ℝ) ≤ (k + 1 : ℝ) ^ 4 by positivity]
            calc 2 * (m' : ℝ) * nibbleRetentionProb k ℓ D θ
                ≤ (6 * ((k + 1 : ℝ) ^ 4)) * (1 / (ℓ : ℝ)) :=
                  mul_le_mul h4 h3 (mul_nonneg hq0 (pow_nonneg h1q_pos.le _)) (by positivity)
              _ = 6 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) := by ring
        _ = (6 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ)) * q * (nibbleRetentionProb k ℓ D θ) ^ #S := by
            ring
    exact h1.trans h2
  have hlo_diff : (nibbleRetentionProb k ℓ D θ) ^ (#S + 1) - P_joint ≤
      (6 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ)) * q * (nibbleRetentionProb k ℓ D θ) ^ #S := by
    let b : ℕ := #(N_f ∩ U_γ)
    have hb_le : b ≤ k * D :=
      (card_le_card (inter_subset_left.trans sdiff_subset)).trans
        (card_colorConflictNeighbors_le hf fun v _ ↦ hD v δ)
    have hPj_eq_ratio : P_joint =
        base * (1 - q) ^ (#N_f + #U_γ) * ((1 - 2 * q) / (1 - q) ^ 2) ^ b := by
      dsimp only [P_joint, b]
      rw [div_pow, ← pow_mul, ← hsum_A, pow_add, pow_add]
      have hne_den : ((1 - q) ^ (2 * #(N_f ∩ U_γ))) ≠ 0 := (pow_pos h1q_pos _).ne'
      field_simp [hne_den]
      rw [pow_add]
      ring
    have hbaseA_ge : (nibbleRetentionProb k ℓ D θ) ^ (#S + 1) ≤
        base * (1 - q) ^ (#N_f + #U_γ) := by
      rw [hp_ret_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one h1q_pos.le h1q_le1 hA_le_total) hbase_nn
    have hratio_ge : 1 - 4 * (b : ℝ) * q ^ 2 ≤ ((1 - 2 * q) / (1 - q) ^ 2) ^ b :=
      one_sub_pow_ratio_two_ge b hq0 (by linarith)
    have hratio_nn : 0 ≤ ((1 - 2 * q) / (1 - q) ^ 2) ^ b :=
      pow_nonneg (div_nonneg h12q_nn (sq_nonneg _)) b
    have hPj_ge : (nibbleRetentionProb k ℓ D θ) ^ (#S + 1) * (1 - 4 * (b : ℝ) * q ^ 2) ≤
        P_joint := by
      rw [hPj_eq_ratio]
      calc (nibbleRetentionProb k ℓ D θ) ^ (#S + 1) * (1 - 4 * (b : ℝ) * q ^ 2)
          ≤ (nibbleRetentionProb k ℓ D θ) ^ (#S + 1) * ((1 - 2 * q) / (1 - q) ^ 2) ^ b :=
            mul_le_mul_of_nonneg_left hratio_ge hpret_nn
        _ ≤ base * (1 - q) ^ (#N_f + #U_γ) * ((1 - 2 * q) / (1 - q) ^ 2) ^ b :=
            mul_le_mul_of_nonneg_right hbaseA_ge hratio_nn
    have h1 : (nibbleRetentionProb k ℓ D θ) ^ (#S + 1) - P_joint ≤
        4 * (b : ℝ) * q ^ 2 * (nibbleRetentionProb k ℓ D θ) ^ (#S + 1) := by linarith
    have hbq : 4 * (b : ℝ) * q ^ 2 * nibbleRetentionProb k ℓ D θ ≤
        (6 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ)) * q := by
      have hbR : (b : ℝ) ≤ (k : ℝ) * (ℓ : ℝ) := by
        have h1' : b ≤ k * ℓ := hb_le.trans (Nat.mul_le_mul_left k hDℓ)
        exact_mod_cast h1'
      have hq2 : q * nibbleRetentionProb k ℓ D θ ≤ (1 / (ℓ : ℝ)) ^ 2 := by
        calc q * nibbleRetentionProb k ℓ D θ ≤ q * q := mul_le_mul_of_nonneg_left hpret_le_q hq0
          _ ≤ (1 / (ℓ : ℝ)) * (1 / (ℓ : ℝ)) :=
              mul_le_mul hq_le_inv hq_le_inv hq0 (by positivity)
          _ = (1 / (ℓ : ℝ)) ^ 2 := (sq _).symm
      have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk_le4 : 4 * (k : ℝ) ≤ 6 * ((k + 1 : ℝ) ^ 4) := by
        have hk1 : (k : ℝ) ≤ (k + 1 : ℝ) ^ 4 := by
          calc (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
            _ ≤ ((k : ℝ) + 1) ^ 4 :=
                le_self_pow₀ (show (1 : ℝ) ≤ (k : ℝ) + 1 by
                  linarith [show (0 : ℝ) ≤ k by positivity]) (by decide)
        linarith
      calc 4 * (b : ℝ) * q ^ 2 * nibbleRetentionProb k ℓ D θ
          = 4 * (b : ℝ) * (q * nibbleRetentionProb k ℓ D θ) * q := by ring
        _ ≤ 4 * ((k : ℝ) * (ℓ : ℝ)) * ((1 / (ℓ : ℝ)) ^ 2) * q := by
            refine mul_le_mul_of_nonneg_right ?_ hq0
            exact mul_le_mul (by linarith) hq2
              (mul_nonneg hq0 (mul_nonneg hq0 (pow_nonneg h1q_pos.le _))) (by positivity)
        _ = (4 * (k : ℝ) / (ℓ : ℝ)) * q := by
            field_simp [hℓ_ne]
        _ ≤ (6 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ)) * q := by
            refine mul_le_mul_of_nonneg_right ?_ hq0
            exact div_le_div_of_nonneg_right hk_le4 (Nat.cast_nonneg ℓ)
    have hpretS_nn : 0 ≤ (nibbleRetentionProb k ℓ D θ) ^ #S :=
      pow_nonneg (mul_nonneg hq0 (pow_nonneg h1q_pos.le _)) _
    calc (nibbleRetentionProb k ℓ D θ) ^ (#S + 1) - P_joint
        ≤ 4 * (b : ℝ) * q ^ 2 * (nibbleRetentionProb k ℓ D θ) ^ (#S + 1) := h1
      _ = (4 * (b : ℝ) * q ^ 2 * nibbleRetentionProb k ℓ D θ) *
            (nibbleRetentionProb k ℓ D θ) ^ #S := by
          rw [pow_succ]
          ring
      _ ≤ ((6 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ)) * q) * (nibbleRetentionProb k ℓ D θ) ^ #S :=
          mul_le_mul_of_nonneg_right hbq hpretS_nn
      _ = (6 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ)) * q * (nibbleRetentionProb k ℓ D θ) ^ #S := by ring
  rw [abs_le]
  exact ⟨by linarith, hup_diff⟩

/-- Pure punctured-vertex-retention tuple correlation bound on `S ⊆ e` (`2 ≤ #S`). -/
lemma abs_measureReal_forall_puncturedVertexRetains_sub_le [Fintype V]
    {H : UniformHypergraph k V} (hlin : H.IsLinear) {L : Finset V → Finset ℕ}
    {ℓ D : ℕ} {θ : ℝ} (hk : 1 ≤ k) (hℓ_big : 4 * (k + 1) ^ 4 ≤ ℓ)
    (hL : ∀ h ∈ H.edges, #(L h) = ℓ) (hD : ∀ v : V, ∀ η : ℕ, H.colorDegree L v η ≤ D)
    (hDℓ : D ≤ ℓ) (hθ0 : 0 ≤ θ) (hθ_half : θ ≤ 1 / 2)
    {e : Finset V} (he : e ∈ H.edges) {γ : ℕ} (hγ : γ ∈ L e)
    {S : Finset V} (hSe : S ⊆ e) (hS2 : 2 ≤ #S) :
    |(nibbleMeasure H L ℓ D θ).real {ω | ∀ u ∈ S, puncturedVertexRetains H L ω e u γ} -
        ∏ u ∈ S, (nibbleMeasure H L ℓ D θ).real {ω | puncturedVertexRetains H L ω e u γ}| ≤
      3 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) := by
  have hℓ : 1 ≤ ℓ :=
    Nat.one_le_of_lt (lt_of_lt_of_le (by positivity : 0 < 4 * (k + 1) ^ 4) hℓ_big)
  have hθ1 : θ ≤ 1 := by linarith
  have hSk : #S ≤ k := (card_le_card hSe).trans_eq (H.edge_card e he)
  let P := nibbleMeasure H L ℓ D θ
  let F' : ↥S → Finset (Finset V) := fun u ↦ (H.colorIncEdges L u.val γ).erase e
  let PiS := Fintype.piFinset F'
  let ev : (∀ u : ↥S, Finset V) → Set (NibbleConfig H L) :=
    fun g ↦ {ω | ∀ u : ↥S, edgeRetains H L ω (g u) γ}
  have hunion : {ω : NibbleConfig H L | ∀ u ∈ S, puncturedVertexRetains H L ω e u γ} =
      ⋃ g ∈ PiS, ev g := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, PiS, Fintype.mem_piFinset,
      puncturedVertexRetains_def, ev]
    constructor
    · intro hall
      choose g hg_mem hg_ret using fun u : ↥S ↦ hall u.val u.property
      exact ⟨g, hg_mem, hg_ret⟩
    · rintro ⟨g, hg_mem, hg_ret⟩ u hu
      exact ⟨g ⟨u, hu⟩, hg_mem ⟨u, hu⟩, hg_ret ⟨u, hu⟩⟩
  have hpd : (PiS : Set (∀ u : ↥S, Finset V)).PairwiseDisjoint ev := by
    intro g₁ hg₁ g₂ hg₂ hne
    change Disjoint (ev g₁) (ev g₂)
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    have hex : ∃ u : ↥S, g₁ u ≠ g₂ u := by
      by_contra hall_eq
      push Not at hall_eq
      exact hne (funext hall_eq)
    rcases hex with ⟨u, hne_u⟩
    have hu₁ : u.val ∈ g₁ u :=
      (mem_colorIncEdges_iff.mp (mem_erase.mp (Fintype.mem_piFinset.mp (mem_coe.mp hg₁) u)).2).2.1
    have hu₂ : u.val ∈ g₂ u :=
      (mem_colorIncEdges_iff.mp (mem_erase.mp (Fintype.mem_piFinset.mp (mem_coe.mp hg₂) u)).2).2.1
    exact not_edgeRetains_of_not_disjoint hne_u (not_disjoint_iff.mpr ⟨u.val, hu₁, hu₂⟩)
      (h₁ u) (h₂ u)
  have hP_joint : P.real {ω | ∀ u ∈ S, puncturedVertexRetains H L ω e u γ} =
      ∑ g ∈ PiS, P.real (ev g) := by
    rw [hunion, measureReal_biUnion_finset hpd (fun _ _ ↦ (Set.to_countable _).measurableSet)]
  have hP_marg : ∏ u ∈ S, P.real {ω | puncturedVertexRetains H L ω e u γ} =
      ∑ _g ∈ PiS, (nibbleRetentionProb k ℓ D θ) ^ #S := by
    have heach : ∀ u : ↥S, P.real {ω | puncturedVertexRetains H L ω e u.val γ} =
        (#(F' u) : ℝ) * nibbleRetentionProb k ℓ D θ := by
      intro u
      rw [measureReal_puncturedVertexRetains hℓ hL hD hθ0 hθ1 he (hSe u.property) hγ]
      have he_mem : e ∈ H.colorIncEdges L u.val γ :=
          mem_colorIncEdges_iff.mpr ⟨he, hSe u.property, hγ⟩
      dsimp only [F']
      rw [card_erase_of_mem he_mem, ← colorDegree_def]
    rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset, Nat.cast_prod,
      ← Finset.prod_attach S]
    simp_rw [heach]
    rw [Finset.prod_mul_distrib, Finset.prod_const, card_attach, Finset.univ_eq_attach]
  rw [hP_joint, hP_marg, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let Good := PiS.filter fun g ↦ ∀ u₁ u₂ : ↥S, u₁ ≠ u₂ → Disjoint (g u₁) (g u₂)
  let Bad := PiS.filter fun g ↦ ¬ ∀ u₁ u₂ : ↥S, u₁ ≠ u₂ → Disjoint (g u₁) (g u₂)
  rw [← Finset.sum_filter_add_sum_filter_not PiS
    (fun g ↦ ∀ u₁ u₂ : ↥S, u₁ ≠ u₂ → Disjoint (g u₁) (g u₂))]
  have hprob_bds := nibbleProb_bounds (k := k) hℓ hDℓ hθ0 hθ1
  have hDq_le1 : (D : ℝ) * (θ / (ℓ : ℝ)) ≤ 1 := by
    have hDR : (D : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hDℓ
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
    rw [← mul_div_assoc, div_le_one hℓ_pos]
    nlinarith
  have hDpret_le1 : (D : ℝ) * nibbleRetentionProb k ℓ D θ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hprob_bds.2.1 (Nat.cast_nonneg D)).trans hDq_le1
  have hGood_card : #Good ≤ D ^ #S := by
    calc #Good ≤ #PiS := card_filter_le _ _
      _ = ∏ u : ↥S, #(F' u) := Fintype.card_piFinset _
      _ ≤ ∏ _u : ↥S, D := prod_le_prod fun u _ ↦ (card_erase_le).trans (hD u.val γ)
      _ = D ^ #S := by rw [prod_const, card_univ, Fintype.card_coe]
  have hgood_sum : ∑ g ∈ Good, |P.real (ev g) - (nibbleRetentionProb k ℓ D θ) ^ #S| ≤
      2 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) := by
    have heach : ∀ g ∈ Good,
        |P.real (ev g) - (nibbleRetentionProb k ℓ D θ) ^ #S| ≤
          2 * ((k + 1 : ℝ) ^ 4) * (θ / (ℓ : ℝ)) * (nibbleRetentionProb k ℓ D θ) ^ #S := by
      intro g hg
      rcases mem_filter.mp hg with ⟨hg_pi, hg_d⟩
      have hg_all := Fintype.mem_piFinset.mp hg_pi
      let g_ext : V → Finset V := fun u ↦ if hu : u ∈ S then g ⟨u, hu⟩ else ∅
      have hev_eq : ev g = {ω | ∀ u ∈ S, edgeRetains H L ω (g_ext u) γ} := by
        ext ω
        simp only [ev, Set.mem_ofPred_eq]
        constructor
        · intro hall u hu
          dsimp only [g_ext]
          rw [dite_eq_left hu]
          exact hall ⟨u, hu⟩
        · intro hall ⟨u, hu⟩
          have h := hall u hu
          dsimp only [g_ext] at h
          rwa [dite_eq_left hu] at h
      have hg_ext_mem : ∀ u ∈ S, g_ext u ∈ H.edges ∧ γ ∈ L (g_ext u) := by
        intro u hu
        dsimp only [g_ext]
        rw [dite_eq_left hu]
        rcases mem_colorIncEdges_iff.mp (mem_erase.mp (hg_all ⟨u, hu⟩)).2 with ⟨hgH, _, hγg⟩
        exact ⟨hgH, hγg⟩
      have hg_ext_disj : ∀ u₁ ∈ S, ∀ u₂ ∈ S, u₁ ≠ u₂ → Disjoint (g_ext u₁) (g_ext u₂) := by
        intro u₁ hu₁ u₂ hu₂ hne
        dsimp only [g_ext]
        rw [dite_eq_left hu₁, dite_eq_left hu₂]
        exact hg_d ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ fun hEq ↦ hne (congrArg Subtype.val hEq)
      rw [hev_eq]
      refine (abs_measureReal_forall_edgeRetains_same_color_sub_le hlin hk hℓ_big hL hD
        hθ0 hθ_half hSk g_ext γ hg_ext_mem hg_ext_disj).trans ?_
      have hm_le : ((#S * (#S - 1) * k ^ 2 : ℕ) : ℝ) ≤ (k + 1 : ℝ) ^ 4 := by
        have h1 : #S * (#S - 1) * k ^ 2 ≤ (k + 1) ^ 4 := by
          calc #S * (#S - 1) * k ^ 2
              ≤ (k + 1) * (k + 1) * (k + 1) ^ 2 :=
                Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
                  (Nat.pow_le_pow_left (by omega) 2)
            _ = (k + 1) ^ 4 := by ring
        exact_mod_cast h1
      have hnn : 0 ≤ (θ / (ℓ : ℝ)) * (nibbleRetentionProb k ℓ D θ) ^ #S :=
        mul_nonneg (div_nonneg hθ0 (Nat.cast_nonneg ℓ)) (pow_nonneg hprob_bds.1 _)
      nlinarith
    calc ∑ g ∈ Good, |P.real (ev g) - (nibbleRetentionProb k ℓ D θ) ^ #S|
        ≤ ∑ _g ∈ Good,
            (2 * ((k + 1 : ℝ) ^ 4) * (θ / (ℓ : ℝ)) * (nibbleRetentionProb k ℓ D θ) ^ #S) :=
          sum_le_sum heach
      _ = (#Good : ℝ) *
            (2 * ((k + 1 : ℝ) ^ 4) * (θ / (ℓ : ℝ)) * (nibbleRetentionProb k ℓ D θ) ^ #S) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ((D : ℝ) ^ #S) *
            (2 * ((k + 1 : ℝ) ^ 4) * (θ / (ℓ : ℝ)) * (nibbleRetentionProb k ℓ D θ) ^ #S) := by
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast hGood_card) ?_
          exact mul_nonneg (by positivity) (pow_nonneg hprob_bds.1 _)
      _ = (2 * ((k + 1 : ℝ) ^ 4) * (θ / (ℓ : ℝ))) *
            ((D : ℝ) * nibbleRetentionProb k ℓ D θ) ^ #S := by
          rw [mul_pow]
          ring
      _ ≤ (2 * ((k + 1 : ℝ) ^ 4) * (1 / (ℓ : ℝ))) * 1 := by
          refine mul_le_mul ?_ (pow_le_one₀ (mul_nonneg (Nat.cast_nonneg D) hprob_bds.1) hDpret_le1)
            (pow_nonneg (mul_nonneg (Nat.cast_nonneg D) hprob_bds.1) _) (by positivity)
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hθ1 (Nat.cast_nonneg ℓ)) (by positivity)
      _ = 2 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) := by ring
  have hbad_sum : ∑ g ∈ Bad, |P.real (ev g) - (nibbleRetentionProb k ℓ D θ) ^ #S| ≤
      ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) := by
    have heach_zero : ∀ g ∈ Bad, P.real (ev g) = 0 := by
      intro g hg
      rcases mem_filter.mp hg with ⟨hg_pi, hnot⟩
      push Not at hnot
      rcases hnot with ⟨u₁, u₂, hne, hnd⟩
      have hne_val : u₁.val ≠ u₂.val := fun hEq ↦ hne (Subtype.ext hEq)
      have hemp : ev g = ∅ := by
        ext ω
        simp only [ev, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hall
        have hg_ne : g u₁ ≠ g u₂ := by
          intro hEq
          have hg₁_er := Fintype.mem_piFinset.mp hg_pi u₁
          have hg₂_er := Fintype.mem_piFinset.mp hg_pi u₂
          have hpd_slice := hlin.pairwiseDisjoint_incEdges_erase_of_mem he
            (mem_coe.mpr (hSe u₁.property)) (mem_coe.mpr (hSe u₂.property)) hne_val
          have hm₁ : g u₁ ∈ (H.incEdges u₁.val).erase e :=
            mem_erase.mpr ⟨(mem_erase.mp hg₁_er).1,
              colorIncEdges_subset_incEdges H L u₁.val γ (mem_erase.mp hg₁_er).2⟩
          have hm₂ : g u₁ ∈ (H.incEdges u₂.val).erase e := by
            rw [hEq]
            exact mem_erase.mpr ⟨(mem_erase.mp hg₂_er).1,
              colorIncEdges_subset_incEdges H L u₂.val γ (mem_erase.mp hg₂_er).2⟩
          exact Finset.disjoint_left.mp hpd_slice hm₁ hm₂
        exact not_edgeRetains_of_not_disjoint hg_ne hnd (hall u₁) (hall u₂)
      rw [hemp, measureReal_empty]
    have hBad_card := card_not_pairwiseDisjoint_piFinset_le hlin hD he hSe hS2 γ
    have heach_le : ∀ g ∈ Bad,
        |P.real (ev g) - (nibbleRetentionProb k ℓ D θ) ^ #S| =
          (nibbleRetentionProb k ℓ D θ) ^ #S := by
      intro g hg
      rw [heach_zero g hg, zero_sub, abs_neg, abs_of_nonneg (pow_nonneg hprob_bds.1 _)]
    rw [Finset.sum_congr rfl heach_le, Finset.sum_const, nsmul_eq_mul]
    have hBadR : (#Bad : ℝ) ≤ ((k + 1 : ℝ) ^ 4) * ((D : ℝ) ^ (#S - 1)) := by
      have h1 : #Bad ≤ (k + 1) ^ 4 * D ^ (#S - 1) := by
        refine hBad_card.trans (Nat.mul_le_mul_right _ ?_)
        calc #S ^ 2 * k ≤ (k + 1) ^ 2 * (k + 1) :=
              Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)
          _ ≤ (k + 1) ^ 4 := by
              rw [show (k + 1) ^ 2 * (k + 1) = (k + 1) ^ 3 by ring]
              exact Nat.pow_le_pow_right (by positivity) (by decide)
      exact_mod_cast h1
    have hexp_split : #S - 1 + 1 = #S := by omega
    calc (#Bad : ℝ) * (nibbleRetentionProb k ℓ D θ) ^ #S
        ≤ (((k + 1 : ℝ) ^ 4) * ((D : ℝ) ^ (#S - 1))) *
            ((nibbleRetentionProb k ℓ D θ) ^ (#S - 1) * nibbleRetentionProb k ℓ D θ) := by
          rw [← pow_succ, hexp_split]
          exact mul_le_mul_of_nonneg_right hBadR (pow_nonneg hprob_bds.1 _)
      _ = ((k + 1 : ℝ) ^ 4) * nibbleRetentionProb k ℓ D θ *
            ((D : ℝ) * nibbleRetentionProb k ℓ D θ) ^ (#S - 1) := by
          rw [mul_pow]
          ring
      _ ≤ ((k + 1 : ℝ) ^ 4) * (1 / (ℓ : ℝ)) * 1 := by
          refine mul_le_mul ?_
            (pow_le_one₀ (mul_nonneg (Nat.cast_nonneg D) hprob_bds.1) hDpret_le1)
            (pow_nonneg (mul_nonneg (Nat.cast_nonneg D) hprob_bds.1) _) (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact hprob_bds.2.1.trans (div_le_div_of_nonneg_right hθ1 (Nat.cast_nonneg ℓ))
      _ = ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) := by ring
  calc ∑ g ∈ Good, |P.real (ev g) - (nibbleRetentionProb k ℓ D θ) ^ #S| +
        ∑ g ∈ Bad, |P.real (ev g) - (nibbleRetentionProb k ℓ D θ) ^ #S|
      ≤ 2 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) + ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) :=
        add_le_add hgood_sum hbad_sum
    _ = 3 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) := by ring

/-- Mixed correlation bound between `edgeOfficiallyColored H L ω f` and
`∀ w ∈ S, puncturedVertexRetains H L ω f w γ` for `S ⊆ f.erase v` (`1 ≤ #S`). -/
lemma abs_measureReal_colored_and_punctured_sub_le [Fintype V]
    {H : UniformHypergraph k V} (hlin : H.IsLinear) {L : Finset V → Finset ℕ}
    {ℓ D : ℕ} {θ : ℝ} (hk : 1 ≤ k) (hℓ_big : 4 * (k + 1) ^ 4 ≤ ℓ)
    (hL : ∀ h ∈ H.edges, #(L h) = ℓ) (hD : ∀ u : V, ∀ η : ℕ, H.colorDegree L u η ≤ D)
    (hDℓ : D ≤ ℓ) (hθ0 : 0 ≤ θ) (hθ_half : θ ≤ 1 / 2)
    {v : V} {γ : ℕ} {f : Finset V} (hf_inc : f ∈ H.colorIncEdges L v γ)
    {S : Finset V} (hSf : S ⊆ f.erase v) (hS1 : 1 ≤ #S) :
    |(nibbleMeasure H L ℓ D θ).real
        {ω | edgeOfficiallyColored H L ω f ∧ ∀ w ∈ S, puncturedVertexRetains H L ω f w γ} -
        nibbleColoredProb k ℓ D θ *
          ∏ w ∈ S, (nibbleMeasure H L ℓ D θ).real {ω | puncturedVertexRetains H L ω f w γ}| ≤
      8 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) := by
  rcases mem_colorIncEdges_iff.mp hf_inc with ⟨hf, _, hγ_f⟩
  have hℓ : 1 ≤ ℓ :=
    Nat.one_le_of_lt (lt_of_lt_of_le (by positivity : 0 < 4 * (k + 1) ^ 4) hℓ_big)
  have hθ1 : θ ≤ 1 := by linarith
  have hSe : S ⊆ f := hSf.trans (erase_subset v f)
  have hSk : #S ≤ k := (card_le_card hSe).trans_eq (H.edge_card f hf)
  let P := nibbleMeasure H L ℓ D θ
  let F' : ↥S → Finset (Finset V) := fun w ↦ (H.colorIncEdges L w.val γ).erase f
  let PiS := Fintype.piFinset F'
  let ev : ℕ × (∀ w : ↥S, Finset V) → Set (NibbleConfig H L) :=
    fun p ↦ {ω | edgeRetains H L ω f p.1 ∧ ∀ w : ↥S, edgeRetains H L ω (p.2 w) γ}
  have hunion : {ω : NibbleConfig H L |
      edgeOfficiallyColored H L ω f ∧ ∀ w ∈ S, puncturedVertexRetains H L ω f w γ} =
      ⋃ p ∈ L f ×ˢ PiS, ev p := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_product, PiS, Fintype.mem_piFinset,
      edgeOfficiallyColored_def, puncturedVertexRetains_def, ev]
    constructor
    · rintro ⟨⟨δ, hδ, hret_f⟩, hall⟩
      choose g hg_mem hg_ret using fun w : ↥S ↦ hall w.val w.property
      exact ⟨(δ, g), ⟨hδ, hg_mem⟩, hret_f, hg_ret⟩
    · rintro ⟨⟨δ, g⟩, ⟨hδ, hg_mem⟩, hret_f, hg_ret⟩
      exact ⟨⟨δ, hδ, hret_f⟩, fun w hw ↦ ⟨g ⟨w, hw⟩, hg_mem ⟨w, hw⟩, hg_ret ⟨w, hw⟩⟩⟩
  have hpd : ((L f ×ˢ PiS : Finset _) : Set _).PairwiseDisjoint ev := by
    intro p₁ hp₁ p₂ hp₂ hne
    change Disjoint (ev p₁) (ev p₂)
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    by_cases hcol : p₁.1 = p₂.1
    · have hex : ∃ w : ↥S, p₁.2 w ≠ p₂.2 w := by
        by_contra hall_eq
        push Not at hall_eq
        exact hne (Prod.ext hcol (funext hall_eq))
      rcases hex with ⟨w, hne_w⟩
      have hw₁ : w.val ∈ p₁.2 w :=
        (mem_colorIncEdges_iff.mp (mem_erase.mp
          (Fintype.mem_piFinset.mp (mem_product.mp (mem_coe.mp hp₁)).2 w)).2).2.1
      have hw₂ : w.val ∈ p₂.2 w :=
        (mem_colorIncEdges_iff.mp (mem_erase.mp
          (Fintype.mem_piFinset.mp (mem_product.mp (mem_coe.mp hp₂)).2 w)).2).2.1
      exact not_edgeRetains_of_not_disjoint hne_w (not_disjoint_iff.mpr ⟨w.val, hw₁, hw₂⟩)
        (h₁.2 w) (h₂.2 w)
    · exact hcol (edgeRetains_unique_color h₁.1 h₂.1)
  have hP_joint : P.real {ω |
      edgeOfficiallyColored H L ω f ∧ ∀ w ∈ S, puncturedVertexRetains H L ω f w γ} =
      ∑ p ∈ L f ×ˢ PiS, P.real (ev p) := by
    rw [hunion, measureReal_biUnion_finset hpd (fun _ _ ↦ (Set.to_countable _).measurableSet)]
  have hP_marg : nibbleColoredProb k ℓ D θ *
      ∏ w ∈ S, P.real {ω | puncturedVertexRetains H L ω f w γ} =
      ∑ _p ∈ L f ×ˢ PiS, (nibbleRetentionProb k ℓ D θ) ^ (#S + 1) := by
    have heach : ∀ w : ↥S, P.real {ω | puncturedVertexRetains H L ω f w.val γ} =
        (#(F' w) : ℝ) * nibbleRetentionProb k ℓ D θ := by
      intro w
      rw [measureReal_puncturedVertexRetains hℓ hL hD hθ0 hθ1 hf (hSe w.property) hγ_f]
      have hf_mem : f ∈ H.colorIncEdges L w.val γ :=
          mem_colorIncEdges_iff.mpr ⟨hf, hSe w.property, hγ_f⟩
      dsimp only [F']
      rw [card_erase_of_mem hf_mem, ← colorDegree_def]
    rw [Finset.sum_const, nsmul_eq_mul, card_product, hL f hf, Fintype.card_piFinset,
      Nat.cast_mul, Nat.cast_prod, ← Finset.prod_attach S]
    simp_rw [heach]
    rw [Finset.prod_mul_distrib, Finset.prod_const, card_attach, Finset.univ_eq_attach,
      nibbleColoredProb_def, pow_succ]
    ring
  rw [hP_joint, hP_marg, ← Finset.sum_sub_distrib, Finset.sum_product]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← Finset.add_sum_erase _ _ hγ_f]
  have hprob_bds := nibbleProb_bounds (k := k) hℓ hDℓ hθ0 hθ1
  have hDq_le1 : (D : ℝ) * (θ / (ℓ : ℝ)) ≤ 1 := by
    have hDR : (D : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hDℓ
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
    rw [← mul_div_assoc, div_le_one hℓ_pos]
    nlinarith
  have hDpret_le1 : (D : ℝ) * nibbleRetentionProb k ℓ D θ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hprob_bds.2.1 (Nat.cast_nonneg D)).trans hDq_le1
  have hPi_card : #PiS ≤ D ^ #S := by
    rw [Fintype.card_piFinset]
    calc ∏ w : ↥S, #(F' w) ≤ ∏ _w : ↥S, D :=
          prod_le_prod fun w _ ↦ (card_erase_le).trans (hD w.val γ)
      _ = D ^ #S := by rw [prod_const, card_univ, Fintype.card_coe]
  obtain ⟨w₀, hw₀S⟩ := card_pos.mp hS1
  have hsame_col : |∑ g ∈ PiS, (P.real (ev (γ, g)) - (nibbleRetentionProb k ℓ D θ) ^ (#S + 1))| ≤
      1 / (ℓ : ℝ) := by
    have hzero : ∀ g ∈ PiS, P.real (ev (γ, g)) = 0 := by
      intro g hg
      have hemp : ev (γ, g) = ∅ := by
        ext ω
        simp only [ev, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hf_ret, hg_ret⟩
        have hgw₀ := Fintype.mem_piFinset.mp hg ⟨w₀, hw₀S⟩
        have hne_fg : f ≠ g ⟨w₀, hw₀S⟩ := (mem_erase.mp hgw₀).1.symm
        have hw₀_g : w₀ ∈ g ⟨w₀, hw₀S⟩ :=
          (mem_colorIncEdges_iff.mp (mem_erase.mp hgw₀).2).2.1
        exact not_edgeRetains_of_not_disjoint hne_fg
          (not_disjoint_iff.mpr ⟨w₀, hSe hw₀S, hw₀_g⟩) hf_ret (hg_ret ⟨w₀, hw₀S⟩)
      rw [hemp, measureReal_empty]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have heach : ∀ g ∈ PiS,
        |P.real (ev (γ, g)) - (nibbleRetentionProb k ℓ D θ) ^ (#S + 1)| =
          (nibbleRetentionProb k ℓ D θ) ^ (#S + 1) := by
      intro g hg
      rw [hzero g hg, zero_sub, abs_neg, abs_of_nonneg (pow_nonneg hprob_bds.1 _)]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul, pow_succ]
    calc (#PiS : ℝ) * ((nibbleRetentionProb k ℓ D θ) ^ #S * nibbleRetentionProb k ℓ D θ)
        ≤ ((D : ℝ) ^ #S) * ((nibbleRetentionProb k ℓ D θ) ^ #S * nibbleRetentionProb k ℓ D θ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hPi_card)
            (mul_nonneg (pow_nonneg hprob_bds.1 _) hprob_bds.1)
      _ = ((D : ℝ) * nibbleRetentionProb k ℓ D θ) ^ #S * nibbleRetentionProb k ℓ D θ := by
          rw [mul_pow]
          ring
      _ ≤ 1 * (1 / (ℓ : ℝ)) := by
          refine mul_le_mul (pow_le_one₀ (mul_nonneg (Nat.cast_nonneg D) hprob_bds.1) hDpret_le1)
            ?_ hprob_bds.1 zero_le_one
          exact hprob_bds.2.1.trans (div_le_div_of_nonneg_right hθ1 (Nat.cast_nonneg ℓ))
      _ = 1 / (ℓ : ℝ) := one_mul _
  have hdiff_col_each : ∀ δ ∈ (L f).erase γ,
      |∑ g ∈ PiS, (P.real (ev (δ, g)) - (nibbleRetentionProb k ℓ D θ) ^ (#S + 1))| ≤
        7 * ((k + 1 : ℝ) ^ 4) / ((ℓ : ℝ) ^ 2) := by
    intro δ hδ_er
    rcases mem_erase.mp hδ_er with ⟨hne_col, hδL⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    let Good := PiS.filter fun g ↦ ∀ w₁ w₂ : ↥S, w₁ ≠ w₂ → Disjoint (g w₁) (g w₂)
    let Bad := PiS.filter fun g ↦ ¬ ∀ w₁ w₂ : ↥S, w₁ ≠ w₂ → Disjoint (g w₁) (g w₂)
    rw [← Finset.sum_filter_add_sum_filter_not PiS
      (fun g ↦ ∀ w₁ w₂ : ↥S, w₁ ≠ w₂ → Disjoint (g w₁) (g w₂))]
    have hgood_part : ∑ g ∈ Good,
        |P.real (ev (δ, g)) - (nibbleRetentionProb k ℓ D θ) ^ (#S + 1)| ≤
        6 * ((k + 1 : ℝ) ^ 4) / ((ℓ : ℝ) ^ 2) := by
      have heach : ∀ g ∈ Good,
          |P.real (ev (δ, g)) - (nibbleRetentionProb k ℓ D θ) ^ (#S + 1)| ≤
            (6 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ)) * (θ / (ℓ : ℝ)) *
              (nibbleRetentionProb k ℓ D θ) ^ #S := by
        intro g hg
        rcases mem_filter.mp hg with ⟨hg_pi, hg_d⟩
        have hg_all := Fintype.mem_piFinset.mp hg_pi
        let g_ext : V → Finset V := fun w ↦ if hw : w ∈ S then g ⟨w, hw⟩ else ∅
        have hev_eq : ev (δ, g) =
            {ω | edgeRetains H L ω f δ ∧ ∀ w ∈ S, edgeRetains H L ω (g_ext w) γ} := by
          ext ω
          simp only [ev, Set.mem_ofPred_eq]
          refine and_congr_right fun _ ↦ ⟨fun hall w hw ↦ ?_, fun hall ⟨w, hw⟩ ↦ ?_⟩
          · dsimp only [g_ext]
            rw [dite_eq_left hw]
            exact hall ⟨w, hw⟩
          · have h := hall w hw
            dsimp only [g_ext] at h
            rwa [dite_eq_left hw] at h
        have hg_ext_mem : ∀ w ∈ S, g_ext w ∈ H.edges ∧ g_ext w ≠ f ∧ γ ∈ L (g_ext w) := by
          intro w hw
          dsimp only [g_ext]
          rw [dite_eq_left hw]
          rcases mem_erase.mp (hg_all ⟨w, hw⟩) with ⟨hne_f, hinc⟩
          rcases mem_colorIncEdges_iff.mp hinc with ⟨hgH, _, hγg⟩
          exact ⟨hgH, hne_f, hγg⟩
        have hg_ext_disj : ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → Disjoint (g_ext w₁) (g_ext w₂) := by
          intro w₁ hw₁ w₂ hw₂ hne
          dsimp only [g_ext]
          rw [dite_eq_left hw₁, dite_eq_left hw₂]
          exact hg_d ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ fun hEq ↦ hne (congrArg Subtype.val hEq)
        rw [hev_eq]
        exact abs_measureReal_edgeRetains_and_forall_sub_le hlin hk hℓ_big hL hD hDℓ
          hθ0 hθ_half hf hδL hγ_f hne_col hSk g_ext hg_ext_mem hg_ext_disj
      have hGood_le : #Good ≤ D ^ #S := (card_filter_le _ _).trans hPi_card
      calc ∑ g ∈ Good, |P.real (ev (δ, g)) - (nibbleRetentionProb k ℓ D θ) ^ (#S + 1)|
          ≤ ∑ _g ∈ Good, ((6 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ)) * (θ / (ℓ : ℝ)) *
              (nibbleRetentionProb k ℓ D θ) ^ #S) := sum_le_sum heach
        _ = (#Good : ℝ) * ((6 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ)) * (θ / (ℓ : ℝ)) *
              (nibbleRetentionProb k ℓ D θ) ^ #S) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ((D : ℝ) ^ #S) * ((6 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ)) * (θ / (ℓ : ℝ)) *
              (nibbleRetentionProb k ℓ D θ) ^ #S) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hGood_le)
              (mul_nonneg (mul_nonneg (by positivity) (div_nonneg hθ0 (Nat.cast_nonneg ℓ)))
                (pow_nonneg hprob_bds.1 _))
        _ = ((6 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ)) * (θ / (ℓ : ℝ))) *
              ((D : ℝ) * nibbleRetentionProb k ℓ D θ) ^ #S := by
            rw [mul_pow]
            ring
        _ ≤ ((6 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ)) * (1 / (ℓ : ℝ))) * 1 := by
            refine mul_le_mul ?_
              (pow_le_one₀ (mul_nonneg (Nat.cast_nonneg D) hprob_bds.1) hDpret_le1)
              (pow_nonneg (mul_nonneg (Nat.cast_nonneg D) hprob_bds.1) _) (by positivity)
            exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hθ1 (Nat.cast_nonneg ℓ)) (by positivity)
        _ = 6 * ((k + 1 : ℝ) ^ 4) / ((ℓ : ℝ) ^ 2) := by ring
    have hbad_part : ∑ g ∈ Bad,
        |P.real (ev (δ, g)) - (nibbleRetentionProb k ℓ D θ) ^ (#S + 1)| ≤
        ((k + 1 : ℝ) ^ 4) / ((ℓ : ℝ) ^ 2) := by
      rcases lt_or_ge #S 2 with hS_lt2 | hS2
      · have hBad_emp : Bad = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro g hg
          rcases mem_filter.mp hg with ⟨_, hnot⟩
          push Not at hnot
          rcases hnot with ⟨w₁, w₂, hne, _⟩
          have hcard1 : #S ≤ 1 := by omega
          exact hne (Subtype.ext
              (Finset.card_le_one.mp hcard1 w₁.val w₁.property w₂.val w₂.property))
        rw [hBad_emp, sum_empty]
        positivity
      · have hzero : ∀ g ∈ Bad, P.real (ev (δ, g)) = 0 := by
          intro g hg
          rcases mem_filter.mp hg with ⟨hg_pi, hnot⟩
          push Not at hnot
          rcases hnot with ⟨w₁, w₂, hne, hnd⟩
          have hne_val : w₁.val ≠ w₂.val := fun hEq ↦ hne (Subtype.ext hEq)
          have hemp : ev (δ, g) = ∅ := by
            ext ω
            simp only [ev, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            rintro ⟨_, hall⟩
            have hg_ne : g w₁ ≠ g w₂ := by
              intro hEq
              have hg₁_er := Fintype.mem_piFinset.mp hg_pi w₁
              have hg₂_er := Fintype.mem_piFinset.mp hg_pi w₂
              have hpd_slice := hlin.pairwiseDisjoint_incEdges_erase_of_mem hf
                (mem_coe.mpr (hSe w₁.property)) (mem_coe.mpr (hSe w₂.property)) hne_val
              have hm₁ : g w₁ ∈ (H.incEdges w₁.val).erase f :=
                mem_erase.mpr ⟨(mem_erase.mp hg₁_er).1,
                  colorIncEdges_subset_incEdges H L w₁.val γ (mem_erase.mp hg₁_er).2⟩
              have hm₂ : g w₁ ∈ (H.incEdges w₂.val).erase f := by
                rw [hEq]
                exact mem_erase.mpr ⟨(mem_erase.mp hg₂_er).1,
                  colorIncEdges_subset_incEdges H L w₂.val γ (mem_erase.mp hg₂_er).2⟩
              exact Finset.disjoint_left.mp hpd_slice hm₁ hm₂
            exact not_edgeRetains_of_not_disjoint hg_ne hnd (hall w₁) (hall w₂)
          rw [hemp, measureReal_empty]
        have hBad_card := card_not_pairwiseDisjoint_piFinset_le hlin hD hf hSe hS2 γ
        have heach_le : ∀ g ∈ Bad,
            |P.real (ev (δ, g)) - (nibbleRetentionProb k ℓ D θ) ^ (#S + 1)| =
              (nibbleRetentionProb k ℓ D θ) ^ (#S + 1) := by
          intro g hg
          rw [hzero g hg, zero_sub, abs_neg, abs_of_nonneg (pow_nonneg hprob_bds.1 _)]
        rw [Finset.sum_congr rfl heach_le, Finset.sum_const, nsmul_eq_mul]
        have hBadR : (#Bad : ℝ) ≤ ((k + 1 : ℝ) ^ 4) * ((D : ℝ) ^ (#S - 1)) := by
          have h1 : #Bad ≤ (k + 1) ^ 4 * D ^ (#S - 1) := by
            refine hBad_card.trans (Nat.mul_le_mul_right _ ?_)
            calc #S ^ 2 * k ≤ (k + 1) ^ 2 * (k + 1) :=
                  Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)
              _ ≤ (k + 1) ^ 4 := by
                  rw [show (k + 1) ^ 2 * (k + 1) = (k + 1) ^ 3 by ring]
                  exact Nat.pow_le_pow_right (by positivity) (by decide)
          exact_mod_cast h1
        have hexp2 : #S - 1 + 2 = #S + 1 := by omega
        have hpret2 : (nibbleRetentionProb k ℓ D θ) ^ 2 ≤ 1 / ((ℓ : ℝ) ^ 2) := by
          have h1 : nibbleRetentionProb k ℓ D θ ≤ 1 / (ℓ : ℝ) :=
            hprob_bds.2.1.trans (div_le_div_of_nonneg_right hθ1 (Nat.cast_nonneg ℓ))
          calc (nibbleRetentionProb k ℓ D θ) ^ 2 ≤ (1 / (ℓ : ℝ)) ^ 2 :=
                pow_le_pow_left₀ hprob_bds.1 h1 2
            _ = 1 / ((ℓ : ℝ) ^ 2) := by ring
        calc (#Bad : ℝ) * (nibbleRetentionProb k ℓ D θ) ^ (#S + 1)
            ≤ (((k + 1 : ℝ) ^ 4) * ((D : ℝ) ^ (#S - 1))) *
                ((nibbleRetentionProb k ℓ D θ) ^ (#S - 1) *
                  (nibbleRetentionProb k ℓ D θ) ^ 2) := by
              rw [← pow_add, hexp2]
              exact mul_le_mul_of_nonneg_right hBadR (pow_nonneg hprob_bds.1 _)
          _ = ((k + 1 : ℝ) ^ 4) * (nibbleRetentionProb k ℓ D θ) ^ 2 *
                ((D : ℝ) * nibbleRetentionProb k ℓ D θ) ^ (#S - 1) := by
              rw [mul_pow]
              ring
          _ ≤ ((k + 1 : ℝ) ^ 4) * (1 / ((ℓ : ℝ) ^ 2)) * 1 := by
              refine mul_le_mul
                (mul_le_mul_of_nonneg_left hpret2 (by positivity))
                (pow_le_one₀ (mul_nonneg (Nat.cast_nonneg D) hprob_bds.1) hDpret_le1)
                (pow_nonneg (mul_nonneg (Nat.cast_nonneg D) hprob_bds.1) _) (by positivity)
          _ = ((k + 1 : ℝ) ^ 4) / ((ℓ : ℝ) ^ 2) := by ring
    calc ∑ g ∈ Good, |P.real (ev (δ, g)) - (nibbleRetentionProb k ℓ D θ) ^ (#S + 1)| +
          ∑ g ∈ Bad, |P.real (ev (δ, g)) - (nibbleRetentionProb k ℓ D θ) ^ (#S + 1)|
        ≤ 6 * ((k + 1 : ℝ) ^ 4) / ((ℓ : ℝ) ^ 2) + ((k + 1 : ℝ) ^ 4) / ((ℓ : ℝ) ^ 2) :=
          add_le_add hgood_part hbad_part
      _ = 7 * ((k + 1 : ℝ) ^ 4) / ((ℓ : ℝ) ^ 2) := by ring
  have hrest_sum : ∑ δ ∈ (L f).erase γ,
      |∑ g ∈ PiS, (P.real (ev (δ, g)) - (nibbleRetentionProb k ℓ D θ) ^ (#S + 1))| ≤
      7 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) := by
    have hcard_er : #((L f).erase γ) ≤ ℓ := (card_erase_le).trans_eq (hL f hf)
    have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc ∑ δ ∈ (L f).erase γ,
          |∑ g ∈ PiS, (P.real (ev (δ, g)) - (nibbleRetentionProb k ℓ D θ) ^ (#S + 1))|
        ≤ ∑ _δ ∈ (L f).erase γ, (7 * ((k + 1 : ℝ) ^ 4) / ((ℓ : ℝ) ^ 2)) :=
          sum_le_sum hdiff_col_each
      _ = (#((L f).erase γ) : ℝ) * (7 * ((k + 1 : ℝ) ^ 4) / ((ℓ : ℝ) ^ 2)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (ℓ : ℝ) * (7 * ((k + 1 : ℝ) ^ 4) / ((ℓ : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_er) (by positivity)
      _ = 7 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) := by
          field_simp [hℓ_ne]
  have h1_le_k4 : (1 : ℝ) / (ℓ : ℝ) ≤ ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) :=
    div_le_div_of_nonneg_right
      (one_le_pow₀ (show (1 : ℝ) ≤ (k : ℝ) + 1 by linarith [show (0 : ℝ) ≤ k by positivity]))
      (Nat.cast_nonneg ℓ)
  calc |∑ g ∈ PiS, (P.real (ev (γ, g)) - (nibbleRetentionProb k ℓ D θ) ^ (#S + 1))| +
        ∑ δ ∈ (L f).erase γ,
          |∑ g ∈ PiS, (P.real (ev (δ, g)) - (nibbleRetentionProb k ℓ D θ) ^ (#S + 1))|
      ≤ ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) + 7 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) :=
        add_le_add (hsame_col.trans h1_le_k4) hrest_sum
    _ = 8 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) := by ring

end TupleCorrelations

/-! ### 2. Main First-Moment Estimates for Surviving Lists and Punctured Degrees -/

section MainExpectationBounds

variable {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Lower bound on `∫ ω, (#(puncturedSurvivingList H L ω e) : ℝ) ∂(nibbleMeasure H L ℓ D θ)` for
every hyperedge `e ∈ H.edges` of a linear hypergraph `H`. -/
theorem integral_card_puncturedSurvivingList_ge {H : UniformHypergraph k V} (hlin : H.IsLinear)
    {L : Finset V → Finset ℕ} {ℓ D : ℕ} {θ : ℝ} (hk : 1 ≤ k) (hℓ_big : 4 * (k + 1) ^ 4 ≤ ℓ)
    (hL : ∀ f ∈ H.edges, #(L f) = ℓ) (hD : ∀ v : V, ∀ η : ℕ, H.colorDegree L v η ≤ D)
    (hDℓ : D ≤ ℓ) (hθ0 : 0 ≤ θ) (hθ_half : θ ≤ 1 / 2) {e : Finset V} (he : e ∈ H.edges) :
    (ℓ : ℝ) * (1 - nibbleForbidProb k ℓ D θ) ^ k - 3 * (2 ^ k : ℝ) * ((k + 1 : ℝ) ^ 4) ≤
      ∫ ω, (#(puncturedSurvivingList H L ω e) : ℝ) ∂(nibbleMeasure H L ℓ D θ) := by
  have hℓ : 1 ≤ ℓ :=
    Nat.one_le_of_lt (lt_of_lt_of_le (by positivity : 0 < 4 * (k + 1) ^ 4) hℓ_big)
  let P := nibbleMeasure H L ℓ D θ
  rw [show (fun ω ↦ (#(puncturedSurvivingList H L ω e) : ℝ)) =
      fun ω ↦ (#(@Finset.filter ℕ
        (fun γ ↦ ∀ u ∈ e, ¬ puncturedVertexForbid H L ω e u γ)
        (Classical.decPred _) (L e)) : ℝ) from rfl,
    integral_card_filter_eq_sum_measureReal P (L e)]
  have heach_γ : ∀ γ ∈ L e,
      (1 - nibbleForbidProb k ℓ D θ) ^ k -
          3 * (2 ^ k : ℝ) * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) ≤
        P.real {ω | ∀ u ∈ e, ¬ puncturedVertexForbid H L ω e u γ} := by
    intro γ hγ
    have hγP : γ ∈ nibblePalette H L := subset_nibblePalette_of_mem he hγ
    let A_ret : Set (NibbleConfig H L) := {ω | ∀ u ∈ e, ¬ puncturedVertexRetains H L ω e u γ}
    have hsplit : {ω : NibbleConfig H L | ∀ u ∈ e, ¬ puncturedVertexForbid H L ω e u γ} =
        A_ret ∩ {ω | ∀ u ∈ e, phantomCoin ω u γ = false} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, A_ret, puncturedVertexForbid_def, not_or,
        Bool.not_eq_true]
      exact ⟨fun h ↦ ⟨fun u hu ↦ (h u hu).1, fun u hu ↦ (h u hu).2⟩,
        fun h u hu ↦ ⟨h.1 u hu, h.2 u hu⟩⟩
    have hA_nonph : ∀ ⦃ω₁ ω₂ : NibbleConfig H L⦄,
        (∀ c : NibbleCoord H L, isNonPhantomCoord c = true → ω₁ c = ω₂ c) →
          (ω₁ ∈ A_ret ↔ ω₂ ∈ A_ret) := by
      intro ω₁ ω₂ hEq
      obtain ⟨ht, hr⟩ := eq_tentative_and_retCoin_of_nonPhantom hEq
      simp only [A_ret, Set.mem_ofPred_eq, puncturedVertexRetains_def, edgeRetains_def, ht, hr]
    rw [hsplit, measureReal_inter_forall_phantom_false hA_nonph e hγP]
    let p_ph : V → ℝ := fun u ↦
      (nibbleCoordMeasure H L ℓ D θ (Sum.inr (Sum.inr (u, ⟨γ, hγP⟩)))).real
        {z : NibbleVal H L | z ≠ nibbleValTrue}
    let r' : V → ℝ := fun u ↦ P.real {ω | puncturedVertexRetains H L ω e u γ}
    have hph_prod_bds : 0 ≤ ∏ u ∈ e, p_ph u ∧ ∏ u ∈ e, p_ph u ≤ 1 := by
      refine ⟨prod_nonneg fun u hu ↦ ?_, prod_le_one₀ (fun u hu ↦ ?_) fun u hu ↦ ?_⟩
      · exact (one_sub_punctured_mul_phantom_bounds hℓ hD hDℓ hθ0 hθ_half he hu hγ).1
      · exact (one_sub_punctured_mul_phantom_bounds hℓ hD hDℓ hθ0 hθ_half he hu hγ).1
      · exact (one_sub_punctured_mul_phantom_bounds hℓ hD hDℓ hθ0 hθ_half he hu hγ).2.1
    have hmain_ge : (1 - nibbleForbidProb k ℓ D θ) ^ k ≤
        (∏ u ∈ e, (1 - r' u)) * ∏ u ∈ e, p_ph u := by
      have hconst_prod : (1 - nibbleForbidProb k ℓ D θ) ^ k =
          ∏ _u ∈ e, (1 - nibbleForbidProb k ℓ D θ) := by
        rw [prod_const, H.edge_card e he]
      rw [hconst_prod, ← prod_mul_distrib]
      have h1f_nn : 0 ≤ 1 - nibbleForbidProb k ℓ D θ := by
        have hb := nibbleProb_bounds (k := k) hℓ hDℓ hθ0 (by linarith)
        linarith [hb.2.2.2.1, hb.2.2.2.2, hθ_half]
      refine prod_le_prod₀ (fun _ _ ↦ h1f_nn) fun u hu ↦ ?_
      dsimp only [r', P, p_ph]
      rw [measureReal_puncturedVertexRetains hℓ hL hD hθ0 (by linarith) he hu hγ]
      exact (one_sub_punctured_mul_phantom_bounds hℓ hD hDℓ hθ0 hθ_half he hu hγ).2.2.1
    have hA_exp : P.real A_ret =
        ∑ S ∈ e.powerset, (-1 : ℝ) ^ #S *
          P.real {ω | ∀ u ∈ S, puncturedVertexRetains H L ω e u γ} := by
      have hind_pt : ∀ ω : NibbleConfig H L,
          A_ret.indicator (1 : NibbleConfig H L → ℝ) ω =
            ∑ S ∈ e.powerset, (-1 : ℝ) ^ #S *
              ({ω' : NibbleConfig H L |
                ∀ u ∈ S, puncturedVertexRetains H L ω' e u γ} : Set _).indicator 1 ω := by
        intro ω
        let ind_u : V → ℝ := fun u ↦
          ({ω' : NibbleConfig H L | puncturedVertexRetains H L ω' e u γ} : Set _).indicator 1 ω
        have hlhs : A_ret.indicator (1 : NibbleConfig H L → ℝ) ω = ∏ u ∈ e, (1 - ind_u u) := by
          by_cases hω : ω ∈ A_ret
          · rw [Set.indicator_of_mem hω, Pi.one_apply]
            have hz : ∀ u ∈ e, 1 - ind_u u = 1 := by
              intro u hu
              have hn : ω ∉ ({ω' | puncturedVertexRetains H L ω' e u γ} : Set _) := hω u hu
              simp [ind_u, Set.indicator_of_notMem hn]
            rw [prod_congr rfl hz, prod_const_one]
          · rw [Set.indicator_of_notMem hω]
            dsimp only [A_ret, Set.mem_ofPred_eq] at hω
            push Not at hω
            rcases hω with ⟨u₀, hu₀, hret₀⟩
            refine (prod_eq_zero hu₀ ?_).symm
            have hm : ω ∈ ({ω' | puncturedVertexRetains H L ω' e u₀ γ} : Set _) := hret₀
            simp [ind_u, Set.indicator_of_mem hm]
        rw [hlhs, prod_one_sub_eq_sum_powerset e ind_u]
        refine sum_congr rfl fun S _ ↦ ?_
        congr 1
        by_cases hSω : ∀ u ∈ S, puncturedVertexRetains H L ω e u γ
        · have hmS : ω ∈ ({ω' | ∀ u ∈ S, puncturedVertexRetains H L ω' e u γ} : Set _) := hSω
          rw [Set.indicator_of_mem hmS, Pi.one_apply]
          have h1 : ∀ u ∈ S, ind_u u = 1 := fun u hu ↦ by
            have hmu : ω ∈ ({ω' | puncturedVertexRetains H L ω' e u γ} : Set _) := hSω u hu
            simp [ind_u, Set.indicator_of_mem hmu]
          rw [prod_congr rfl h1, prod_const_one]
        · have hnmS : ω ∉ ({ω' | ∀ u ∈ S, puncturedVertexRetains H L ω' e u γ} : Set _) := hSω
          rw [Set.indicator_of_notMem hnmS]
          push Not at hSω
          rcases hSω with ⟨u₀, hu₀, hn₀⟩
          refine prod_eq_zero hu₀ ?_
          have hnmu : ω ∉ ({ω' | puncturedVertexRetains H L ω' e u₀ γ} : Set _) := hn₀
          simp [ind_u, Set.indicator_of_notMem hnmu]
      rw [← integral_indicator_one (Set.to_countable A_ret).measurableSet]
      simp_rw [hind_pt]
      refine (integral_finset_sum e.powerset fun S _ ↦ ?_).trans ?_
      · exact ((integrable_const (1 : ℝ)).indicator (Set.to_countable _).measurableSet).const_mul _
      · refine sum_congr rfl fun S _ ↦ ?_
        rw [integral_const_mul, integral_indicator_one (Set.to_countable _).measurableSet]
    have hdiff_A : |P.real A_ret - ∏ u ∈ e, (1 - r' u)| ≤
        3 * (2 ^ k : ℝ) * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) := by
      rw [hA_exp, prod_one_sub_eq_sum_powerset e r', ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm_le : ∀ S ∈ e.powerset,
          |(-1 : ℝ) ^ #S * P.real {ω | ∀ u ∈ S, puncturedVertexRetains H L ω e u γ} -
              (-1 : ℝ) ^ #S * ∏ u ∈ S, r' u| ≤
            3 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) := by
        intro S hS
        rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        rcases lt_or_ge #S 2 with hS_lt2 | hS2
        · interval_cases hcard : #S
          · rw [card_eq_zero.mp hcard]
            simp only [notMem_empty, IsEmpty.forall_iff, implies_true, Set.ofPred_true,
              probReal_univ, prod_empty, sub_self, abs_zero]
            positivity
          · obtain ⟨u₀, rfl⟩ := card_eq_one.mp hcard
            simp only [mem_singleton, forall_eq, prod_singleton, r', sub_self, abs_zero]
            positivity
        · exact abs_measureReal_forall_puncturedVertexRetains_sub_le hlin hk hℓ_big hL hD hDℓ
            hθ0 hθ_half he hγ (mem_powerset.mp hS) hS2
      calc ∑ S ∈ e.powerset,
            |(-1 : ℝ) ^ #S * P.real {ω | ∀ u ∈ S, puncturedVertexRetains H L ω e u γ} -
                (-1 : ℝ) ^ #S * ∏ u ∈ S, r' u|
          ≤ ∑ _S ∈ e.powerset, (3 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ)) := sum_le_sum hterm_le
        _ = (2 ^ k : ℝ) * (3 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ)) := by
            rw [sum_const, card_powerset, H.edge_card e he, nsmul_eq_mul, Nat.cast_pow,
              Nat.cast_ofNat]
        _ = 3 * (2 ^ k : ℝ) * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) := by ring
    have hlo_A : ∏ u ∈ e, (1 - r' u) - 3 * (2 ^ k : ℝ) * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) ≤
        P.real A_ret := by linarith [(abs_le.mp hdiff_A).1]
    have hmul := mul_le_mul_of_nonneg_right hlo_A hph_prod_bds.1
    have herr_shrink :
        (3 * (2 ^ k : ℝ) * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ)) * ∏ u ∈ e, p_ph u ≤
          3 * (2 ^ k : ℝ) * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) :=
      mul_le_of_le_one_right (by positivity) hph_prod_bds.2
    change _ ≤ P.real A_ret * ∏ u ∈ e, p_ph u
    linarith
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc (ℓ : ℝ) * (1 - nibbleForbidProb k ℓ D θ) ^ k - 3 * (2 ^ k : ℝ) * ((k + 1 : ℝ) ^ 4)
      = ∑ _γ ∈ L e, ((1 - nibbleForbidProb k ℓ D θ) ^ k -
          3 * (2 ^ k : ℝ) * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ)) := by
        rw [sum_const, hL e he, nsmul_eq_mul]
        field_simp [hℓ_ne]
    _ ≤ ∑ γ ∈ L e, P.real {ω | ∀ u ∈ e, ¬ puncturedVertexForbid H L ω e u γ} :=
        sum_le_sum heach_γ

/-- **First-Moment Lower Bound for Surviving Lists**: for every `e ∈ H.edges` in a linear
`k`-uniform hypergraph (`1 ≤ k`, `4 * (k + 1) ^ 4 ≤ ℓ`, `D ≤ ℓ`, `0 ≤ θ ≤ 1 / 2`),
`∫ ω, (#(survivingList H L ω e) : ℝ) ∂P ≥ ℓ * (1 - q_forb) ^ k - nibbleExpError k`. -/
theorem integral_card_survivingList_ge {H : UniformHypergraph k V} (hlin : H.IsLinear)
    {L : Finset V → Finset ℕ} {ℓ D : ℕ} {θ : ℝ} (hk : 1 ≤ k) (hℓ_big : 4 * (k + 1) ^ 4 ≤ ℓ)
    (hL : ∀ f ∈ H.edges, #(L f) = ℓ) (hD : ∀ v : V, ∀ η : ℕ, H.colorDegree L v η ≤ D)
    (hDℓ : D ≤ ℓ) (hθ0 : 0 ≤ θ) (hθ_half : θ ≤ 1 / 2) {e : Finset V} (he : e ∈ H.edges) :
    (ℓ : ℝ) * (1 - nibbleForbidProb k ℓ D θ) ^ k - nibbleExpError k ≤
      ∫ ω, (#(survivingList H L ω e) : ℝ) ∂(nibbleMeasure H L ℓ D θ) := by
  let P := nibbleMeasure H L ℓ D θ
  have hint_surv : Integrable (fun ω ↦ (#(survivingList H L ω e) : ℝ)) P := by
    refine Integrable.of_bound
      (show Measurable _ from fun s _ ↦ (Set.to_countable _).measurableSet).aestronglyMeasurable
      (ℓ : ℝ) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (card_le_card (survivingList_subset H L ω e)).trans_eq (hL e he)
  have hint_punc : Integrable (fun ω ↦ (#(puncturedSurvivingList H L ω e) : ℝ)) P := by
    refine Integrable.of_bound
      (show Measurable _ from fun s _ ↦ (Set.to_countable _).measurableSet).aestronglyMeasurable
      (ℓ : ℝ) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hsub : puncturedSurvivingList H L ω e ⊆ L e := fun _ hγ ↦
      (mem_puncturedSurvivingList_iff.mp hγ).1
    exact_mod_cast (card_le_card hsub).trans_eq (hL e he)
  have hpunc_le : ∫ ω, (#(puncturedSurvivingList H L ω e) : ℝ) ∂P ≤
      ∫ ω, (#(survivingList H L ω e) : ℝ) ∂P + 1 := by
    have hconst1 : ∫ _ω, (1 : ℝ) ∂P = 1 := by
      rw [integral_const, probReal_univ, one_smul]
    rw [← hconst1, ← integral_add hint_surv (integrable_const 1)]
    refine integral_mono hint_punc (hint_surv.add (integrable_const 1)) fun ω ↦ ?_
    exact_mod_cast card_puncturedSurvivingList_le_succ H L ω e
  have hpunc_ge := integral_card_puncturedSurvivingList_ge hlin hk hℓ_big hL hD hDℓ hθ0 hθ_half he
  have herr_ge : 3 * (2 ^ k : ℝ) * ((k + 1 : ℝ) ^ 4) + 1 ≤ nibbleExpError k := by
    rw [nibbleExpError_def]
    have h1 : (1 : ℝ) ≤ (2 ^ k : ℝ) * ((k + 1 : ℝ) ^ 4) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (one_le_pow₀ (show (1 : ℝ) ≤ (k : ℝ) + 1 by linarith [show (0 : ℝ) ≤ k by positivity]))
    linarith
  linarith

/-- **First-Moment Upper Bound for Punctured Surviving Degrees**: for every `v : V` and `γ : ℕ`
in a linear `k`-uniform hypergraph (`1 ≤ k`, `4 * (k + 1) ^ 4 ≤ ℓ`, `D ≤ ℓ`, `0 ≤ θ ≤ 1 / 2`),
`∫ ω, (puncturedSurvivingDegree H L ω v γ : ℝ) ∂P ≤
  D * (1 - q_col) * (1 - q_forb) ^ (k - 1) + nibbleExpError k`. -/
theorem integral_puncturedSurvivingDegree_le {H : UniformHypergraph k V} (hlin : H.IsLinear)
    {L : Finset V → Finset ℕ} {ℓ D : ℕ} {θ : ℝ} (hk : 1 ≤ k) (hℓ_big : 4 * (k + 1) ^ 4 ≤ ℓ)
    (hL : ∀ f ∈ H.edges, #(L f) = ℓ) (hD : ∀ u : V, ∀ η : ℕ, H.colorDegree L u η ≤ D)
    (hDℓ : D ≤ ℓ) (hθ0 : 0 ≤ θ) (hθ_half : θ ≤ 1 / 2) (v : V) (γ : ℕ) :
    ∫ ω, (puncturedSurvivingDegree H L ω v γ : ℝ) ∂(nibbleMeasure H L ℓ D θ) ≤
      (D : ℝ) * (1 - nibbleColoredProb k ℓ D θ) * (1 - nibbleForbidProb k ℓ D θ) ^ (k - 1) +
        nibbleExpError k := by
  have hℓ : 1 ≤ ℓ :=
    Nat.one_le_of_lt (lt_of_lt_of_le (by positivity : 0 < 4 * (k + 1) ^ 4) hℓ_big)
  let P := nibbleMeasure H L ℓ D θ
  simp_rw [puncturedSurvivingDegree_def]
  rw [integral_card_filter_eq_sum_measureReal P (H.colorIncEdges L v γ)]
  have heach_f : ∀ f ∈ H.colorIncEdges L v γ,
      P.real {ω | ¬ edgeOfficiallyColored H L ω f ∧
        ∀ w ∈ f.erase v, ¬ vertexForbid H L ω w γ} ≤
      (1 - nibbleColoredProb k ℓ D θ) * (1 - nibbleForbidProb k ℓ D θ) ^ (k - 1) +
        nibbleExpError k / (ℓ : ℝ) := by
    intro f hf_inc
    rcases mem_colorIncEdges_iff.mp hf_inc with ⟨hf, hvf, hγ_f⟩
    have hγP : γ ∈ nibblePalette H L := subset_nibblePalette_of_mem hf hγ_f
    let U := f.erase v
    have hU_card : #U = k - 1 := by
      dsimp only [U]
      rw [card_erase_of_mem hvf, H.edge_card f hf]
    let A_ret : Set (NibbleConfig H L) :=
      {ω | ¬ edgeOfficiallyColored H L ω f ∧ ∀ w ∈ U, ¬ puncturedVertexRetains H L ω f w γ}
    have hsplit : {ω : NibbleConfig H L | ¬ edgeOfficiallyColored H L ω f ∧
        ∀ w ∈ U, ¬ vertexForbid H L ω w γ} =
        A_ret ∩ {ω | ∀ w ∈ U, phantomCoin ω w γ = false} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, A_ret]
      constructor
      · rintro ⟨hn_col, hall⟩
        have hn_ret : ¬ edgeRetains H L ω f γ := fun hr ↦ hn_col ⟨γ, hγ_f, hr⟩
        refine ⟨⟨hn_col, fun w hw hp ↦ hall w hw ?_⟩, fun w hw ↦ ?_⟩
        · exact (vertexForbid_iff_punctured_of_not_edgeRetains hn_ret).mpr (Or.inl hp)
        · by_contra hph
          have ht : phantomCoin ω w γ = true := Bool.eq_true_of_not_eq_false hph
          exact hall w hw (Or.inr ht)
      · rintro ⟨⟨hn_col, hall_p⟩, hall_ph⟩
        have hn_ret : ¬ edgeRetains H L ω f γ := fun hr ↦ hn_col ⟨γ, hγ_f, hr⟩
        refine ⟨hn_col, fun w hw hforb ↦ ?_⟩
        rcases (vertexForbid_iff_punctured_of_not_edgeRetains hn_ret).mp hforb with hp | hph
        · exact hall_p w hw hp
        · rw [hall_ph w hw] at hph
          exact Bool.false_ne_true hph
    have hA_nonph : ∀ ⦃ω₁ ω₂ : NibbleConfig H L⦄,
        (∀ c : NibbleCoord H L, isNonPhantomCoord c = true → ω₁ c = ω₂ c) →
          (ω₁ ∈ A_ret ↔ ω₂ ∈ A_ret) := by
      intro ω₁ ω₂ hEq
      obtain ⟨ht, hr⟩ := eq_tentative_and_retCoin_of_nonPhantom hEq
      simp only [A_ret, Set.mem_ofPred_eq, edgeOfficiallyColored_def,
        puncturedVertexRetains_def, edgeRetains_def, ht, hr]
    change P.real {ω | ¬ edgeOfficiallyColored H L ω f ∧ ∀ w ∈ U, ¬ vertexForbid H L ω w γ} ≤ _
    rw [hsplit, measureReal_inter_forall_phantom_false hA_nonph U hγP]
    let p_ph : V → ℝ := fun w ↦
      (nibbleCoordMeasure H L ℓ D θ (Sum.inr (Sum.inr (w, ⟨γ, hγP⟩)))).real
        {z : NibbleVal H L | z ≠ nibbleValTrue}
    let r' : V → ℝ := fun w ↦ P.real {ω | puncturedVertexRetains H L ω f w γ}
    have hph_prod_bds : 0 ≤ ∏ w ∈ U, p_ph w ∧ ∏ w ∈ U, p_ph w ≤ 1 := by
      refine ⟨prod_nonneg fun w hw ↦ ?_, prod_le_one₀ (fun w hw ↦ ?_) fun w hw ↦ ?_⟩
      · exact (one_sub_punctured_mul_phantom_bounds hℓ hD hDℓ hθ0 hθ_half hf
          (mem_erase.mp hw).2 hγ_f).1
      · exact (one_sub_punctured_mul_phantom_bounds hℓ hD hDℓ hθ0 hθ_half hf
          (mem_erase.mp hw).2 hγ_f).1
      · exact (one_sub_punctured_mul_phantom_bounds hℓ hD hDℓ hθ0 hθ_half hf
          (mem_erase.mp hw).2 hγ_f).2.1
    have hA_exp : P.real A_ret =
        ∑ S ∈ U.powerset, (-1 : ℝ) ^ #S *
          (P.real {ω | ∀ w ∈ S, puncturedVertexRetains H L ω f w γ} -
            P.real {ω | edgeOfficiallyColored H L ω f ∧
              ∀ w ∈ S, puncturedVertexRetains H L ω f w γ}) := by
      have hind_pt : ∀ ω : NibbleConfig H L,
          A_ret.indicator (1 : NibbleConfig H L → ℝ) ω =
            ∑ S ∈ U.powerset, (-1 : ℝ) ^ #S *
              (({ω' : NibbleConfig H L |
                  ∀ w ∈ S, puncturedVertexRetains H L ω' f w γ} : Set _).indicator 1 ω -
                ({ω' : NibbleConfig H L | edgeOfficiallyColored H L ω' f ∧
                  ∀ w ∈ S, puncturedVertexRetains H L ω' f w γ} : Set _).indicator 1 ω) := by
        intro ω
        let ind_f : ℝ :=
          ({ω' : NibbleConfig H L | edgeOfficiallyColored H L ω' f} : Set _).indicator 1 ω
        let ind_w : V → ℝ := fun w ↦
          ({ω' : NibbleConfig H L | puncturedVertexRetains H L ω' f w γ} : Set _).indicator 1 ω
        have hlhs : A_ret.indicator (1 : NibbleConfig H L → ℝ) ω =
            (1 - ind_f) * ∏ w ∈ U, (1 - ind_w w) := by
          by_cases hcol : edgeOfficiallyColored H L ω f
          · have hnm : ω ∉ A_ret := fun hA ↦ hA.1 hcol
            have hm_f : ω ∈ ({ω' | edgeOfficiallyColored H L ω' f} : Set _) := hcol
            simp [Set.indicator_of_notMem hnm, ind_f, Set.indicator_of_mem hm_f]
          · have hnm_f : ω ∉ ({ω' | edgeOfficiallyColored H L ω' f} : Set _) := hcol
            have h1f : 1 - ind_f = 1 := by simp [ind_f, Set.indicator_of_notMem hnm_f]
            rw [h1f, one_mul]
            by_cases hall : ∀ w ∈ U, ¬ puncturedVertexRetains H L ω f w γ
            · have hmA : ω ∈ A_ret := ⟨hcol, hall⟩
              rw [Set.indicator_of_mem hmA, Pi.one_apply]
              have hz : ∀ w ∈ U, 1 - ind_w w = 1 := fun w hw ↦ by
                have hnw : ω ∉ ({ω' | puncturedVertexRetains H L ω' f w γ} : Set _) := hall w hw
                simp [ind_w, Set.indicator_of_notMem hnw]
              rw [prod_congr rfl hz, prod_const_one]
            · have hnmA : ω ∉ A_ret := fun hA ↦ hall hA.2
              rw [Set.indicator_of_notMem hnmA]
              push Not at hall
              rcases hall with ⟨w₀, hw₀, hr₀⟩
              refine (prod_eq_zero hw₀ ?_).symm
              have hmw : ω ∈ ({ω' | puncturedVertexRetains H L ω' f w₀ γ} : Set _) := hr₀
              simp [ind_w, Set.indicator_of_mem hmw]
        rw [hlhs, prod_one_sub_eq_sum_powerset U ind_w, mul_sum]
        refine sum_congr rfl fun S _ ↦ ?_
        have hprod_S : ∏ w ∈ S, ind_w w =
            ({ω' : NibbleConfig H L |
              ∀ w ∈ S, puncturedVertexRetains H L ω' f w γ} : Set _).indicator 1 ω := by
          by_cases hSω : ∀ w ∈ S, puncturedVertexRetains H L ω f w γ
          · have hmS : ω ∈ ({ω' | ∀ w ∈ S, puncturedVertexRetains H L ω' f w γ} : Set _) := hSω
            rw [Set.indicator_of_mem hmS, Pi.one_apply]
            have h1 : ∀ w ∈ S, ind_w w = 1 := fun w hw ↦ by
              have hmw : ω ∈ ({ω' | puncturedVertexRetains H L ω' f w γ} : Set _) := hSω w hw
              simp [ind_w, Set.indicator_of_mem hmw]
            rw [prod_congr rfl h1, prod_const_one]
          · have hnmS : ω ∉ ({ω' | ∀ w ∈ S, puncturedVertexRetains H L ω' f w γ} : Set _) := hSω
            rw [Set.indicator_of_notMem hnmS]
            push Not at hSω
            rcases hSω with ⟨w₀, hw₀, hn₀⟩
            refine prod_eq_zero hw₀ ?_
            have hnmw : ω ∉ ({ω' | puncturedVertexRetains H L ω' f w₀ γ} : Set _) := hn₀
            simp [ind_w, Set.indicator_of_notMem hnmw]
        have hmul_fS : ind_f * ({ω' : NibbleConfig H L |
            ∀ w ∈ S, puncturedVertexRetains H L ω' f w γ} : Set _).indicator 1 ω =
            ({ω' : NibbleConfig H L | edgeOfficiallyColored H L ω' f ∧
              ∀ w ∈ S, puncturedVertexRetains H L ω' f w γ} : Set _).indicator 1 ω := by
          by_cases hcol : edgeOfficiallyColored H L ω f
          · have hmf : ω ∈ ({ω' | edgeOfficiallyColored H L ω' f} : Set _) := hcol
            have h1 : ind_f = 1 := by simp [ind_f, Set.indicator_of_mem hmf]
            rw [h1, one_mul]
            by_cases hSω : ∀ w ∈ S, puncturedVertexRetains H L ω f w γ
            · have hm1 : ω ∈ ({ω' | ∀ w ∈ S, puncturedVertexRetains H L ω' f w γ} : Set _) := hSω
              have hm2 : ω ∈ ({ω' | edgeOfficiallyColored H L ω' f ∧
                ∀ w ∈ S, puncturedVertexRetains H L ω' f w γ} : Set _) := ⟨hcol, hSω⟩
              simp [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
            · have hnm1 : ω ∉ ({ω' | ∀ w ∈ S, puncturedVertexRetains H L ω' f w γ} : Set _) := hSω
              have hnm2 : ω ∉ ({ω' | edgeOfficiallyColored H L ω' f ∧
                ∀ w ∈ S, puncturedVertexRetains H L ω' f w γ} : Set _) := fun h ↦ hSω h.2
              simp [Set.indicator_of_notMem hnm1, Set.indicator_of_notMem hnm2]
          · have hnmf : ω ∉ ({ω' | edgeOfficiallyColored H L ω' f} : Set _) := hcol
            have hnm2 : ω ∉ ({ω' | edgeOfficiallyColored H L ω' f ∧
              ∀ w ∈ S, puncturedVertexRetains H L ω' f w γ} : Set _) := fun h ↦ hcol h.1
            simp [ind_f, Set.indicator_of_notMem hnmf, Set.indicator_of_notMem hnm2]
        rw [hprod_S, ← hmul_fS]
        ring
      rw [← integral_indicator_one (Set.to_countable A_ret).measurableSet]
      simp_rw [hind_pt]
      refine (integral_finset_sum U.powerset fun S _ ↦ ?_).trans ?_
      · exact (((integrable_const (1 : ℝ)).indicator (Set.to_countable _).measurableSet).sub
          ((integrable_const (1 : ℝ)).indicator (Set.to_countable _).measurableSet)).const_mul _
      · refine sum_congr rfl fun S _ ↦ ?_
        rw [integral_const_mul]
        congr 1
        refine (integral_sub
          ((integrable_const (1 : ℝ)).indicator (Set.to_countable _).measurableSet)
          ((integrable_const (1 : ℝ)).indicator (Set.to_countable _).measurableSet)).trans ?_
        exact congrArg₂ Sub.sub
          (integral_indicator_one (Set.to_countable _).measurableSet)
          (integral_indicator_one (Set.to_countable _).measurableSet)
    have hdiff_A : P.real A_ret ≤
        (1 - nibbleColoredProb k ℓ D θ) * (∏ w ∈ U, (1 - r' w)) +
          11 * (2 ^ k : ℝ) * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) := by
      have hm_exp : (1 - nibbleColoredProb k ℓ D θ) * (∏ w ∈ U, (1 - r' w)) =
          ∑ S ∈ U.powerset, (-1 : ℝ) ^ #S *
            ((∏ w ∈ S, r' w) - nibbleColoredProb k ℓ D θ * ∏ w ∈ S, r' w) := by
        rw [prod_one_sub_eq_sum_powerset U r', mul_sum]
        refine sum_congr rfl fun S _ ↦ ?_
        ring
      suffices hle : |P.real A_ret - (1 - nibbleColoredProb k ℓ D θ) * (∏ w ∈ U, (1 - r' w))| ≤
          11 * (2 ^ k : ℝ) * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) by
        linarith [(abs_le.mp hle).2]
      rw [hA_exp, hm_exp, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ S ∈ U.powerset,
          |(-1 : ℝ) ^ #S * (P.real {ω | ∀ w ∈ S, puncturedVertexRetains H L ω f w γ} -
              P.real {ω | edgeOfficiallyColored H L ω f ∧
                ∀ w ∈ S, puncturedVertexRetains H L ω f w γ}) -
            (-1 : ℝ) ^ #S * ((∏ w ∈ S, r' w) -
              nibbleColoredProb k ℓ D θ * ∏ w ∈ S, r' w)| ≤
            11 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) := by
        intro S hS
        rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have htri :
            |(P.real {ω | ∀ w ∈ S, puncturedVertexRetains H L ω f w γ} -
                P.real {ω | edgeOfficiallyColored H L ω f ∧
                  ∀ w ∈ S, puncturedVertexRetains H L ω f w γ}) -
              ((∏ w ∈ S, r' w) - nibbleColoredProb k ℓ D θ * ∏ w ∈ S, r' w)| ≤
            |P.real {ω | ∀ w ∈ S, puncturedVertexRetains H L ω f w γ} - ∏ w ∈ S, r' w| +
              |P.real {ω | edgeOfficiallyColored H L ω f ∧
                  ∀ w ∈ S, puncturedVertexRetains H L ω f w γ} -
                nibbleColoredProb k ℓ D θ * ∏ w ∈ S, r' w| := by
          rw [show (P.real {ω | ∀ w ∈ S, puncturedVertexRetains H L ω f w γ} -
                P.real {ω | edgeOfficiallyColored H L ω f ∧
                  ∀ w ∈ S, puncturedVertexRetains H L ω f w γ}) -
              ((∏ w ∈ S, r' w) - nibbleColoredProb k ℓ D θ * ∏ w ∈ S, r' w) =
              (P.real {ω | ∀ w ∈ S, puncturedVertexRetains H L ω f w γ} - ∏ w ∈ S, r' w) -
              (P.real {ω | edgeOfficiallyColored H L ω f ∧
                  ∀ w ∈ S, puncturedVertexRetains H L ω f w γ} -
                nibbleColoredProb k ℓ D θ * ∏ w ∈ S, r' w) by ring]
          exact abs_sub _ _
        have hpure : |P.real {ω | ∀ w ∈ S, puncturedVertexRetains H L ω f w γ} -
            ∏ w ∈ S, r' w| ≤ 3 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) := by
          rcases lt_or_ge #S 2 with hlt2 | hS2
          · interval_cases hc : #S
            · rw [card_eq_zero.mp hc]
              simp only [notMem_empty, IsEmpty.forall_iff, implies_true, Set.ofPred_true,
                probReal_univ, prod_empty, sub_self, abs_zero]
              positivity
            · obtain ⟨w₀, rfl⟩ := card_eq_one.mp hc
              simp only [mem_singleton, forall_eq, prod_singleton, r', sub_self, abs_zero]
              positivity
          · exact abs_measureReal_forall_puncturedVertexRetains_sub_le hlin hk hℓ_big hL hD hDℓ
              hθ0 hθ_half hf hγ_f ((mem_powerset.mp hS).trans (erase_subset v f)) hS2
        have hmix : |P.real {ω | edgeOfficiallyColored H L ω f ∧
              ∀ w ∈ S, puncturedVertexRetains H L ω f w γ} -
            nibbleColoredProb k ℓ D θ * ∏ w ∈ S, r' w| ≤
            8 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) := by
          rcases Nat.eq_zero_or_pos #S with hc0 | hS1
          · rw [card_eq_zero.mp hc0]
            simp only [notMem_empty, false_imp_iff, implies_true, and_true, prod_empty, mul_one]
            dsimp only [P]
            rw [measureReal_edgeOfficiallyColored hℓ hL hD hθ0 (by linarith) hf, sub_self,
              abs_zero]
            positivity
          · exact abs_measureReal_colored_and_punctured_sub_le hlin hk hℓ_big hL hD hDℓ
              hθ0 hθ_half hf_inc (mem_powerset.mp hS) hS1
        calc |(P.real {ω | ∀ w ∈ S, puncturedVertexRetains H L ω f w γ} -
                P.real {ω | edgeOfficiallyColored H L ω f ∧
                  ∀ w ∈ S, puncturedVertexRetains H L ω f w γ}) -
              ((∏ w ∈ S, r' w) - nibbleColoredProb k ℓ D θ * ∏ w ∈ S, r' w)|
            ≤ 3 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) + 8 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) :=
              htri.trans (add_le_add hpure hmix)
          _ = 11 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) := by ring
      have hpow_le : (2 ^ #U : ℝ) ≤ 2 ^ k := by
        rw [hU_card]
        exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)
      calc ∑ S ∈ U.powerset, _
          ≤ ∑ _S ∈ U.powerset, (11 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ)) := sum_le_sum hterm
        _ = (2 ^ #U : ℝ) * (11 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ)) := by
            rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ (2 ^ k : ℝ) * (11 * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_right hpow_le (by positivity)
        _ = 11 * (2 ^ k : ℝ) * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) := by ring
    have hprob_bds := nibbleProb_bounds (k := k) hℓ hDℓ hθ0 (by linarith)
    have h1col_nn : 0 ≤ 1 - nibbleColoredProb k ℓ D θ := by linarith [hprob_bds.2.2.2.2, hθ_half]
    have h1col_le1 : 1 - nibbleColoredProb k ℓ D θ ≤ 1 := by linarith [hprob_bds.2.2.1,
      hprob_bds.2.2.2.1]
    have h1forb_nn : 0 ≤ 1 - nibbleForbidProb k ℓ D θ := by
      linarith [hprob_bds.2.2.2.1, hprob_bds.2.2.2.2, hθ_half]
    have h1forb_le1 : 1 - nibbleForbidProb k ℓ D θ ≤ 1 := by linarith [hprob_bds.2.2.1]
    have hmain_le : (∏ w ∈ U, (1 - r' w)) * (∏ w ∈ U, p_ph w) ≤
        (1 - nibbleForbidProb k ℓ D θ) ^ (k - 1) +
          2 * (k : ℝ) * (2 ^ k : ℝ) / (ℓ : ℝ) := by
      rw [← prod_mul_distrib]
      have heach_le : ∀ w ∈ U,
          (1 - r' w) * p_ph w ≤ (1 - nibbleForbidProb k ℓ D θ) + 2 * (θ / (ℓ : ℝ)) := by
        intro w hw
        dsimp only [r', P, p_ph]
        rw [measureReal_puncturedVertexRetains hℓ hL hD hθ0 (by linarith) hf
          (mem_erase.mp hw).2 hγ_f]
        exact (one_sub_punctured_mul_phantom_bounds hℓ hD hDℓ hθ0 hθ_half hf
          (mem_erase.mp hw).2 hγ_f).2.2.2
      have heach_nn : ∀ w ∈ U, 0 ≤ (1 - r' w) * p_ph w := by
        intro w hw
        dsimp only [r', P, p_ph]
        rw [measureReal_puncturedVertexRetains hℓ hL hD hθ0 (by linarith) hf
          (mem_erase.mp hw).2 hγ_f]
        exact h1forb_nn.trans (one_sub_punctured_mul_phantom_bounds hℓ hD hDℓ hθ0 hθ_half hf
          (mem_erase.mp hw).2 hγ_f).2.2.1
      have h2θ_nn : 0 ≤ 2 * (θ / (ℓ : ℝ)) := by positivity
      have h2θ_le1 : 2 * (θ / (ℓ : ℝ)) ≤ 1 := by
        have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
        rw [← mul_div_assoc, div_le_one (by linarith)]
        linarith
      have h2θ_inv : 2 * (θ / (ℓ : ℝ)) ≤ 1 / (ℓ : ℝ) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg ℓ)
      have hsh := pow_add_sub_pow_le h1forb_nn h1forb_le1 h2θ_nn h2θ_le1 (k - 1)
      calc ∏ w ∈ U, ((1 - r' w) * p_ph w)
          ≤ ∏ _w ∈ U, ((1 - nibbleForbidProb k ℓ D θ) + 2 * (θ / (ℓ : ℝ))) :=
            prod_le_prod₀ heach_nn heach_le
        _ = ((1 - nibbleForbidProb k ℓ D θ) + 2 * (θ / (ℓ : ℝ))) ^ (k - 1) := by
            rw [prod_const, hU_card]
        _ ≤ (1 - nibbleForbidProb k ℓ D θ) ^ (k - 1) +
              ((k - 1 : ℕ) : ℝ) * (2 ^ (k - 1) : ℝ) * (2 * (θ / (ℓ : ℝ))) := by linarith
        _ ≤ (1 - nibbleForbidProb k ℓ D θ) ^ (k - 1) +
              (k : ℝ) * (2 ^ k : ℝ) * (1 / (ℓ : ℝ)) := by
            refine add_le_add_right ?_ _
            have hk_sub : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
            have h2_sub : (2 ^ (k - 1) : ℝ) ≤ 2 ^ k :=
              pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)
            exact mul_le_mul (mul_le_mul hk_sub h2_sub (by positivity) (Nat.cast_nonneg k))
              h2θ_inv h2θ_nn (by positivity)
        _ ≤ (1 - nibbleForbidProb k ℓ D θ) ^ (k - 1) +
              2 * (k : ℝ) * (2 ^ k : ℝ) / (ℓ : ℝ) := by
            rw [mul_one_div]
            have hnn : 0 ≤ (k : ℝ) * (2 ^ k : ℝ) / (ℓ : ℝ) := by positivity
            have htwo : 2 * (k : ℝ) * (2 ^ k : ℝ) / (ℓ : ℝ) =
                2 * ((k : ℝ) * (2 ^ k : ℝ) / (ℓ : ℝ)) := by ring
            linarith
    have hmul_A := mul_le_mul_of_nonneg_right hdiff_A hph_prod_bds.1
    have herr_budget :
        (1 - nibbleColoredProb k ℓ D θ) * (2 * (k : ℝ) * (2 ^ k : ℝ) / (ℓ : ℝ)) +
          (11 * (2 ^ k : ℝ) * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ)) * (∏ w ∈ U, p_ph w) ≤
        nibbleExpError k / (ℓ : ℝ) := by
      have h1 : (1 - nibbleColoredProb k ℓ D θ) * (2 * (k : ℝ) * (2 ^ k : ℝ) / (ℓ : ℝ)) ≤
          2 * (2 ^ k : ℝ) * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) := by
        have hk4 : (k : ℝ) ≤ (k + 1 : ℝ) ^ 4 :=
          (by linarith : (k : ℝ) ≤ (k : ℝ) + 1).trans
            (le_self_pow₀ (show (1 : ℝ) ≤ (k : ℝ) + 1 by
              linarith [show (0 : ℝ) ≤ k by positivity]) (by decide))
        calc (1 - nibbleColoredProb k ℓ D θ) * (2 * (k : ℝ) * (2 ^ k : ℝ) / (ℓ : ℝ))
            ≤ 1 * (2 * (k : ℝ) * (2 ^ k : ℝ) / (ℓ : ℝ)) :=
              mul_le_mul_of_nonneg_right h1col_le1 (by positivity)
          _ ≤ 2 * (2 ^ k : ℝ) * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) := by
              rw [one_mul]
              refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg ℓ)
              nlinarith [show (0 : ℝ) ≤ 2 ^ k by positivity]
      have h2 : (11 * (2 ^ k : ℝ) * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ)) * (∏ w ∈ U, p_ph w) ≤
          11 * (2 ^ k : ℝ) * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) :=
        mul_le_of_le_one_right (by positivity) hph_prod_bds.2
      rw [nibbleExpError_def]
      calc (1 - nibbleColoredProb k ℓ D θ) * (2 * (k : ℝ) * (2 ^ k : ℝ) / (ℓ : ℝ)) +
            (11 * (2 ^ k : ℝ) * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ)) * (∏ w ∈ U, p_ph w)
          ≤ 2 * (2 ^ k : ℝ) * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) +
              11 * (2 ^ k : ℝ) * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) := add_le_add h1 h2
        _ = 13 * (2 ^ k : ℝ) * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) := by ring
        _ ≤ 20 * (2 ^ k : ℝ) * ((k + 1 : ℝ) ^ 4) / (ℓ : ℝ) :=
            div_le_div_of_nonneg_right
              (by nlinarith [show (0 : ℝ) ≤ (2 ^ k : ℝ) * ((k + 1 : ℝ) ^ 4) by positivity])
              (Nat.cast_nonneg ℓ)
    have hprod_mul :
        (1 - nibbleColoredProb k ℓ D θ) * ((∏ w ∈ U, (1 - r' w)) * (∏ w ∈ U, p_ph w)) ≤
          (1 - nibbleColoredProb k ℓ D θ) * (1 - nibbleForbidProb k ℓ D θ) ^ (k - 1) +
            (1 - nibbleColoredProb k ℓ D θ) * (2 * (k : ℝ) * (2 ^ k : ℝ) / (ℓ : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left hmain_le h1col_nn
      linarith
    change P.real A_ret * ∏ w ∈ U, p_ph w ≤ _
    linarith
  have hd_le_D : (H.colorDegree L v γ : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD v γ
  have hd_le_ℓ : (H.colorDegree L v γ : ℝ) ≤ (ℓ : ℝ) :=
    hd_le_D.trans (by exact_mod_cast hDℓ)
  have hprob_bds := nibbleProb_bounds (k := k) hℓ hDℓ hθ0 (by linarith)
  have hmain_term_nn :
      0 ≤ (1 - nibbleColoredProb k ℓ D θ) * (1 - nibbleForbidProb k ℓ D θ) ^ (k - 1) :=
    mul_nonneg (by linarith [hprob_bds.2.2.2.2, hθ_half])
      (pow_nonneg (by linarith [hprob_bds.2.2.2.1, hprob_bds.2.2.2.2, hθ_half]) _)
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc ∑ f ∈ H.colorIncEdges L v γ,
        P.real {ω | ¬ edgeOfficiallyColored H L ω f ∧ ∀ w ∈ f.erase v, ¬ vertexForbid H L ω w γ}
      ≤ ∑ _f ∈ H.colorIncEdges L v γ,
          ((1 - nibbleColoredProb k ℓ D θ) * (1 - nibbleForbidProb k ℓ D θ) ^ (k - 1) +
            nibbleExpError k / (ℓ : ℝ)) := sum_le_sum heach_f
    _ = (H.colorDegree L v γ : ℝ) *
          ((1 - nibbleColoredProb k ℓ D θ) * (1 - nibbleForbidProb k ℓ D θ) ^ (k - 1)) +
          (H.colorDegree L v γ : ℝ) * (nibbleExpError k / (ℓ : ℝ)) := by
        rw [sum_const, ← colorDegree_def, nsmul_eq_mul, mul_add]
    _ ≤ (D : ℝ) * ((1 - nibbleColoredProb k ℓ D θ) * (1 - nibbleForbidProb k ℓ D θ) ^ (k - 1)) +
          (ℓ : ℝ) * (nibbleExpError k / (ℓ : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_right hd_le_D hmain_term_nn)
          (mul_le_mul_of_nonneg_right hd_le_ℓ
            (div_nonneg (nibbleExpError_pos k).le (Nat.cast_nonneg ℓ)))
    _ = (D : ℝ) * (1 - nibbleColoredProb k ℓ D θ) * (1 - nibbleForbidProb k ℓ D θ) ^ (k - 1) +
          nibbleExpError k := by
        rw [mul_div_cancel₀ _ hℓ_ne, mul_assoc]

/-- Concrete witness on `fanoHypergraph` (`k = 3`, `Δ = 3`, `ℓ = 1024`, `θ = 1 / 4`): every Fano
hyperedge `e ∈ fanoHypergraph.edges` satisfies the surviving-list expectation bound. -/
theorem integral_card_survivingList_fanoHypergraph_ge {e : Finset (Fin 7)}
    (he : e ∈ fanoHypergraph.edges) :
    (1024 : ℝ) * (1 - nibbleForbidProb 3 1024 3 (1 / 4)) ^ 3 - nibbleExpError 3 ≤
      ∫ ω, (#(survivingList fanoHypergraph (fun _ ↦ range 1024) ω e) : ℝ)
        ∂(nibbleMeasure fanoHypergraph (fun _ ↦ range 1024) 1024 3 (1 / 4)) :=
  integral_card_survivingList_ge isLinear_fanoHypergraph (by decide) (by decide)
    (fun _ _ ↦ card_range 1024)
    (fun v η ↦ (fanoHypergraph.colorDegree_le_maxDegree _ v η).trans_eq maxDegree_fanoHypergraph)
    (by decide) (by norm_num) (by norm_num) he

end MainExpectationBounds

end TauCeti.UniformHypergraph
