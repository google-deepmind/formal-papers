module

public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.DworkFrobeniusOp
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.DworkKoszul
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.NuclearTrace

import Mathlib.Data.Finset.Powerset

/-!
# Nuclearity, Telescoping, and Koszul Homotopy Trace on Dwork Spaces

Develops the first half of the Dwork trace formula on `DworkSpace p (m + 1) (p * dworkC p)`:

1. **Nuclearity & telescoping** (`dworkToWeightedOp`, `isNuclear_dworkAlphaQShift`, `dworkPsiQ`,
   `dworkPhiQ`, `dworkPsiQ_comp_mul_sub`): nuclearity of shifted `p^D`-Frobenius operators via
   compact weight inclusion (`dworkCQ p D < p * dworkC p`), and the exact intertwining
   `dworkPsiQ ∘ mul(T - t₀) = mul(T - t₀) ∘ dworkPhiQ` whenever `t₀^(p^D) = t₀`.
2. **Koszul homotopy trace formula** (`koszul_homotopy_trace_eq`): applies
   `NuclearTrace.nuclearTrace_homotopy_eq` to the twisted Koszul complex from `DworkKoszul`,
   yielding `(q_c - 1)^m * Tr(op) = (-1)^m * Tr(koszulProj ∘ op)`.
-/

@[expose] public section

noncomputable section

namespace Dwork

open Filter Topology
open scoped BigOperators

/-! ### Part 1: Weighted Conjugation and Nuclearity -/

section WeightedOps

variable {p : ℕ} [Fact p.Prime]

lemma weightedC0_sum_apply {I : Type*} {w : I → PosReal} {ι : Type*} (s : Finset ι)
    (f : ι → WeightedC0 p I w) (i : I) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, WeightedC0.add_apply, ih]

lemma isNuclear_finset_sum {I J : Type*} {w₁ : I → PosReal} {w₂ : J → PosReal} {ι : Type*}
    (s : Finset ι) (u : ι → WeightedC0 p I w₁ →L[ℂ_[p]] WeightedC0 p J w₂)
    (hu : ∀ a ∈ s, IsNuclear (u a)) :
    IsNuclear (∑ a ∈ s, u a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact IsNuclear.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hu a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hu b (Finset.mem_insert_of_mem hb))

/-- Conjugate an endomorphism of `DworkSpace p n ρ` to `WeightedC0`. -/
def dworkToWeightedOp {n : ℕ} {ρ₁ ρ₂ : ℝ}
    (L : DworkSpace p n ρ₁ →L[ℂ_[p]] DworkSpace p n ρ₂) :
    WeightedC0 p (Fin n → ℕ) (dworkWeight p n ρ₁) →L[ℂ_[p]]
      WeightedC0 p (Fin n → ℕ) (dworkWeight p n ρ₂) :=
  DworkSpace.toWeightedCLM.toContinuousLinearMap.comp
    (L.comp DworkSpace.toWeightedCLM.symm.toContinuousLinearMap)

@[simp] lemma dworkToWeightedOp_apply {n : ℕ} {ρ₁ ρ₂ : ℝ}
    (L : DworkSpace p n ρ₁ →L[ℂ_[p]] DworkSpace p n ρ₂)
    (w : WeightedC0 p (Fin n → ℕ) (dworkWeight p n ρ₁)) (v : Fin n → ℕ) :
    dworkToWeightedOp L w v = (L ⟨w⟩).coeff v := rfl

lemma dworkToWeightedOp_comp {n : ℕ} {ρ₁ ρ₂ ρ₃ : ℝ}
    (L₂ : DworkSpace p n ρ₂ →L[ℂ_[p]] DworkSpace p n ρ₃)
    (L₁ : DworkSpace p n ρ₁ →L[ℂ_[p]] DworkSpace p n ρ₂) :
    dworkToWeightedOp (L₂.comp L₁) = (dworkToWeightedOp L₂).comp (dworkToWeightedOp L₁) := by
  ext w v; rfl

lemma dworkToWeightedOp_add {n : ℕ} {ρ₁ ρ₂ : ℝ}
    (L₁ L₂ : DworkSpace p n ρ₁ →L[ℂ_[p]] DworkSpace p n ρ₂) :
    dworkToWeightedOp (L₁ + L₂) = dworkToWeightedOp L₁ + dworkToWeightedOp L₂ := by
  ext w v; rfl

lemma dworkToWeightedOp_sub {n : ℕ} {ρ₁ ρ₂ : ℝ}
    (L₁ L₂ : DworkSpace p n ρ₁ →L[ℂ_[p]] DworkSpace p n ρ₂) :
    dworkToWeightedOp (L₁ - L₂) = dworkToWeightedOp L₁ - dworkToWeightedOp L₂ := by
  ext w v; rfl

lemma dworkToWeightedOp_smul {n : ℕ} {ρ₁ ρ₂ : ℝ} (c : ℂ_[p])
    (L : DworkSpace p n ρ₁ →L[ℂ_[p]] DworkSpace p n ρ₂) :
    dworkToWeightedOp (c • L) = c • dworkToWeightedOp L := by
  ext w v; rfl

lemma dworkToWeightedOp_sum {n : ℕ} {ρ₁ ρ₂ : ℝ} {ι : Type*} (s : Finset ι)
    (L : ι → DworkSpace p n ρ₁ →L[ℂ_[p]] DworkSpace p n ρ₂) :
    dworkToWeightedOp (∑ i ∈ s, L i) = ∑ i ∈ s, dworkToWeightedOp (L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext w v; simp [dworkToWeightedOp]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, dworkToWeightedOp_add, ih]

lemma isNuclear_dworkRestrictCLM {n : ℕ} {ρ₁ ρ₂ : ℝ} (h : ρ₁ < ρ₂) :
    IsNuclear (dworkToWeightedOp (p := p) (n := n) (DworkSpace.restrictCLM h.le)) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hle : ∀ v : Fin n → ℕ,
      (dworkWeight p n ρ₁ v).val ≤ 1 * (dworkWeight p n ρ₂ v).val := fun v => by
    rw [one_mul]; exact dworkWeight_mono h.le v
  have heq : dworkToWeightedOp (p := p) (n := n) (DworkSpace.restrictCLM h.le) =
      weightInclusionCLM zero_le_one hle := by
    ext w v; rfl
  rw [heq]
  refine isNuclear_weightInclusionCLM zero_le_one hle ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := ρ₂ - ρ₁
  have hδ : 0 < δ := sub_pos.mpr h
  have hbase : 1 < (p : ℝ) ^ δ := Real.one_lt_rpow hp1 hδ
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hbase)
  let S : Finset (Fin n → ℕ) := Fintype.piFinset fun _ : Fin n => Finset.range N
  filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv
  have hsum_ge : N ≤ ∑ j : Fin n, v j := by
    by_contra hlt
    push Not at hlt
    apply hv
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_range]
    exact lt_of_le_of_lt
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) hlt
  have hratio : (dworkWeight p n ρ₁ v).val / (dworkWeight p n ρ₂ v).val =
      (((p : ℝ) ^ δ)⁻¹) ^ (∑ j : Fin n, v j) := by
    simp only [dworkWeight_val, ← Real.rpow_sub hp_pos, ← Real.rpow_neg hp_pos.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    congr 1
    rw [Nat.cast_sum]; ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (dworkWeight p n ρ₁ v).property.le
    (dworkWeight p n ρ₂ v).property.le), hratio]
  calc (((p : ℝ) ^ δ)⁻¹) ^ (∑ j : Fin n, v j)
      ≤ (((p : ℝ) ^ δ)⁻¹) ^ N := pow_le_pow_of_le_one (by positivity)
        (inv_lt_one_of_one_lt₀ hbase).le hsum_ge
    _ < ε := hN

lemma coeff_tElem_mul {n : ℕ} {ρ : ℝ} (f : DworkSpace p n ρ) (v : Fin n → ℕ) :
    (DworkSpace.tElem * f).coeff v =
      if ∀ j, 1 ≤ v j then f.coeff (fun j => v j - 1) else 0 := by
  have ht : (DworkSpace.tElem : DworkSpace p n ρ) = DworkSpace.monomial (fun _ => 1) 1 := by
    rw [← pow_one (DworkSpace.tElem : DworkSpace p n ρ), DworkSpace.tElem_pow 1]
  rw [ht, DworkSpace.coeff_mul]
  by_cases h1 : ∀ j, 1 ≤ v j
  · have h1t : (∀ j, 1 ≤ v j) ↔ True := iff_true_intro h1
    simp only [h1t, ↓reduceIte]
    have hmem : (fun _ : Fin n => (1 : ℕ)) ∈ multiIic v := mem_multiIic.mpr h1
    rw [Finset.sum_eq_single (fun _ => 1)]
    · rw [DworkSpace.coeff_monomial_same, one_mul]; rfl
    · intro u _ hu; rw [DworkSpace.coeff_monomial_ne hu, zero_mul]
    · intro hnot; exact absurd hmem hnot
  · simp only [h1, ↓reduceIte]
    refine Finset.sum_eq_zero fun u hu => ?_
    have hne : u ≠ (fun _ => 1) := fun heq => h1 fun j => by
      have hj := (mem_multiIic.mp hu) j
      rw [heq] at hj
      exact hj
    rw [DworkSpace.coeff_monomial_ne hne, zero_mul]

end WeightedOps

/-! ### Part 2: Shifted Frobenius Operators and Telescoping Identity -/

section ShiftTelescoping

lemma two_le_prime_pow (p : ℕ) [Fact p.Prime] {D : ℕ} (hD : 1 ≤ D) : 2 ≤ p ^ D := by
  have hp : p.Prime := Fact.out
  calc 2 ≤ p := hp.two_le
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ D := Nat.pow_le_pow_right hp.pos hD

lemma isNuclear_dworkAlphaQShift (p m : ℕ) [Fact p.Prime] (s : ℤˣ) {D : ℕ} (hD : 1 ≤ D)
    (r : ℕ) : IsNuclear (dworkToWeightedOp (dworkAlphaQShift p m s hD r)) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlt : dworkCQ p D < (p : ℝ) * dworkC p :=
    lt_of_le_of_lt (dworkCQ_le_dworkC p D) (by nlinarith [dworkC_pos (p := p)])
  have hfac : dworkToWeightedOp (dworkAlphaQShift p m s hD r) =
      (dworkToWeightedOp
        ((DworkSpace.restrictCLM (le_of_eq (pow_mul_dworkCQ p hD).symm)).comp
          ((dworkUpShift (p ^ D) (Nat.pow_pos (Fact.out : p.Prime).pos) r).comp
            (DworkSpace.mulLeftCLM (dworkThetaSeriesQ p (m + 1) s D))))).comp
        (dworkToWeightedOp (DworkSpace.restrictCLM hlt.le)) := by
    ext w v; rfl
  rw [hfac]
  exact (isNuclear_dworkRestrictCLM hlt).comp_left _

lemma dworkAlphaQShift_tElem_mul_zero (p m : ℕ) [Fact p.Prime] (s : ℤˣ) {D : ℕ} (hD : 1 ≤ D)
    (f : DworkSpace p (m + 1) ((p : ℝ) * dworkC p)) :
    dworkAlphaQShift p m s hD 0 (DworkSpace.tElem * f) =
      DworkSpace.tElem * dworkAlphaQShift p m s hD (p ^ D - 1) f := by
  have hq : 2 ≤ p ^ D := two_le_prime_pow p hD
  ext v
  simp only [coeff_dworkAlphaQShift, map_mul (DworkSpace.restrict _), DworkSpace.restrict_tElem]
  rw [← mul_assoc, mul_comm (dworkThetaSeriesQ p (m + 1) s D), mul_assoc, coeff_tElem_mul,
    coeff_tElem_mul]
  by_cases h1 : ∀ j, 1 ≤ v j
  · have h1' : ∀ j, 1 ≤ p ^ D * v j + 0 := fun j => by
      have := h1 j; nlinarith
    simp only [h1, h1', forall_const, ↓reduceIte, coeff_dworkAlphaQShift]
    congr 1; ext j
    have hj := h1 j
    have hmul : p ^ D * (v j - 1) + p ^ D = p ^ D * v j := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hj]
    omega
  · have hnot : ¬ ∀ j, 1 ≤ p ^ D * v j + 0 := by
      intro hall; apply h1; intro j
      have := hall j; by_contra h0; push Not at h0
      have hv0 : v j = 0 := by omega
      rw [hv0] at this; omega
    simp only [h1, hnot, ↓reduceIte]

lemma dworkAlphaQShift_tElem_mul_succ (p m : ℕ) [Fact p.Prime] (s : ℤˣ) {D : ℕ} (hD : 1 ≤ D)
    (r : ℕ) (f : DworkSpace p (m + 1) ((p : ℝ) * dworkC p)) :
    dworkAlphaQShift p m s hD (r + 1) (DworkSpace.tElem * f) =
      dworkAlphaQShift p m s hD r f := by
  ext v
  simp only [coeff_dworkAlphaQShift, map_mul (DworkSpace.restrict _), DworkSpace.restrict_tElem]
  rw [← mul_assoc, mul_comm (dworkThetaSeriesQ p (m + 1) s D), mul_assoc, coeff_tElem_mul]
  have h1 : ∀ j, 1 ≤ p ^ D * v j + (r + 1) := fun j => by omega
  simp only [h1, forall_const, ↓reduceIte]
  rfl

/-- Weighted shifted Frobenius operator `Ψ_{q, t₀} = ∑_{r < q} t₀^r • α_{q, r}^s` (`q = p^D`). -/
def dworkPsiQ (p m : ℕ) [Fact p.Prime] (s : ℤˣ) {D : ℕ} (hD : 1 ≤ D) (t₀ : ℂ_[p]) :
    DworkSpace p (m + 1) ((p : ℝ) * dworkC p) →L[ℂ_[p]]
      DworkSpace p (m + 1) ((p : ℝ) * dworkC p) :=
  ∑ r : Fin (p ^ D), (t₀ ^ r.val) • dworkAlphaQShift p m s hD r.val

lemma dworkPsiQ_def (p m : ℕ) [Fact p.Prime] (s : ℤˣ) {D : ℕ} (hD : 1 ≤ D) (t₀ : ℂ_[p]) :
    dworkPsiQ p m s hD t₀ =
      ∑ r : Fin (p ^ D), (t₀ ^ r.val) • dworkAlphaQShift p m s hD r.val := rfl

@[simp] lemma dworkPsiQ_apply (p m : ℕ) [Fact p.Prime] (s : ℤˣ) {D : ℕ} (hD : 1 ≤ D) (t₀ : ℂ_[p])
    (f : DworkSpace p (m + 1) ((p : ℝ) * dworkC p)) :
    dworkPsiQ p m s hD t₀ f =
      ∑ r : Fin (p ^ D), (t₀ ^ r.val) • dworkAlphaQShift p m s hD r.val f := by
  simp only [dworkPsiQ, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]

/-- Top-shift Frobenius operator `Φ'_q = α_{q, q-1}^s` (`q = p^D`). -/
def dworkPhiQ (p m : ℕ) [Fact p.Prime] (s : ℤˣ) {D : ℕ} (hD : 1 ≤ D) :
    DworkSpace p (m + 1) ((p : ℝ) * dworkC p) →L[ℂ_[p]]
      DworkSpace p (m + 1) ((p : ℝ) * dworkC p) :=
  dworkAlphaQShift p m s hD (p ^ D - 1)

lemma dworkPhiQ_def (p m : ℕ) [Fact p.Prime] (s : ℤˣ) {D : ℕ} (hD : 1 ≤ D) :
    dworkPhiQ p m s hD = dworkAlphaQShift p m s hD (p ^ D - 1) := rfl

@[simp] lemma dworkPhiQ_apply (p m : ℕ) [Fact p.Prime] (s : ℤˣ) {D : ℕ} (hD : 1 ≤ D)
    (f : DworkSpace p (m + 1) ((p : ℝ) * dworkC p)) :
    dworkPhiQ p m s hD f = dworkAlphaQShift p m s hD (p ^ D - 1) f := rfl

lemma isNuclear_dworkPsiQ (p m : ℕ) [Fact p.Prime] (s : ℤˣ) {D : ℕ} (hD : 1 ≤ D) (t₀ : ℂ_[p]) :
    IsNuclear (dworkToWeightedOp (dworkPsiQ p m s hD t₀)) := by
  rw [dworkPsiQ, dworkToWeightedOp_sum]
  exact isNuclear_finset_sum Finset.univ _ fun r _ => by
    rw [dworkToWeightedOp_smul]
    exact (isNuclear_dworkAlphaQShift p m s hD r.val).smul _

lemma isNuclear_dworkPhiQ (p m : ℕ) [Fact p.Prime] (s : ℤˣ) {D : ℕ} (hD : 1 ≤ D) :
    IsNuclear (dworkToWeightedOp (dworkPhiQ p m s hD)) :=
  isNuclear_dworkAlphaQShift p m s hD (p ^ D - 1)

/-- Exact telescoping intertwining `Ψ_{q, t₀} ∘ mul(T - t₀) = mul(T - t₀) ∘ Φ'_q` whenever
`t₀^(p^D) = t₀`. -/
theorem dworkPsiQ_comp_mul_sub (p m : ℕ) [Fact p.Prime] (s : ℤˣ) {D : ℕ} (hD : 1 ≤ D)
    {t₀ : ℂ_[p]} (ht₀ : t₀ ^ (p ^ D) = t₀) :
    (dworkPsiQ p m s hD t₀).comp (DworkSpace.mulLeftCLM (DworkSpace.tElem - t₀ • 1)) =
      (DworkSpace.mulLeftCLM (DworkSpace.tElem - t₀ • 1)).comp (dworkPhiQ p m s hD) := by
  have hp : p.Prime := Fact.out
  have hq : 1 ≤ p ^ D := Nat.one_le_pow D p hp.pos
  ext1 f
  simp only [ContinuousLinearMap.comp_apply, DworkSpace.mulLeftCLM_apply, sub_mul, smul_mul_assoc,
    one_mul, map_sub, map_smul, dworkPsiQ_apply]
  rw [Fin.sum_univ_eq_sum_range (fun r =>
        t₀ ^ r • dworkAlphaQShift p m s hD r (DworkSpace.tElem * f)),
    Fin.sum_univ_eq_sum_range (fun r => t₀ ^ r • dworkAlphaQShift p m s hD r f)]
  obtain ⟨q1, hq1⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ^ D ≠ 0)
  have hq1_eq : q1 = p ^ D - 1 := by omega
  rw [hq1, Finset.sum_range_succ', Finset.sum_range_succ, pow_zero, one_smul,
    dworkAlphaQShift_tElem_mul_zero p m s hD f, smul_add, Finset.smul_sum]
  have hshift :
      ∑ r ∈ Finset.range q1,
        t₀ ^ (r + 1) • dworkAlphaQShift p m s hD (r + 1) (DworkSpace.tElem * f) =
      ∑ r ∈ Finset.range q1, t₀ • (t₀ ^ r • dworkAlphaQShift p m s hD r f) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [dworkAlphaQShift_tElem_mul_succ p m s hD r f, pow_succ', smul_smul]
  rw [hshift, smul_smul, ← pow_succ', show q1 + 1 = p ^ D from hq1.symm, ht₀, ← hq1_eq]
  simp only [dworkPhiQ_apply, ← hq1_eq]
  abel

end ShiftTelescoping

/-! ### Part 3: Koszul Homotopy Alternating Trace Formula -/

section KoszulTrace

variable {p : ℕ} [Fact p.Prime]

/-- Continuous linear equivalence identifying `KoszulSpace p m ρ r` with `WeightedC0`. -/
def koszulToWeightedCLM {m : ℕ} {ρ : ℝ} (r : ℕ) :
    KoszulSpace p m ρ r ≃L[ℂ_[p]]
      WeightedC0 p (KoszulIdx m r × (Fin (m + 1) → ℕ))
        (fun sv => dworkWeight p (m + 1) ρ sv.2) where
  toFun := koszulToWeightedFun
  invFun := (koszulToWeighted r).symm
  left_inv := (koszulToWeighted r).left_inv
  right_inv := (koszulToWeighted r).right_inv
  map_add' _ _ := WeightedC0.ext fun _ => rfl
  map_smul' _ _ := WeightedC0.ext fun _ => rfl
  continuous_toFun := (koszulToWeighted r).continuous
  continuous_invFun := (koszulToWeighted r).symm.continuous

/-- Diagonal action of an operator on `DworkSpace` across all degree-`r` Koszul components. -/
def koszulDiagOp {m : ℕ} {ρ : ℝ}
    (op : DworkSpace p (m + 1) ρ →L[ℂ_[p]] DworkSpace p (m + 1) ρ) (r : ℕ) :
    KoszulSpace p m ρ r →L[ℂ_[p]] KoszulSpace p m ρ r :=
  LinearMap.mkContinuous
    { toFun := fun ω S => op (ω S)
      map_add' := fun _ _ => funext fun _ => map_add op _ _
      map_smul' := fun _ _ => funext fun _ => map_smul op _ _ }
    ‖op‖ fun ω =>
      (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg op) (norm_nonneg ω))).mpr fun S =>
        (op.le_opNorm (ω S)).trans
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm ω S) (norm_nonneg op))

private def koszulSlotEmbed {m : ℕ} {ρ : ℝ} (r : ℕ) (S : KoszulIdx m r) :
    WeightedC0 p (Fin (m + 1) → ℕ) (dworkWeight p (m + 1) ρ) →L[ℂ_[p]]
      WeightedC0 p (KoszulIdx m r × (Fin (m + 1) → ℕ))
        (fun sv => dworkWeight p (m + 1) ρ sv.2) :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨fun sv => if sv.1 = S then f sv.2 else 0, by
          rw [Metric.tendsto_nhds]; intro ε hε
          have hfin : { v : Fin (m + 1) → ℕ |
              ε ≤ ‖f v‖ * (dworkWeight p (m + 1) ρ v).val }.Finite :=
            WeightedC0.finite_ge_of_tendsto_zero f hε
          have himg : ((fun v => (S, v)) ''
              { v : Fin (m + 1) → ℕ | ε ≤ ‖f v‖ * (dworkWeight p (m + 1) ρ v).val }).Finite :=
            hfin.image _
          filter_upwards [himg.compl_mem_cofinite] with sv hsv
          rw [Real.dist_eq, sub_zero,
            abs_of_nonneg (mul_nonneg (norm_nonneg _) (dworkWeight p (m + 1) ρ sv.2).property.le)]
          by_cases hS : sv.1 = S
          · simp only [hS, ↓reduceIte]
            exact lt_of_not_ge fun hge => hsv ⟨sv.2, hge, Prod.ext hS.symm rfl⟩
          · simp only [hS, ↓reduceIte, norm_zero, zero_mul]; exact hε⟩
      map_add' := fun _ _ => WeightedC0.ext fun sv => by by_cases h : sv.1 = S <;> simp [h]
      map_smul' := fun _ _ => WeightedC0.ext fun sv => by by_cases h : sv.1 = S <;> simp [h] }
    1 fun f => by
      rw [one_mul]
      refine (WeightedC0.norm_le_iff (norm_nonneg f)).mpr fun sv => ?_
      change ‖if sv.1 = S then f sv.2 else 0‖ * (dworkWeight p (m + 1) ρ sv.2).val ≤ ‖f‖
      by_cases hS : sv.1 = S
      · simp only [hS, ↓reduceIte]; exact WeightedC0.term_le_norm f sv.2
      · simp only [hS, ↓reduceIte, norm_zero, zero_mul]; exact norm_nonneg f

private def koszulSlotProj {m : ℕ} {ρ : ℝ} (r : ℕ) (S : KoszulIdx m r) :
    WeightedC0 p (KoszulIdx m r × (Fin (m + 1) → ℕ))
      (fun sv => dworkWeight p (m + 1) ρ sv.2) →L[ℂ_[p]]
      WeightedC0 p (Fin (m + 1) → ℕ) (dworkWeight p (m + 1) ρ) :=
  LinearMap.mkContinuous
    { toFun := fun w =>
        ⟨fun v => w (S, v),
          w.tendsto_zero.comp
            (Function.Injective.tendsto_cofinite fun _ _ h => (Prod.mk.inj h).2)⟩
      map_add' := fun _ _ => WeightedC0.ext fun _ => rfl
      map_smul' := fun _ _ => WeightedC0.ext fun _ => rfl }
    1 fun w => by
      rw [one_mul]
      exact (WeightedC0.norm_le_iff (norm_nonneg w)).mpr fun v =>
        WeightedC0.term_le_norm w (S, v)

private lemma koszulSlotProj_comp_embed {m : ℕ} {ρ : ℝ} (r : ℕ) (S : KoszulIdx m r) :
    (koszulSlotProj (p := p) (ρ := ρ) r S).comp (koszulSlotEmbed r S) =
      ContinuousLinearMap.id ℂ_[p] _ := by
  ext f v; simp [koszulSlotProj, koszulSlotEmbed]

private lemma koszulDiagOp_weighted_eq_sum {m : ℕ} {ρ : ℝ}
    (op : DworkSpace p (m + 1) ρ →L[ℂ_[p]] DworkSpace p (m + 1) ρ) (r : ℕ) :
    (koszulToWeightedCLM r).toContinuousLinearMap.comp
        ((koszulDiagOp op r).comp (koszulToWeightedCLM r).symm.toContinuousLinearMap) =
      ∑ S : KoszulIdx m r,
        (koszulSlotEmbed r S).comp ((dworkToWeightedOp op).comp (koszulSlotProj r S)) := by
  ext w sv
  rw [FunLike.coe_sum, Finset.sum_apply, weightedC0_sum_apply]
  rw [Finset.sum_eq_single sv.1]
  · change (op (((koszulToWeighted r).symm w) sv.1)).coeff sv.2 =
      if sv.1 = sv.1 then (op ⟨koszulSlotProj r sv.1 w⟩).coeff sv.2 else 0
    simp only [↓reduceIte]
    have harg : ((koszulToWeighted r).symm w) sv.1 = ⟨koszulSlotProj r sv.1 w⟩ :=
      DworkSpace.ext fun v =>
        congr_arg (fun u => u (sv.1, v)) ((koszulToWeighted r).apply_symm_apply w)
    rw [harg]
  · intro S _ hS; simp [koszulSlotEmbed, hS.symm]
  · intro hnot; exact absurd (Finset.mem_univ sv.1) hnot

private lemma card_koszulIdx (m r : ℕ) : Fintype.card (KoszulIdx m r) = m.choose r := by
  let e : KoszulIdx m r ≃ (Finset.powersetCard r (Finset.univ : Finset (Fin m))) :=
    { toFun := fun S => ⟨S.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.property⟩⟩
      invFun := fun S => ⟨S.val, (Finset.mem_powersetCard.mp S.property).2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]

private lemma nuclearTrace_koszulDiagOp {m : ℕ} {ρ : ℝ}
    {op : DworkSpace p (m + 1) ρ →L[ℂ_[p]] DworkSpace p (m + 1) ρ}
    (hop : IsNuclear (dworkToWeightedOp op)) (r : ℕ) :
    IsNuclear ((koszulToWeightedCLM r).toContinuousLinearMap.comp
      ((koszulDiagOp op r).comp (koszulToWeightedCLM r).symm.toContinuousLinearMap)) ∧
    nuclearTrace ((koszulToWeightedCLM r).toContinuousLinearMap.comp
      ((koszulDiagOp op r).comp (koszulToWeightedCLM r).symm.toContinuousLinearMap)) =
      (m.choose r : ℂ_[p]) * nuclearTrace (dworkToWeightedOp op) := by
  rw [koszulDiagOp_weighted_eq_sum]
  have hterm_nuc : ∀ S : KoszulIdx m r,
      IsNuclear ((koszulSlotEmbed (p := p) (ρ := ρ) r S).comp
        ((dworkToWeightedOp op).comp (koszulSlotProj r S))) := fun S =>
    (hop.comp_right _).comp_left _
  refine ⟨isNuclear_finset_sum Finset.univ _ fun S _ => hterm_nuc S, ?_⟩
  have hsum_tr : ∀ (s : Finset (KoszulIdx m r)),
      nuclearTrace (∑ S ∈ s, (koszulSlotEmbed (p := p) (ρ := ρ) r S).comp
        ((dworkToWeightedOp op).comp (koszulSlotProj r S))) =
      ∑ S ∈ s, nuclearTrace ((koszulSlotEmbed (p := p) (ρ := ρ) r S).comp
        ((dworkToWeightedOp op).comp (koszulSlotProj r S))) := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert S s hS ih =>
      rw [Finset.sum_insert hS, Finset.sum_insert hS,
        nuclearTrace_add (hterm_nuc S) (isNuclear_finset_sum s _ fun T _ => hterm_nuc T), ih]
  rw [hsum_tr]
  have hsingle : ∀ S : KoszulIdx m r,
      nuclearTrace ((koszulSlotEmbed (p := p) (ρ := ρ) r S).comp
        ((dworkToWeightedOp op).comp (koszulSlotProj r S))) =
      nuclearTrace (dworkToWeightedOp op) := fun S => by
    rw [← ContinuousLinearMap.comp_assoc,
      nuclearTrace_comp_comm (hop.comp_left _) (koszulSlotProj r S),
      ← ContinuousLinearMap.comp_assoc, koszulSlotProj_comp_embed, ContinuousLinearMap.id_comp]
  simp_rw [hsingle, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_koszulIdx]

/-- Koszul homotopy alternating-trace identity on `DworkSpace p (m + 1) (p * dworkC p)`:
if `op` is nuclear and satisfies `op ∘ relOp i = q_c • (relOp i ∘ op)` (`1 ≤ m`), then
`(q_c - 1)^m * nuclearTrace(op) = (-1)^m * nuclearTrace(koszulProj ∘ op)`. -/
theorem koszul_homotopy_trace_eq {m : ℕ} (hm : 1 ≤ m) (s : ℤˣ) (q_c : ℂ_[p])
    (op : DworkSpace p (m + 1) ((p : ℝ) * dworkC p) →L[ℂ_[p]]
      DworkSpace p (m + 1) ((p : ℝ) * dworkC p))
    (hop : IsNuclear (dworkToWeightedOp op))
    (hrel : ∀ (i : Fin m) (f : DworkSpace p (m + 1) ((p : ℝ) * dworkC p)),
      op (relOp DworkSpace.p_mul_dworkC_lt s i f) =
        q_c • relOp DworkSpace.p_mul_dworkC_lt s i (op f)) :
    (q_c - 1) ^ m * nuclearTrace (dworkToWeightedOp op) =
      (-1 : ℂ_[p]) ^ m *
        nuclearTrace (dworkToWeightedOp
          ((koszulProj dworkB_le_p_mul_dworkC le_rfl s).comp op)) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let hlo : dworkB p ≤ (p : ℝ) * dworkC p := dworkB_le_p_mul_dworkC
  let hhi : (p : ℝ) * dworkC p ≤ (p : ℝ) * dworkC p := le_rfl
  let d : ∀ r : ℕ,
      WeightedC0 p (KoszulIdx (M + 1) r × (Fin (M + 2) → ℕ))
          (fun sv => dworkWeight p (M + 2) ((p : ℝ) * dworkC p) sv.2) →L[ℂ_[p]]
        WeightedC0 p (KoszulIdx (M + 1) (r + 1) × (Fin (M + 2) → ℕ))
          (fun sv => dworkWeight p (M + 2) ((p : ℝ) * dworkC p) sv.2) :=
    fun r => (koszulToWeightedCLM (r + 1)).toContinuousLinearMap.comp
      ((koszulDiff (relOp DworkSpace.p_mul_dworkC_lt s) r).comp
        (koszulToWeightedCLM r).symm.toContinuousLinearMap)
  let ht : ∀ r : ℕ,
      WeightedC0 p (KoszulIdx (M + 1) (r + 1) × (Fin (M + 2) → ℕ))
          (fun sv => dworkWeight p (M + 2) ((p : ℝ) * dworkC p) sv.2) →L[ℂ_[p]]
        WeightedC0 p (KoszulIdx (M + 1) r × (Fin (M + 2) → ℕ))
          (fun sv => dworkWeight p (M + 2) ((p : ℝ) * dworkC p) sv.2) :=
    fun r => (koszulToWeightedCLM r).toContinuousLinearMap.comp
      ((koszulHomotopy hlo hhi s r).comp
        (koszulToWeightedCLM (r + 1)).symm.toContinuousLinearMap)
  let π : WeightedC0 p (KoszulIdx (M + 1) (M + 1) × (Fin (M + 2) → ℕ))
        (fun sv => dworkWeight p (M + 2) ((p : ℝ) * dworkC p) sv.2) →L[ℂ_[p]]
      WeightedC0 p (KoszulIdx (M + 1) (M + 1) × (Fin (M + 2) → ℕ))
        (fun sv => dworkWeight p (M + 2) ((p : ℝ) * dworkC p) sv.2) :=
    (koszulToWeightedCLM (M + 1)).toContinuousLinearMap.comp
      ((koszulTopProj hlo hhi s).comp
        (koszulToWeightedCLM (M + 1)).symm.toContinuousLinearMap)
  let u : ∀ r : ℕ,
      WeightedC0 p (KoszulIdx (M + 1) r × (Fin (M + 2) → ℕ))
          (fun sv => dworkWeight p (M + 2) ((p : ℝ) * dworkC p) sv.2) →L[ℂ_[p]]
        WeightedC0 p (KoszulIdx (M + 1) r × (Fin (M + 2) → ℕ))
          (fun sv => dworkWeight p (M + 2) ((p : ℝ) * dworkC p) sv.2) :=
    fun r => q_c ^ (M + 1 - r) •
      ((koszulToWeightedCLM r).toContinuousLinearMap.comp
        ((koszulDiagOp op r).comp (koszulToWeightedCLM r).symm.toContinuousLinearMap))
  have hu : ∀ r ≤ M + 1, IsNuclear (u r) := fun r _ =>
    (nuclearTrace_koszulDiagOp hop r).1.smul _
  have hcomm : ∀ r ≤ M, (u (r + 1)).comp (d r) = (d r).comp (u r) := by
    intro r hr
    ext w sv
    have hpow : M + 1 - r = (M + 1 - (r + 1)) + 1 := by omega
    have hsymm_r : ((koszulToWeightedCLM r).symm : _ → _) (u r w) =
        q_c ^ (M + 1 - r) • koszulDiagOp op r ((koszulToWeightedCLM r).symm w) := by
      simp only [u, FunLike.coe_smul, Pi.smul_apply, map_smul,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply]
    have hsymm_r1 : ((koszulToWeightedCLM (r + 1)).symm : _ → _) (d r w) =
        koszulDiff (relOp DworkSpace.p_mul_dworkC_lt s) r ((koszulToWeightedCLM r).symm w) := by
      simp only [d, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply]
    change q_c ^ (M + 1 - (r + 1)) *
        (op (((koszulToWeightedCLM (r + 1)).symm (d r w)) sv.1)).coeff sv.2 =
      (koszulDiff (relOp DworkSpace.p_mul_dworkC_lt s) r
        ((koszulToWeightedCLM r).symm (u r w)) sv.1).coeff sv.2
    rw [hsymm_r, hsymm_r1, map_smul, Pi.smul_apply, DworkSpace.coeff_smul, hpow, pow_succ,
      mul_comm _ q_c, koszulDiff_apply, koszulDiff_apply, map_sum, DworkSpace.coeff_sum,
      DworkSpace.coeff_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change q_c ^ (M + 1 - (r + 1)) * (op ((-1 : ℂ_[p]) ^ koszulSign sv.1.val i.val •
        relOp DworkSpace.p_mul_dworkC_lt s i.val _)).coeff sv.2 =
      q_c * q_c ^ (M + 1 - (r + 1)) * (((-1 : ℂ_[p]) ^ koszulSign sv.1.val i.val •
        relOp DworkSpace.p_mul_dworkC_lt s i.val (op _)).coeff sv.2)
    rw [map_smul, hrel i.val, DworkSpace.coeff_smul, DworkSpace.coeff_smul, DworkSpace.coeff_smul]
    ring
  have h0 : (ht 0).comp (d 0) = ContinuousLinearMap.id ℂ_[p] _ := by
    ext w sv
    have h := congr_arg (fun L => L ((koszulToWeightedCLM 0).symm w))
      (koszulHomotopy_zero_comp_diff hlo hhi s (Nat.succ_pos M))
    simpa [ht, d] using congr_arg (fun ω => (koszulToWeightedCLM 0 ω) sv) h
  have hmid : ∀ r < M, (d r).comp (ht r) + (ht (r + 1)).comp (d (r + 1)) =
      ContinuousLinearMap.id ℂ_[p] _ := by
    intro r hr
    ext w sv
    have h := congr_arg (fun L => L ((koszulToWeightedCLM (r + 1)).symm w))
      (koszulHomotopy_middle_eq hlo hhi s (by omega : r + 1 < M + 1))
    simpa [ht, d] using congr_arg (fun ω => (koszulToWeightedCLM (r + 1) ω) sv) h
  have htop : (d M).comp (ht M) = ContinuousLinearMap.id ℂ_[p] _ - π := by
    ext w sv
    have h := congr_arg (fun L => L ((koszulToWeightedCLM (M + 1)).symm w))
      (koszulHomotopy_top_eq hlo hhi s M)
    simpa [ht, d, π] using congr_arg (fun ω => (koszulToWeightedCLM (M + 1) ω) sv) h
  have hmain := nuclearTrace_homotopy_eq d ht π u hu hcomm h0 hmid htop
  have hlhs : ∑ r ∈ Finset.range (M + 2), (-1 : ℂ_[p]) ^ r * nuclearTrace (u r) =
      (q_c - 1) ^ (M + 1) * nuclearTrace (dworkToWeightedOp op) := by
    have hterm : ∀ r ∈ Finset.range (M + 2),
        (-1 : ℂ_[p]) ^ r * nuclearTrace (u r) =
          ((-1 : ℂ_[p]) ^ r * q_c ^ (M + 1 - r) * ((M + 1).choose r : ℂ_[p])) *
            nuclearTrace (dworkToWeightedOp op) := fun r _ => by
      rw [nuclearTrace_smul, (nuclearTrace_koszulDiagOp hop r).2]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    congr 1
    rw [show q_c - 1 = (-1 : ℂ_[p]) + q_c by ring, add_pow]
  have hrhs : nuclearTrace (π.comp (u (M + 1))) =
      nuclearTrace (dworkToWeightedOp ((koszulProj hlo hhi s).comp op)) := by
    let eTop : WeightedC0 p (KoszulIdx (M + 1) (M + 1) × (Fin (M + 2) → ℕ))
          (fun sv => dworkWeight p (M + 2) ((p : ℝ) * dworkC p) sv.2) →L[ℂ_[p]]
        WeightedC0 p (Fin (M + 2) → ℕ) (dworkWeight p (M + 2) ((p : ℝ) * dworkC p)) :=
      DworkSpace.toWeightedCLM.toContinuousLinearMap.comp
        (koszulTopEquiv.toContinuousLinearMap.comp
          (koszulToWeightedCLM (M + 1)).symm.toContinuousLinearMap)
    let eTopInv : WeightedC0 p (Fin (M + 2) → ℕ)
          (dworkWeight p (M + 2) ((p : ℝ) * dworkC p)) →L[ℂ_[p]]
        WeightedC0 p (KoszulIdx (M + 1) (M + 1) × (Fin (M + 2) → ℕ))
          (fun sv => dworkWeight p (M + 2) ((p : ℝ) * dworkC p) sv.2) :=
      (koszulToWeightedCLM (M + 1)).toContinuousLinearMap.comp
        (koszulTopEquiv.symm.toContinuousLinearMap.comp
          DworkSpace.toWeightedCLM.symm.toContinuousLinearMap)
    have he1 : eTop.comp eTopInv = ContinuousLinearMap.id ℂ_[p] _ := by
      ext f v; rfl
    have hproj_def : ∀ f : DworkSpace p (M + 2) ((p : ℝ) * dworkC p),
        koszulTopProj hlo hhi s (koszulTopEquiv.symm f) (topKoszulIdx (M + 1)) =
          koszulProj hlo hhi s f := fun _ => rfl
    have hconj : π.comp (u (M + 1)) =
        eTopInv.comp ((dworkToWeightedOp ((koszulProj hlo hhi s).comp op)).comp eTop) := by
      ext w sv
      have hS : sv.1 = topKoszulIdx (M + 1) := koszulIdx_top_eq sv.1
      have hdiag : (fun T : KoszulIdx (M + 1) (M + 1) =>
          op (((koszulToWeighted (M + 1)).symm w) T)) =
          koszulTopEquiv.symm
            (op (((koszulToWeighted (M + 1)).symm w) (topKoszulIdx (M + 1)))) := by
        ext T; rw [koszulIdx_top_eq T]; rfl
      change (koszulTopProj hlo hhi s
          ((q_c ^ (M + 1 - (M + 1))) •
            fun T : KoszulIdx (M + 1) (M + 1) =>
              op (((koszulToWeighted (M + 1)).symm w) T)) sv.1).coeff sv.2 =
        (koszulProj hlo hhi s
          (op (((koszulToWeighted (M + 1)).symm w) (topKoszulIdx (M + 1))))).coeff sv.2
      rw [Nat.sub_self, pow_zero, one_smul, hS, hdiag, hproj_def]
    have hnuc : IsNuclear (eTopInv.comp (dworkToWeightedOp ((koszulProj hlo hhi s).comp op))) := by
      rw [dworkToWeightedOp_comp]
      exact (hop.comp_left _).comp_left _
    rw [hconj, ← ContinuousLinearMap.comp_assoc, nuclearTrace_comp_comm hnuc eTop,
      ← ContinuousLinearMap.comp_assoc, he1, ContinuousLinearMap.id_comp]
  rw [← hlhs, hmain, hrhs]

end KoszulTrace

end Dwork

end
