/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.ExpGhostSystem

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Wilkie's Part III: Nonsingular Reflection for Exponential Polynomial Systems

Combines the ghost-system `rexpDcl`-generation engine from `ExpGhostSystem.lean` with the value
group inequality and Steinitz exchange from `RexpDim.lean` and super-polynomial exponential growth
from `ExpArchVal.lean` to prove that every nonsingular solution of a square exponential polynomial
system over a submodel `M ↪[L_exp] N` already lies in `Set.range f`
(`Real.exists_preimage_of_nonsingular_exp_system`).
-/

open FirstOrder FirstOrder.Language

namespace Real

private lemma expOp_nsmul_ng {M : Type*}
    [(realExpansion expFunctionFamily).Structure M] [M ⊨ realExpansionTheory expFunctionFamily]
    (k : ℕ) (x : RexpCarrier (ExpToRexp M)) :
    expOp (k • x) = (expOp x) ^ k := by
  induction k with
  | zero => simp [expOp_zero]
  | succ k ih => rw [succ_nsmul, expOp_add, ih, pow_succ]

private lemma expOp_zsmul_ng {M : Type*}
    [(realExpansion expFunctionFamily).Structure M] [M ⊨ realExpansionTheory expFunctionFamily]
    (z : ℤ) (x : RexpCarrier (ExpToRexp M)) :
    expOp (z • x) = (expOp x) ^ z := by
  cases z with
  | ofNat n => rw [Int.ofNat_eq_natCast, natCast_zsmul, zpow_natCast, expOp_nsmul_ng]
  | negSucc n => rw [negSucc_zsmul, zpow_negSucc, expOp_neg, expOp_nsmul_ng]

private lemma expOp_finset_sum {M ι : Type*}
    [(realExpansion expFunctionFamily).Structure M] [M ⊨ realExpansionTheory expFunctionFamily]
    (s : Finset ι) (g : ι → RexpCarrier (ExpToRexp M)) :
    expOp (∑ i ∈ s, g i) = ∏ i ∈ s, expOp (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expOp_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, expOp_add, ih]

private lemma valAbs_finset_prod {K ι : Type*}
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (s : Finset ι) (f : ι → RexpCarrier K) (hf : ∀ i ∈ s, f i ≠ 0) :
    valAbs (∏ i ∈ s, f i) = ∑ i ∈ s, valAbs (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, valAbs_of_pos zero_lt_one, valPos_one]
  | @insert a s ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod0 : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr hs0
    rw [Finset.prod_insert ha, Finset.sum_insert ha, valAbs_mul ha0 hprod0, ih hs0]

private lemma valAbs_expOp_sum_zsmul {M : Type*}
    [(realExpansion expFunctionFamily).Structure M] [M ⊨ realExpansionTheory expFunctionFamily]
    {r : ℕ} (p : Fin r → ℤ) (x : Fin r → RexpCarrier (ExpToRexp M)) :
    valAbs (expOp (∑ i : Fin r, p i • x i)) = ∑ i : Fin r, p i • valAbs (expOp (x i)) := by
  rw [expOp_finset_sum]
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin r)), expOp (p i • x i) ≠ 0 :=
    fun i _ ↦ (expOp_pos _).ne'
  rw [valAbs_finset_prod _ _ hne]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [expOp_zsmul_ng, valAbs_zpow (expOp_pos (x i)).ne']

private lemma exists_clear_den {ι : Type*} [Finite ι] (c : ι → ℚ) :
    ∃ (D : ℕ) (p : ι → ℤ), 0 < D ∧ ∀ i : ι, (p i : ℚ) = (D : ℚ) * c i := by
  cases nonempty_fintype ι
  let D : ℕ := ∏ i : ι, (c i).den
  have hD : 0 < D := Finset.prod_pos fun i _ ↦ (c i).pos
  refine ⟨D, fun i ↦ (c i).num * ((D / (c i).den : ℕ) : ℤ), hD, fun i ↦ ?_⟩
  have hdvd : (c i).den ∣ D := Finset.dvd_prod_of_mem (fun j ↦ (c j).den) (Finset.mem_univ i)
  have hmul : (D / (c i).den : ℕ) * (c i).den = D := Nat.div_mul_cancel hdvd
  have hden : ((c i).den : ℚ) * c i = ((c i).num : ℚ) := by
    rw [mul_comm]; exact Rat.mul_den_eq_num (c i)
  push_cast
  calc
    ((c i).num : ℚ) * ((D / (c i).den : ℕ) : ℚ)
      = ((c i).den : ℚ) * c i * ((D / (c i).den : ℕ) : ℚ) := by rw [hden]
    _ = (((D / (c i).den : ℕ) * (c i).den : ℕ) : ℚ) * c i := by push_cast; ring
    _ = (D : ℚ) * c i := by rw [hmul]

private lemma isFinite_of_isArchUnit_expOp {M : Type*}
    [(realExpansion expFunctionFamily).Structure M] [M ⊨ realExpansionTheory expFunctionFamily]
    {x : RexpCarrier (ExpToRexp M)} (h : isArchUnit (expOp x)) : isFinite x := by
  have h1 : isFinite (expOp x) := h.1
  have h2 : isFinite (expOp (-x)) := by
    rw [expOp_neg]; exact (isArchUnit_inv_iff.mpr h).1
  have habs : |x| ≤ expOp x + expOp (-x) := by
    have hp1 : 0 < expOp x := expOp_pos x
    have hp2 : 0 < expOp (-x) := expOp_pos (-x)
    have hle1 : x ≤ expOp x := by linarith [one_add_le_expOp x]
    have hle2 : -x ≤ expOp (-x) := by linarith [one_add_le_expOp (-x)]
    rw [abs_le]; constructor <;> linarith
  exact isFinite_abs_iff.mp (isFinite_of_nonneg_of_le (abs_nonneg x) habs (isFinite_add h1 h2))

private lemma valAbs_qsmul_rc {K : Type*}
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    {q : ℚ} (hq : q ≠ 0) {x : RexpCarrier K} (hx : x ≠ 0) :
    valAbs (q • x) = valAbs x := by
  rw [Rat.smul_def]
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hcast : (q : RexpCarrier K) = rexpRealHom K (q : ℝ) := (map_ratCast (rexpRealHom K) q).symm
  have hqK : (q : RexpCarrier K) ≠ 0 := by exact_mod_cast hq
  rw [valAbs_mul hqK hx, hcast, valAbs_rexpRealHom hqR, zero_add]

private lemma valAbs_expOp_of_pos_gt {M : Type*}
    [(realExpansion expFunctionFamily).Structure M] [M ⊨ realExpansionTheory expFunctionFamily]
    {z : RexpCarrier (ExpToRexp M)} (hz : 0 < z) (hinf : ¬ isFinite z) (D : ℕ) :
    D • valAbs z < valAbs (expOp z) := by
  have hne : expOp z / z ^ D ≠ 0 := div_ne_zero (expOp_pos z).ne' (pow_ne_zero D hz.ne')
  have hpos : 0 < valAbs (expOp z / z ^ D) :=
    (valAbs_pos_iff hne).mpr (not_isFinite_expOp_div_pow hz hinf D)
  rw [valAbs_div (expOp_pos z).ne' (pow_ne_zero D hz.ne'), valAbs_pow hz.ne' D, sub_pos] at hpos
  exact hpos

private lemma valAbs_eq_of_strictly_decreasing_sum {K : Type*}
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    {r : ℕ} (w : Fin (r + 1) → RexpCarrier K) (hw_ne : ∀ t, w t ≠ 0)
    (hw_dec : ∀ i j : Fin (r + 1), i < j → valAbs (w j) < valAbs (w i))
    (α : Fin (r + 1) → ℚ) (hα : ∃ t, α t ≠ 0) :
    ∃ s : Fin (r + 1),
      ∑ t : Fin (r + 1), α t • w t ≠ 0 ∧
        valAbs (∑ t : Fin (r + 1), α t • w t) = valAbs (w s) := by
  classical
  let S : Finset (Fin (r + 1)) := Finset.univ.filter (fun t ↦ α t ≠ 0)
  have hS_ne : S.Nonempty := by
    obtain ⟨t, ht⟩ := hα
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
  let s : Fin (r + 1) := S.min' hS_ne
  have hs_mem : s ∈ S := Finset.min'_mem S hS_ne
  have hs_α : α s ≠ 0 := (Finset.mem_filter.mp hs_mem).2
  have hsum_eq : ∑ t : Fin (r + 1), α t • w t =
      α s • w s + ∑ t ∈ S.erase s, α t • w t := by
    have h1 : ∑ t : Fin (r + 1), α t • w t = ∑ t ∈ S, α t • w t := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t ↦ α t ≠ 0)]
      have h0 : ∑ t ∈ Finset.univ.filter (fun t ↦ ¬ α t ≠ 0), α t • w t = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        have htz : α t = 0 := not_not.mp (Finset.mem_filter.mp ht).2
        simp [htz]
      rw [h0, add_zero]
    rw [h1, ← Finset.add_sum_erase _ _ hs_mem]
  have htail : ∀ U : Finset (Fin (r + 1)), (∀ t ∈ U, s < t ∧ α t ≠ 0) →
      (∑ t ∈ U, α t • w t = 0) ∨
        (∑ t ∈ U, α t • w t ≠ 0 ∧
          valAbs (∑ t ∈ U, α t • w t) < valAbs (w s)) := by
    intro U hU
    induction U using Finset.induction_on with
    | empty => left; simp
    | @insert a U haU ih =>
      rw [Finset.sum_insert haU]
      have ha := hU a (Finset.mem_insert_self a U)
      have hcur_ne : α a • w a ≠ 0 := smul_ne_zero ha.2 (hw_ne a)
      have hcur_lt : valAbs (α a • w a) < valAbs (w s) := by
        rw [valAbs_qsmul_rc ha.2 (hw_ne a)]; exact hw_dec s a ha.1
      rcases ih (fun t ht ↦ hU t (Finset.mem_insert_of_mem ht)) with h0 | ⟨hne, hlt⟩
      · right; rw [h0, add_zero]; exact ⟨hcur_ne, hcur_lt⟩
      · by_cases hsum0 : α a • w a + ∑ t ∈ U, α t • w t = 0
        · left; exact hsum0
        · right
          refine ⟨hsum0, (valAbs_add_le_max hcur_ne hne hsum0).trans_lt (max_lt hcur_lt hlt)⟩
  have herase : ∀ t ∈ S.erase s, s < t ∧ α t ≠ 0 := fun t ht ↦ by
    have htS : t ∈ S := Finset.mem_of_mem_erase ht
    have hts : t ≠ s := Finset.ne_of_mem_erase ht
    exact ⟨lt_of_le_of_ne (Finset.min'_le S t htS) hts.symm, (Finset.mem_filter.mp htS).2⟩
  have hlead_ne : α s • w s ≠ 0 := smul_ne_zero hs_α (hw_ne s)
  have hlead_val : valAbs (α s • w s) = valAbs (w s) := valAbs_qsmul_rc hs_α (hw_ne s)
  refine ⟨s, ?_⟩
  rw [hsum_eq]
  rcases htail (S.erase s) herase with h0 | ⟨hrest_ne, hrest_lt⟩
  · rw [h0, add_zero]; exact ⟨hlead_ne, hlead_val⟩
  · rw [← hlead_val] at hrest_lt
    have hadd := valAbs_add_eq_left_of_lt hlead_ne hrest_ne hrest_lt
    exact ⟨hadd.1, hadd.2.trans hlead_val⟩

private lemma moduleFinite_and_finrank_zero_of_range_eq_top {A B : Type*}
    [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    {f : A →ₗ[ℚ] B} (h : f.range = ⊤) :
    Module.Finite ℚ (B ⧸ f.range) ∧ Module.finrank ℚ (B ⧸ f.range) = 0 := by
  have hsub : Subsingleton (B ⧸ f.range) := Submodule.Quotient.subsingleton_iff.mpr h
  refine ⟨Module.Finite.of_fg_top ?_, Module.finrank_zero_of_subsingleton⟩
  have htb : (⊤ : Submodule ℚ (B ⧸ f.range)) = ⊥ :=
    eq_bot_iff.mpr fun x _ ↦ by rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _
  rw [htb]; exact Submodule.fg_bot

/-- **Wilkie Part III (No Ghost Solutions)**: for every `L_exp`-embedding `f : M ↪[L_exp] N`
between models of `T_exp`, every nonsingular solution `b ∈ N^m` of a square exponential polynomial
system `H(f ∘ a, b) = 0`, `det(∂H/∂y)(f ∘ a, b) ≠ 0` with `a ∈ M^k`
lies in `Set.range f`. -/
public theorem exists_preimage_of_nonsingular_exp_system
    (M N : (realExpansionTheory expFunctionFamily).ModelType.{0, 0, 0})
    (f : M ↪[realExpansion expFunctionFamily] N) (k m : ℕ)
    (H : Fin m → MvPolynomial (Fin (k + m) ⊕ Fin (k + m)) ℝ)
    (a : Fin k → M) (b : Fin m → N)
    (hzero : ∀ i : Fin m, (expPolyTerm (H i)).realize (Fin.append (f ∘ a) b) =
      Structure.funMap (L := realExpansion expFunctionFamily)
        (RealExpansionFunc.constSym 0) Fin.elim0)
    (hdet : (expPolyTerm (uJacDet (P := k) (k := m) (r := 0) H)).realize
      (Fin.append (f ∘ a) b) ≠
      Structure.funMap (L := realExpansion expFunctionFamily)
        (RealExpansionFunc.constSym 0) Fin.elim0) :
    ∃ c : Fin m → M, f ∘ c = b := by
  classical
  let e := expToRexpEmb f
  let ι := rexpCarrierHom e
  let RM := RexpCarrier (ExpToRexp M)
  let RC := RexpCarrier (ExpToRexp N)
  let a' : Fin k → RM := fun i ↦ ⟨⟨a i⟩⟩
  let b' : Fin m → RC := fun j ↦ ⟨⟨b j⟩⟩
  have hιa : ∀ i : Fin k, ι (a' i) = ⟨⟨f (a i)⟩⟩ := fun i ↦
    RexpCarrier.ext (rexpCarrierHom_apply_val e ⟨⟨a i⟩⟩)
  have happend :
      Fin.append (ι ∘ a') b' = fun idx ↦ ⟨⟨Fin.append (f ∘ a) b idx⟩⟩ := by
    funext idx
    cases idx using Fin.addCases with
    | left i => simp [a', hιa]
    | right j => simp [b']
  have hzero_rc : (⟨⟨Structure.funMap (L := realExpansion expFunctionFamily)
      (RealExpansionFunc.constSym 0) Fin.elim0⟩⟩ : RC) = 0 := by
    rw [← map_zero (rexpRealHom (ExpToRexp N)), rexpRealHom_apply]
    rfl
  have hzero' : ∀ i : Fin m,
      MvPolynomial.eval
        (Sum.elim (Fin.append (ι ∘ a') b') (fun idx ↦ expOp (Fin.append (ι ∘ a') b' idx)))
        (MvPolynomial.map (rexpRealHom (ExpToRexp N)) (H i)) = 0 := fun i ↦ by
    rw [happend, ← realize_expPolyTerm_carrier (M := N) (H i) (Fin.append (f ∘ a) b), hzero i,
      hzero_rc]
  have hdet' :
      MvPolynomial.eval
        (Sum.elim (Fin.append (ι ∘ a') b') (fun idx ↦ expOp (Fin.append (ι ∘ a') b' idx)))
        (MvPolynomial.map (rexpRealHom (ExpToRexp N)) (uJacDet (P := k) (k := m) (r := 0) H)) ≠
        0 := by
    intro h0
    apply hdet
    have hreal : (⟨⟨(expPolyTerm (uJacDet (P := k) (k := m) (r := 0) H)).realize
        (Fin.append (f ∘ a) b)⟩⟩ : RC) = 0 := by
      have hrc := realize_expPolyTerm_carrier (M := N)
        (uJacDet (P := k) (k := m) (r := 0) H) (Fin.append (f ∘ a) b)
      rw [happend] at h0
      exact hrc.trans h0
    exact congrArg (fun z : RC ↦ z.val.val) (hreal.trans hzero_rc.symm)
  -- Build `ℚ`-submodules `range_ι`, `O_N`, and `W = range_ι ⊔ O_N` inside `RC`.
  let range_ι : Submodule ℚ RC :=
    { carrier := Set.range ι
      add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add ι x y⟩
      zero_mem' := ⟨0, map_zero ι⟩
      smul_mem' := by
        rintro q _ ⟨x, rfl⟩
        refine ⟨q • x, ?_⟩
        rw [Rat.smul_def, Rat.smul_def, map_mul, map_ratCast] }
  let O_N : Submodule ℚ RC :=
    { carrier := {x : RC | isFinite x}
      add_mem' := fun hx hy ↦ isFinite_add hx hy
      zero_mem' := isFinite_zero
      smul_mem' := fun q x hx ↦ by
        rw [Rat.smul_def, ← map_ratCast (rexpRealHom (ExpToRexp N)) q]
        exact isFinite_mul (isFinite_rexpRealHom (q : ℝ)) hx }
  let W : Submodule ℚ RC := range_ι ⊔ O_N
  have hmem_W : ∀ x : RC, x ∈ W ↔ ∃ c : RM, isFinite (x - ι c) := fun x ↦ by
    rw [Submodule.mem_sup]
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, z, hz, rfl⟩
      have hz' : isFinite z := hz
      exact ⟨c, by rw [add_sub_cancel_left]; exact hz'⟩
    · rintro ⟨c, hc⟩
      exact ⟨ι c, ⟨c, rfl⟩, x - ι c, hc, by ring⟩
  let qW : RC →ₗ[ℚ] (RC ⧸ W) := Submodule.mkQ W
  -- Choose a maximal subset `S_fin ⊆ Fin m` such that `qW ∘ b'` is `ℚ`-linearly independent.
  let P_ind : Finset (Fin m) → Prop :=
    fun s ↦ LinearIndependent ℚ (fun i : s ↦ qW (b' i.val))
  let C_ind : Finset (Finset (Fin m)) := Finset.univ.filter P_ind
  have hC_ne : C_ind.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, linearIndependent_empty_type⟩⟩
  obtain ⟨S_fin, hS_mem, hS_max⟩ := Finset.exists_max_image C_ind Finset.card hC_ne
  have hS_ind : LinearIndependent ℚ (fun i : S_fin ↦ qW (b' i.val)) :=
    (Finset.mem_filter.mp hS_mem).2
  have hS_span : ∀ l : Fin m,
      qW (b' l) ∈ Submodule.span ℚ (Set.range fun i : S_fin ↦ qW (b' i.val)) := fun l ↦ by
    by_cases hl : l ∈ S_fin
    · exact Submodule.subset_span ⟨⟨l, hl⟩, rfl⟩
    · by_contra hnot
      let S' : Finset (Fin m) := insert l S_fin
      have hind_ins : LinearIndependent ℚ (fun i : S' ↦ qW (b' i.val)) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        let l0 : S' := ⟨l, Finset.mem_insert_self l S_fin⟩
        have hsplit : ∑ i : S', g i • qW (b' i.val) =
            g l0 • qW (b' l) +
              ∑ j : S_fin, g ⟨j.val, Finset.mem_insert_of_mem j.property⟩ • qW (b' j.val) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l0)]
          congr 1
          symm
          refine Finset.sum_nbij
            (fun j : S_fin ↦ (⟨j.val, Finset.mem_insert_of_mem j.property⟩ : S'))
            (fun j _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ hl (by
              have hv : j.val = l := congrArg Subtype.val h
              exact hv ▸ j.property), Finset.mem_univ _⟩)
            (fun j₁ _ j₂ _ h ↦ Subtype.ext (congrArg (Subtype.val : S' → Fin m) h))
            (fun x hx ↦ by
              have hne : x.val ≠ l := fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h)
              have hxS : x.val ∈ S_fin := (Finset.mem_insert.mp x.property).resolve_left hne
              exact ⟨⟨x.val, hxS⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hsplit] at hg
        have hgl0 : g l0 = 0 := by
          by_contra hne
          have hq : qW (b' l) =
              ∑ j : S_fin,
                (-(g l0)⁻¹ * g ⟨j.val, Finset.mem_insert_of_mem j.property⟩) • qW (b' j.val) := by
            have h1 : g l0 • qW (b' l) =
                -∑ j : S_fin, g ⟨j.val, Finset.mem_insert_of_mem j.property⟩ • qW (b' j.val) :=
              eq_neg_of_add_eq_zero_left hg
            have h2 := congrArg ((g l0)⁻¹ • ·) h1
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_neg, Finset.smul_sum,
              ← Finset.sum_neg_distrib] at h2
            rw [h2]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [smul_smul, neg_mul, neg_smul]
          apply hnot
          rw [hq]
          exact Submodule.sum_mem _ fun j _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        rw [hgl0, zero_smul, zero_add] at hg
        have hrest := (Fintype.linearIndependent_iff.mp hS_ind) _ hg
        intro x
        by_cases hxl : x.val = l
        · have hx0 : x = l0 := Subtype.ext hxl; rw [hx0]; exact hgl0
        · have hxS : x.val ∈ S_fin := (Finset.mem_insert.mp x.property).resolve_left hxl
          exact hrest ⟨x.val, hxS⟩
      have hcard_le : S'.card ≤ S_fin.card :=
        hS_max S' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind_ins⟩)
      rw [show S'.card = S_fin.card + 1 from Finset.card_insert_of_notMem hl] at hcard_le
      omega
  -- Split on `r = S_fin.card`: `r = 0` reflects directly; `r ≥ 1` yields a contradiction.
  by_cases hr0 : S_fin.card = 0
  · have hS_empty : S_fin = ∅ := Finset.card_eq_zero.mp hr0
    have hfin : ∀ j : Fin m, ∃ c : RM, isFinite (b' j - ι c) := fun j ↦ by
      have hj := hS_span j
      have hempty : (Set.range fun i : S_fin ↦ qW (b' i.val)) = ∅ := by
        rw [Set.range_eq_empty_iff]
        exact ⟨fun i ↦ Finset.notMem_empty i.val (hS_empty ▸ i.property)⟩
      rw [hempty, Submodule.span_empty, Submodule.mem_bot] at hj
      exact (hmem_W (b' j)).mp ((Submodule.Quotient.mk_eq_zero W).mp hj)
    have hrange := exists_preimage_of_rank_zero f H a' b' hzero' hdet' hfin
    choose c' hc' using hrange
    refine ⟨fun j ↦ (c' j).val.val, funext fun j ↦ ?_⟩
    have h1 := congrArg (fun z : RC ↦ z.val.val) (hc' j)
    have h2 : (ι (c' j)).val.val = f (c' j).val.val := by
      have h3 := rexpCarrierHom_apply_val e (c' j)
      exact congrArg ExpToRexp.val h3
    exact h2.symm.trans h1
  · exfalso
    let r : ℕ := S_fin.card
    have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    let d : ℕ := m - r
    have hSc_card : Fintype.card (S_finᶜ : Finset (Fin m)) = d := by
      rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
    let eS₁ : Fin r ≃ S_fin := (Fintype.equivFinOfCardEq (by simp [r])).symm
    let eS₂ : Fin d ≃ (S_finᶜ : Finset (Fin m)) := (Fintype.equivFinOfCardEq hSc_card).symm
    let eSplit : S_fin ⊕ (S_finᶜ : Finset (Fin m)) ≃ Fin m :=
      { toFun := Sum.elim (fun x ↦ x.val) (fun x ↦ x.val)
        invFun := fun l ↦ if hl : l ∈ S_fin then Sum.inl ⟨l, hl⟩
          else Sum.inr ⟨l, Finset.mem_compl.mpr hl⟩
        left_inv := fun x ↦ by
          rcases x with ⟨l, hl⟩ | ⟨l, hl⟩
          · simp [hl]
          · simp [Finset.mem_compl.mp hl]
        right_inv := fun l ↦ by by_cases hl : l ∈ S_fin <;> simp [hl] }
    let σ : Fin r ⊕ Fin d ≃ Fin m := (eS₁.sumCongr eS₂).trans eSplit
    let b₁ : Fin r → RC := fun i ↦ b' (σ (Sum.inl i))
    let b₂ : Fin d → RC := fun j ↦ b' (σ (Sum.inr j))
    have hb₁_eq : ∀ i : Fin r, b₁ i = b' (eS₁ i).val := fun _ ↦ rfl
    have hb₁_ind : LinearIndependent ℚ (fun i : Fin r ↦ qW (b₁ i)) := by
      have hcomp := hS_ind.comp eS₁ eS₁.injective
      simpa only [Function.comp_def, hb₁_eq] using hcomp
    -- Express each `b₂ j` as a `ℚ`-linear combination of `b₁` modulo `W`.
    have hex_dep : ∀ j : Fin d, ∃ (αj : Fin r → ℚ) (c₁j : RM),
        isFinite ((b₂ j - ∑ i : Fin r, αj i • b₁ i) - ι c₁j) := fun j ↦ by
      have hmem : qW (b₂ j) ∈ Submodule.span ℚ (Set.range fun i : Fin r ↦ qW (b₁ i)) := by
        have h1 := hS_span (σ (Sum.inr j))
        have hrng : (Set.range fun i : S_fin ↦ qW (b' i.val)) =
            Set.range fun i : Fin r ↦ qW (b₁ i) := by
          ext x; constructor
          · rintro ⟨s, rfl⟩; exact ⟨eS₁.symm s, by simp [hb₁_eq]⟩
          · rintro ⟨i, rfl⟩; exact ⟨eS₁ i, congrArg qW (hb₁_eq i).symm⟩
        rwa [hrng] at h1
      obtain ⟨αj, hαj⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem
      have hsubW : b₂ j - ∑ i : Fin r, αj i • b₁ i ∈ W := by
        rw [← Submodule.Quotient.mk_eq_zero W]
        change qW (b₂ j - ∑ i : Fin r, αj i • b₁ i) = 0
        rw [map_sub, map_sum]
        simp only [map_smul]
        rw [hαj, sub_self]
      obtain ⟨c₁j, hc₁j⟩ := (hmem_W _).mp hsubW
      exact ⟨αj, c₁j, hc₁j⟩
    choose α c₁ hc₁ using hex_dep
    -- Clear denominators across all `(j, i)` and absorb standard parts into `M`.
    obtain ⟨D, pFlat, hD_pos, hpFlat⟩ :=
      exists_clear_den (fun p : Fin d × Fin r ↦ α p.1 p.2)
    let n : Fin d → Fin r → ℤ := fun j i ↦ pFlat (j, i)
    have hn_eq : ∀ j i, (n j i : ℚ) = (D : ℚ) * α j i := fun j i ↦ hpFlat (j, i)
    let rem : Fin d → RC := fun j ↦
      (D : ℚ) • ((b₂ j - ∑ i : Fin r, α j i • b₁ i) - ι (c₁ j))
    have hrem_fin : ∀ j : Fin d, isFinite (rem j) := fun j ↦ by
      have hmem : rem j ∈ O_N := O_N.smul_mem (D : ℚ) (hc₁ j)
      exact hmem
    let c₀ : Fin d → RM := fun j ↦
      (D : ℚ) • c₁ j + rexpRealHom (ExpToRexp M) (st (rem j))
    let u : Fin d → RC := fun j ↦ rem j - rexpRealHom (ExpToRexp N) (st (rem j))
    have hu_open : ∀ j : Fin d, -1 < u j ∧ u j < 1 := fun j ↦ by
      have hinf : isInfinitesimal (u j) := isInfinitesimal_sub_st (hrem_fin j)
      have hlt : |u j| < rexpRealHom (ExpToRexp N) 1 :=
        (isInfinitesimal_iff_forall_pos_real.mp hinf) 1 zero_lt_one
      rw [map_one] at hlt
      exact abs_lt.mp hlt
    have hlin : ∀ j : Fin d,
        D • b' (σ (Sum.inr j)) - ∑ i : Fin r, n j i • b' (σ (Sum.inl i)) =
          ι (c₀ j) + u j := fun j ↦ by
      change D • b₂ j - ∑ i : Fin r, n j i • b₁ i = ι (c₀ j) + u j
      have hι_c0 :
          ι (c₀ j) = (D : ℚ) • ι (c₁ j) + rexpRealHom (ExpToRexp N) (st (rem j)) := by
        simp only [c₀, ι, map_add, rexpCarrierHom_rexpRealHom, Rat.smul_def, map_mul,
          map_ratCast]
      have hsum_eq :
          ∑ i : Fin r, n j i • b₁ i = (D : ℚ) • ∑ i : Fin r, α j i • b₁ i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul, ← hn_eq j i, Int.cast_smul_eq_zsmul ℚ]
      rw [hι_c0, hsum_eq, ← Nat.cast_smul_eq_nsmul ℚ D]
      dsimp only [u, rem]
      rw [smul_sub, smul_sub]
      abel
    -- Apply bounded `rexpDcl`-generation from `ExpGhostSystem.lean`.
    obtain ⟨T, hT_card, hb_dcl, hexp_dcl⟩ :=
      exists_finset_rexpDcl_of_linear_deps f σ H a' b' hzero' hdet' D hD_pos n c₀ u hu_open hlin
    let A : Set RC := Set.range ι ∪ (T : Set RC)
    let K := rexpDclSub A
    let e_K : ExpToRexp M ↪[realExpansion rexpFunctionFamily] K :=
      rexpEmbToDclSub e (Set.subset_union_left.trans (subset_rexpDcl A))
    let j_K : K ↪[realExpansion rexpFunctionFamily] ExpToRexp N := rexpDclSubEmb A
    have hj_comp : j_K.comp e_K = e := rexpDclSubEmb_comp_embToDclSub e _
    have hfin_K_pair := finrank_valGroup_quot_rexpDclSub_le e T
    have hfin_K : Module.Finite ℚ (ValGroup K ⧸ (valMap e_K).range) := hfin_K_pair.1
    have hrank_le : Module.finrank ℚ (ValGroup K ⧸ (valMap e_K).range) ≤ T.card :=
      hfin_K_pair.2
    let _ := hfin_K
    -- Lift `expOp (b₁ i)` into `K` and prove their valuations are `ℚ`-indep mod `M`.
    have hexp_lift : ∀ i : Fin r, ∃ x : RexpCarrier K, rexpCarrierHom j_K x = expOp (b₁ i) :=
      fun i ↦ by
        have hmem : expOp (b₁ i) ∈ Set.range (rexpCarrierHom j_K) := by
          rw [range_rexpCarrierHom_rexpDclSubEmb]; exact hexp_dcl (σ (Sum.inl i))
        exact hmem
    choose E hE using hexp_lift
    let Q_K := ValGroup K ⧸ (valMap e_K).range
    let π_K : ValGroup K →ₗ[ℚ] Q_K := Submodule.mkQ (valMap e_K).range
    let v : Fin r → Q_K := fun i ↦ π_K (valAbs (E i))
    have hv_ind : LinearIndependent ℚ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hmem_range : ∑ i : Fin r, c i • valAbs (E i) ∈ (valMap e_K).range := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change π_K (∑ i : Fin r, c i • valAbs (E i)) = 0
        rw [map_sum]
        simpa only [map_smul] using hc
      obtain ⟨γM, hγM⟩ := hmem_range
      have hmap : valMap e γM = ∑ i : Fin r, c i • valAbs (expOp (b₁ i)) := by
        have h1 := congrArg (valMap j_K) hγM
        rw [← LinearMap.comp_apply, ← valMap_comp, hj_comp, map_sum] at h1
        simpa only [map_smul, valMap_valAbs, hE] using h1
      obtain ⟨⟨m_pos, hm_pos⟩, rfl⟩ := Quotient.exists_rep γM
      let m₀ : RM := logOp m_pos
      have hm_eq : valMap e (valPos m_pos hm_pos) = valAbs (expOp (ι m₀)) := by
        rw [← valAbs_of_pos hm_pos, valMap_valAbs, ← expOp_logOp hm_pos, rexpCarrierHom_expOp]
      change valMap e (valPos m_pos hm_pos) = ∑ i : Fin r, c i • valAbs (expOp (b₁ i)) at hmap
      rw [hm_eq] at hmap
      obtain ⟨D₁, p, hD₁_pos, hp⟩ := exists_clear_den c
      have hD₁_eq :
          valAbs (expOp (D₁ • ι m₀)) = valAbs (expOp (∑ i : Fin r, p i • b₁ i)) := by
        have h1 := congrArg (D₁ • ·) hmap
        rw [Finset.smul_sum] at h1
        have hL : D₁ • valAbs (expOp (ι m₀)) = valAbs (expOp (D₁ • ι m₀)) := by
          rw [expOp_nsmul_ng, valAbs_pow (expOp_pos _).ne']
        have hR : ∑ i : Fin r, D₁ • (c i • valAbs (expOp (b₁ i))) =
            valAbs (expOp (∑ i : Fin r, p i • b₁ i)) := by
          rw [valAbs_expOp_sum_zsmul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Nat.cast_smul_eq_nsmul ℚ D₁, smul_smul, ← hp i, Int.cast_smul_eq_zsmul ℚ]
        exact hL.symm.trans (h1.trans hR)
      have hdiff_val : valAbs (expOp (∑ i : Fin r, p i • b₁ i - ι (D₁ • m₀))) = 0 := by
        have hι_nsmul : ι (D₁ • m₀) = D₁ • ι m₀ := map_nsmul ι D₁ m₀
        rw [hι_nsmul, sub_eq_add_neg, expOp_add, expOp_neg,
          valAbs_mul (expOp_pos _).ne' (inv_ne_zero (expOp_pos _).ne'),
          valAbs_inv (expOp_pos _).ne', hD₁_eq, add_neg_cancel]
      have hdiff_fin : isFinite (∑ i : Fin r, p i • b₁ i - ι (D₁ • m₀)) :=
        isFinite_of_isArchUnit_expOp ((valAbs_eq_zero_iff (expOp_pos _).ne').mp hdiff_val)
      have hsum_W : ∑ i : Fin r, p i • b₁ i ∈ W :=
        (hmem_W _).mpr ⟨D₁ • m₀, hdiff_fin⟩
      have hsum_c_W : ∑ i : Fin r, c i • b₁ i ∈ W := by
        have hD₁_ne : (D₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD₁_pos.ne'
        have heq : ∑ i : Fin r, c i • b₁ i =
            (D₁ : ℚ)⁻¹ • ∑ i : Fin r, p i • b₁ i := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Int.cast_smul_eq_zsmul ℚ, hp i, smul_smul, inv_mul_cancel_left₀ hD₁_ne]
        rw [heq]; exact W.smul_mem _ hsum_W
      have hq_zero : ∑ i : Fin r, c i • qW (b₁ i) = 0 := by
        have h1 : qW (∑ i : Fin r, c i • b₁ i) = 0 :=
          (Submodule.Quotient.mk_eq_zero W).mpr hsum_c_W
        rw [map_sum] at h1
        simpa only [map_smul] using h1
      exact (Fintype.linearIndependent_iff.mp hb₁_ind) c hq_zero
    have hcard_le_rank : r ≤ Module.finrank ℚ Q_K := by
      simpa only [Fintype.card_fin] using hv_ind.fintype_card_le_finrank
    have hrank_eq : Module.finrank ℚ Q_K = r := le_antisymm (hrank_le.trans hT_card) hcard_le_rank
    have hv_span : Submodule.span ℚ (Set.range v) = ⊤ :=
      hv_ind.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hrank_eq])
    -- **No immediate element** in `rexpDcl A \ Set.range ι`.
    have hno_imm : ∀ w : RC, w ∈ rexpDcl A → w ∉ Set.range ι →
        ∃ m₀ : RM, valAbs (w - ι m₀) ∉ (valMap e).range := fun w hw hw_not ↦ by
      by_contra hall
      have hall' : ∀ m₀ : RM, valAbs (w - ι m₀) ∈ (valMap e).range := fun m₀ ↦ by
        by_contra hnot; exact hall ⟨m₀, hnot⟩
      have hw_not_dcl : w ∉ rexpDcl (Set.range ι) := by
        rwa [rexpDcl_range_eq e]
      obtain ⟨t₀, ht₀T, heq_dcl⟩ :=
        exists_exchange_finset_of_mem_rexpDcl (Set.range ι) T hw hw_not_dcl
      let A₁ : Set RC := insert w (Set.range ι)
      let M₁ := rexpDclSub A₁
      let e₁ : ExpToRexp M ↪[realExpansion rexpFunctionFamily] M₁ :=
        rexpEmbToDclSub e ((Set.subset_insert w _).trans (subset_rexpDcl A₁))
      let j₁ : M₁ ↪[realExpansion rexpFunctionFamily] ExpToRexp N := rexpDclSubEmb A₁
      have hj₁_comp : j₁.comp e₁ = e := rexpDclSubEmb_comp_embToDclSub e _
      have htop₁ : (valMap e₁).range = ⊤ :=
        valGroup_range_eq_top_of_forall_sub_mem e w hall'
      have hfin₁_pair := moduleFinite_and_finrank_zero_of_range_eq_top htop₁
      let T' : Finset RC := T.erase t₀
      have hT'_card : T'.card < r := by
        have h1 : T'.card + 1 = T.card := Finset.card_erase_add_one ht₀T
        omega
      let A₂ : Set RC := Set.range (rexpCarrierHom j₁) ∪ (T' : Set RC)
      have heq_A₂ : rexpDcl A₂ = rexpDcl A := by
        have hins_union : insert w (Set.range ι ∪ (T' : Set RC)) = A₁ ∪ (T' : Set RC) := by
          ext x; simp [A₁, or_assoc]
        have hA₂_eq : A₂ = rexpDcl A₁ ∪ (T' : Set RC) := by
          dsimp only [A₂, j₁]
          rw [range_rexpCarrierHom_rexpDclSubEmb]
        refine Set.Subset.antisymm ?_ ?_
        · rw [← rexpDcl_rexpDcl A]
          refine rexpDcl_mono ?_
          rw [hA₂_eq, heq_dcl, hins_union]
          exact Set.union_subset (rexpDcl_mono Set.subset_union_left)
            (Set.subset_union_right.trans (subset_rexpDcl _))
        · rw [heq_dcl, hins_union]
          refine rexpDcl_mono ?_
          rw [hA₂_eq]
          exact Set.union_subset_union_left _ (subset_rexpDcl A₁)
      let e₂ : M₁ ↪[realExpansion rexpFunctionFamily] rexpDclSub A₂ :=
        rexpEmbToDclSub j₁ (Set.subset_union_left.trans (subset_rexpDcl A₂))
      have hfin₂_pair := finrank_valGroup_quot_rexpDclSub_le j₁ T'
      have h12 := valGroup_quot_comp_le e₁ e₂ hfin₁_pair.1 hfin₂_pair.1
      let inc_K : rexpDclSub A₂ ↪[realExpansion rexpFunctionFamily] K :=
        rexpDclSubInc heq_A₂.le
      let inc_K_inv : K ↪[realExpansion rexpFunctionFamily] rexpDclSub A₂ :=
        rexpDclSubInc heq_A₂.symm.le
      have hinc_top : (valMap inc_K).range = ⊤ := by
        rw [eq_top_iff]; intro γ _
        refine ⟨valMap inc_K_inv γ, ?_⟩
        apply valMap_injective j_K
        rw [← LinearMap.comp_apply, ← valMap_comp, ← LinearMap.comp_apply, ← valMap_comp]
        have hcomp_id : (j_K.comp inc_K).comp inc_K_inv = j_K := by
          rw [rexpDclSubEmb_comp_inc, rexpDclSubEmb_comp_inc]
        rw [hcomp_id]
      have hinc_pair := moduleFinite_and_finrank_zero_of_range_eq_top hinc_top
      have hall_comp := valGroup_quot_comp_le (e₂.comp e₁) inc_K h12.1 hinc_pair.1
      have hcomp_eq : inc_K.comp (e₂.comp e₁) = e_K := by
        refine Embedding.ext fun m_el ↦ j_K.injective ?_
        change ((j_K.comp inc_K).comp (e₂.comp e₁)) m_el = (j_K.comp e_K) m_el
        rw [rexpDclSubEmb_comp_inc, ← Embedding.comp_assoc, rexpDclSubEmb_comp_embToDclSub,
          hj₁_comp, hj_comp]
      have hrank_lt : Module.finrank ℚ Q_K ≤ T'.card := by
        have h := hall_comp.2
        rw [hcomp_eq, hinc_pair.2, add_zero] at h
        have h' :
            Module.finrank ℚ (ValGroup (rexpDclSub A₂) ⧸ (valMap (e₂.comp e₁)).range) ≤
              T'.card := by
          have := h12.2
          rw [hfin₁_pair.2, zero_add] at this
          exact this.trans hfin₂_pair.2
        exact h.trans h'
      omega
    -- Subspace `U = span ℚ (range b₁) ⊔ range_ι` is contained in `rexpDcl A`.
    let U : Submodule ℚ RC := Submodule.span ℚ (Set.range b₁) ⊔ range_ι
    have hU_sub_dcl : ∀ w ∈ U, w ∈ rexpDcl A := by
      let subK : Submodule ℚ RC :=
        { carrier := Set.range (rexpCarrierHom j_K)
          add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add _ x y⟩
          zero_mem' := ⟨0, map_zero _⟩
          smul_mem' := by
            rintro q _ ⟨x, rfl⟩
            refine ⟨q • x, ?_⟩
            rw [Rat.smul_def, Rat.smul_def, map_mul, map_ratCast] }
      have hle : U ≤ subK := by
        refine sup_le (Submodule.span_le.mpr ?_) ?_
        · rintro _ ⟨i, rfl⟩
          change b₁ i ∈ Set.range (rexpCarrierHom j_K)
          rw [range_rexpCarrierHom_rexpDclSubEmb]
          exact hb_dcl (σ (Sum.inl i))
        · rintro _ ⟨x, rfl⟩
          change ι x ∈ Set.range (rexpCarrierHom j_K)
          rw [range_rexpCarrierHom_rexpDclSubEmb]
          exact subset_rexpDcl A (Set.mem_union_left _ ⟨x, rfl⟩)
      intro w hw
      have hw' : w ∈ Set.range (rexpCarrierHom j_K) := hle hw
      rwa [range_rexpCarrierHom_rexpDclSubEmb] at hw'
    -- **Step construction**: given `w ∈ U \ W` with `valAbs w ∉ Γ_M`, produce `w' ∈ U \ W`
    -- with `valAbs w' ∉ Γ_M` and `valAbs w' < valAbs w`.
    let Inv : RC → Prop := fun w ↦ w ∈ U ∧ w ∉ W ∧ valAbs w ∉ (valMap e).range
    have hstep : ∀ w : RC, Inv w → ∃ w' : RC, Inv w' ∧ valAbs w' < valAbs w := by
      rintro w ⟨hwU, hwW, hw_val⟩
      have hw_notfin : ¬ isFinite w := fun hf ↦ hwW (Submodule.mem_sup_right hf)
      have hw_ne : w ≠ 0 := fun h0 ↦ hw_notfin (h0 ▸ isFinite_zero)
      have hw_vpos : 0 < valAbs w := (valAbs_pos_iff hw_ne).mpr hw_notfin
      have hw_lift : w ∈ Set.range (rexpCarrierHom j_K) := by
        rw [range_rexpCarrierHom_rexpDclSubEmb]; exact hU_sub_dcl w hwU
      obtain ⟨wK, hwK⟩ := hw_lift
      have hmem_span : π_K (valAbs wK) ∈ Submodule.span ℚ (Set.range v) := by
        rw [hv_span]; exact Submodule.mem_top
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem_span
      have hsub_range : valAbs wK - ∑ i : Fin r, c i • valAbs (E i) ∈ (valMap e_K).range := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change π_K (valAbs wK - ∑ i : Fin r, c i • valAbs (E i)) = 0
        rw [map_sub, map_sum]
        simp only [map_smul]
        rw [hc, sub_self]
      obtain ⟨γM, hγM⟩ := hsub_range
      have hval_eq : valAbs w = ∑ i : Fin r, c i • valAbs (expOp (b₁ i)) + valMap e γM := by
        have h1 := congrArg (valMap j_K) hγM
        rw [← LinearMap.comp_apply, ← valMap_comp, hj_comp, map_sub, map_sum] at h1
        simp only [map_smul, valMap_valAbs, hwK, hE] at h1
        exact eq_add_of_sub_eq' h1.symm
      obtain ⟨⟨m_pos, hm_pos⟩, rfl⟩ := Quotient.exists_rep γM
      let a_z : RM := logOp m_pos
      have hm_eq : valMap e (valPos m_pos hm_pos) = valAbs (expOp (ι a_z)) := by
        rw [← valAbs_of_pos hm_pos, valMap_valAbs, ← expOp_logOp hm_pos, rexpCarrierHom_expOp]
      change valAbs w = ∑ i : Fin r, c i • valAbs (expOp (b₁ i)) +
        valMap e (valPos m_pos hm_pos) at hval_eq
      rw [hm_eq] at hval_eq
      obtain ⟨D₂, p, hD₂_pos, hp⟩ := exists_clear_den c
      let z : RC := ∑ i : Fin r, p i • b₁ i + ι (D₂ • a_z)
      have hz_exp_val : valAbs (expOp z) = D₂ • valAbs w := by
        have h1 := congrArg (D₂ • ·) hval_eq
        rw [smul_add, Finset.smul_sum] at h1
        have hι_nsmul : ι (D₂ • a_z) = D₂ • ι a_z := map_nsmul ι D₂ a_z
        have hz_eq : z = ∑ i : Fin r, p i • b₁ i + D₂ • ι a_z := by
          dsimp only [z]; rw [hι_nsmul]
        rw [hz_eq, expOp_add, valAbs_mul (expOp_pos _).ne' (expOp_pos _).ne',
          valAbs_expOp_sum_zsmul, expOp_nsmul_ng, valAbs_pow (expOp_pos _).ne']
        rw [h1]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Nat.cast_smul_eq_nsmul ℚ D₂, smul_smul, ← hp i, Int.cast_smul_eq_zsmul ℚ]
      have hzU : z ∈ U :=
        Submodule.add_mem U
          (Submodule.mem_sup_left (Submodule.sum_mem _ fun i _ ↦ by
            rw [← Int.cast_smul_eq_zsmul ℚ]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
          (Submodule.mem_sup_right ⟨D₂ • a_z, rfl⟩)
      have hzW : z ∉ W := by
        intro hz_in
        obtain ⟨m₁, hm₁⟩ := (hmem_W z).mp hz_in
        have hexp_eq : expOp z = expOp (ι m₁) * expOp (z - ι m₁) := by
          rw [← expOp_add, add_sub_cancel]
        have hunit : valAbs (expOp (z - ι m₁)) = 0 :=
          (valAbs_eq_zero_iff (expOp_pos _).ne').mpr (isArchUnit_expOp_of_isFinite hm₁)
        have hmem_D₂ : D₂ • valAbs w ∈ (valMap e).range := by
          rw [← hz_exp_val, hexp_eq, valAbs_mul (expOp_pos _).ne' (expOp_pos _).ne', hunit,
            add_zero, ← rexpCarrierHom_expOp]
          exact ⟨valAbs (expOp m₁), valMap_valAbs e _⟩
        have hD₂_ne : (D₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD₂_pos.ne'
        have hmem_w : valAbs w ∈ (valMap e).range := by
          have hsm : (D₂ : ℚ)⁻¹ • ((D₂ : ℚ) • valAbs w) ∈ (valMap e).range :=
            (valMap e).range.smul_mem _ (by rwa [Nat.cast_smul_eq_nsmul])
          rwa [inv_smul_smul₀ hD₂_ne] at hsm
        exact hw_val hmem_w
      have hz_notfin : ¬ isFinite z := fun hf ↦ hzW (Submodule.mem_sup_right hf)
      have hz_pos : 0 < z := by
        by_contra hle
        have hz_le : z ≤ 0 := not_lt.mp hle
        have hexp_le : expOp z ≤ 1 := by
          rw [← expOp_zero]; exact expOp_strictMono.monotone hz_le
        have hexp_fin : isFinite (expOp z) :=
          isFinite_of_nonneg_of_le (expOp_pos z).le hexp_le isFinite_one
        have hexp_vle : valAbs (expOp z) ≤ 0 :=
          (valAbs_le_zero_iff (expOp_pos z).ne').mpr hexp_fin
        have hD₂_pos_val : 0 < D₂ • valAbs w := by
          have hqpos : (0 : ℚ) < (D₂ : ℚ) := Nat.cast_pos.mpr hD₂_pos
          have h1 := qsmul_lt_qsmul_of_pos hqpos hw_vpos
          simpa only [smul_zero, Nat.cast_smul_eq_nsmul] using h1
        exact not_lt_of_ge hexp_vle (hz_exp_val ▸ hD₂_pos_val)
      have hz_not_range : z ∉ Set.range ι := fun hr ↦ hzW (Submodule.mem_sup_left hr)
      obtain ⟨m', hm'_val⟩ := hno_imm z (hU_sub_dcl z hzU) hz_not_range
      let w' : RC := z - ι m'
      have hw'U : w' ∈ U := Submodule.sub_mem U hzU (Submodule.mem_sup_right ⟨m', rfl⟩)
      have hw'W : w' ∉ W := fun hmem ↦ by
        have h1 : w' + ι m' ∈ W := W.add_mem hmem (Submodule.mem_sup_left ⟨m', rfl⟩)
        exact hzW (by simpa only [w', sub_add_cancel] using h1)
      have hw'_ne : w' ≠ 0 := fun h0 ↦ hw'W (h0 ▸ W.zero_mem)
      have hw'_le_z : valAbs w' ≤ valAbs z := by
        by_cases hm0 : m' = 0
        · simp [w', hm0]
        · have hιm_ne : ι m' ≠ 0 := fun h0 ↦ hm0
            ((rexpCarrierHom_strictMono e).injective (h0.trans (map_zero ι).symm))
          have hιm_mem : valAbs (ι m') ∈ (valMap e).range := ⟨valAbs m', valMap_valAbs e m'⟩
          have hz_split : z = w' + ι m' := (sub_add_cancel z (ι m')).symm
          rcases lt_trichotomy (valAbs w') (valAbs (ι m')) with hlt | heq | hgt
          · rw [hz_split, add_comm, (valAbs_add_eq_left_of_lt hιm_ne hw'_ne hlt).2]
            exact hlt.le
          · exact (hm'_val (heq ▸ hιm_mem)).elim
          · rw [hz_split, (valAbs_add_eq_left_of_lt hw'_ne hιm_ne hgt).2]
      have hD₂_lt : D₂ • valAbs w' < D₂ • valAbs w := by
        have h1 : D₂ • valAbs z < D₂ • valAbs w :=
          hz_exp_val ▸ valAbs_expOp_of_pos_gt hz_pos hz_notfin D₂
        exact lt_of_le_of_lt (nsmul_le_nsmul_right hw'_le_z D₂) h1
      have hw'_lt : valAbs w' < valAbs w := by
        by_contra hge
        exact not_lt_of_ge (nsmul_le_nsmul_right (not_lt.mp hge) D₂) hD₂_lt
      exact ⟨w', ⟨hw'U, hw'W, hm'_val⟩, hw'_lt⟩
    -- Build the strictly valuation-decreasing sequence `w_0, ..., w_r` in `U \ W`.
    let i0 : Fin r := ⟨0, hr_pos⟩
    have hb₁0_notW : b₁ i0 ∉ W := fun hmem ↦
      hb₁_ind.ne_zero i0 ((Submodule.Quotient.mk_eq_zero W).mpr hmem)
    have hb₁0_U : b₁ i0 ∈ U := Submodule.mem_sup_left (Submodule.subset_span ⟨i0, rfl⟩)
    obtain ⟨m₀, hm₀_val⟩ :=
      hno_imm (b₁ i0) (hU_sub_dcl (b₁ i0) hb₁0_U)
        (fun h ↦ hb₁0_notW (Submodule.mem_sup_left h))
    let w₀ : {x : RC // Inv x} :=
      ⟨b₁ i0 - ι m₀,
        Submodule.sub_mem U hb₁0_U (Submodule.mem_sup_right ⟨m₀, rfl⟩),
        fun hmem ↦ hb₁0_notW (by
          have h1 := W.add_mem hmem (Submodule.mem_sup_left ⟨m₀, rfl⟩)
          simpa only [sub_add_cancel] using h1),
        hm₀_val⟩
    let next : {x : RC // Inv x} → {x : RC // Inv x} :=
      fun x ↦ ⟨(hstep x.val x.property).choose, (hstep x.val x.property).choose_spec.1⟩
    have hnext_lt : ∀ x : {x : RC // Inv x}, valAbs (next x).val < valAbs x.val :=
      fun x ↦ (hstep x.val x.property).choose_spec.2
    let seq : ℕ → {x : RC // Inv x} := fun t ↦ Nat.rec w₀ (fun _ cur ↦ next cur) t
    have hseq_succ : ∀ t : ℕ, seq (t + 1) = next (seq t) := fun _ ↦ rfl
    have hseq_dec : ∀ a b : ℕ, a < b → valAbs (seq b).val < valAbs (seq a).val := by
      intro a b hab
      induction b with
      | zero => exact (Nat.not_lt_zero a hab).elim
      | succ k ih =>
        rw [hseq_succ k]
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hab) with hlt | rfl
        · exact (hnext_lt (seq k)).trans (ih hlt)
        · exact hnext_lt (seq a)
    let w : Fin (r + 1) → RC := fun t ↦ (seq t.val).val
    have hw_ne : ∀ t : Fin (r + 1), w t ≠ 0 := fun t h0 ↦
      (seq t.val).property.2.1 (by change w t ∈ W; rw [h0]; exact W.zero_mem)
    -- `r + 1` vectors in `U / range_ι` (`finrank ≤ r`) must be `ℚ`-linearly dependent.
    let qM : RC →ₗ[ℚ] (RC ⧸ range_ι) := Submodule.mkQ range_ι
    let V_sub : Submodule ℚ (RC ⧸ range_ι) := Submodule.span ℚ (Set.range (qM ∘ b₁))
    have hV_fin : Module.Finite ℚ V_sub :=
      Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range (qM ∘ b₁)))
    have hV_rank : Module.finrank ℚ V_sub ≤ r := by
      have h1 := finrank_span_le_card (R := ℚ) (Set.range (qM ∘ b₁))
      refine h1.trans ?_
      have h2 : (Set.range (qM ∘ b₁)).toFinset.card ≤ Fintype.card (Fin r) := by
        rw [Set.toFinset_range, ← Finset.card_univ]; exact Finset.card_image_le
      simpa only [Fintype.card_fin] using h2
    have hw_in_V : ∀ t : Fin (r + 1), qM (w t) ∈ V_sub := fun t ↦ by
      obtain ⟨s, hs, y, hy, hsy⟩ := Submodule.mem_sup.mp (seq t.val).property.1
      have hq_eq : qM (w t) = qM s := by
        rw [show w t = s + y from hsy.symm, map_add,
          show qM y = 0 from (Submodule.Quotient.mk_eq_zero range_ι).mpr hy, add_zero]
      rw [hq_eq]
      have hmap : qM s ∈ Submodule.map qM (Submodule.span ℚ (Set.range b₁)) :=
        ⟨s, hs, rfl⟩
      rwa [Submodule.map_span, ← Set.range_comp] at hmap
    let wV : Fin (r + 1) → V_sub := fun t ↦ ⟨qM (w t), hw_in_V t⟩
    have hnot_ind : ¬ LinearIndependent ℚ wV := fun hind ↦ by
      let _ := hV_fin
      have hcard := hind.fintype_card_le_finrank
      rw [Fintype.card_fin] at hcard
      omega
    have hex_dep_w : ∃ α_w : Fin (r + 1) → ℚ,
        (∑ t : Fin (r + 1), α_w t • wV t = 0) ∧ ∃ t, α_w t ≠ 0 := by
      rw [Fintype.linearIndependent_iff] at hnot_ind
      by_contra hnone
      apply hnot_ind
      intro g hg t
      by_contra hgt
      exact hnone ⟨g, hg, ⟨t, hgt⟩⟩
    obtain ⟨α_w, hα_sum, hα_ne⟩ := hex_dep_w
    have hsum_range : ∑ t : Fin (r + 1), α_w t • w t ∈ range_ι := by
      rw [← Submodule.Quotient.mk_eq_zero range_ι]
      change qM (∑ t : Fin (r + 1), α_w t • w t) = 0
      rw [map_sum]
      simp only [map_smul]
      have h1 := congrArg Subtype.val hα_sum
      simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] using h1
    obtain ⟨m_sum, hm_sum⟩ := hsum_range
    -- Ultrametric contradiction: `valAbs (∑ α_w t • w t) = valAbs (w s)` lies in `Γ_M`.
    obtain ⟨s, _, hs_val⟩ :=
      valAbs_eq_of_strictly_decreasing_sum w hw_ne
        (fun i j hij ↦ hseq_dec i.val j.val hij) α_w hα_ne
    have hmem_s : valAbs (w s) ∈ (valMap e).range := by
      rw [← hs_val, ← hm_sum]
      exact ⟨valAbs m_sum, valMap_valAbs e m_sum⟩
    exact (seq s.val).property.2.2 hmem_s

end Real
