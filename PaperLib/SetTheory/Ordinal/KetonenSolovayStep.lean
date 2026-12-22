module

public import PaperLib.SetTheory.Ordinal.KetonenSolovay

import Mathlib.SetTheory.Ordinal.Principal

/-!
# Recursive Cantor Normal Form Pseudo-Norm and Ketonen–Solovay Stepping Relation

This module develops the recursive Cantor normal form pseudo-norm and the Ketonen–Solovay
stepping preorder on ordinals below $\varepsilon_0$:

1. **Fundamental sequence positivity, monotonicity, and natural-sum splitting**:
   `Ordinal.ksFundSeq_pos`, `Ordinal.ksFundSeq_strictMono_of_isSuccLimit`,
   `Ordinal.exists_split_nadd`, and `Ordinal.ksFundSeq_nadd_le_ksFundSeq`.
2. **Bigorajska–Kotlarski recursive Cantor normal form pseudo-norm**: `Ordinal.ksPsn`
   ($\mathrm{psn}(\alpha)$), its evaluation laws on finite ordinals, $\omega$-powers, and Hessenberg
   natural sums, the Bigorajska–Kotlarski lower bound (`Ordinal.le_ksFundSeq_of_ksPsn_lt`), and
   sharp one-step bounds (`Ordinal.ksPsn_ksFundSeq_le`, `Ordinal.ksPsn_sub_one_le_ksPsn_ksFundSeq`).
3. **Ketonen–Solovay stepping relation**: `Ordinal.KSStep` ($\beta \Rightarrow_x \alpha$), order
   properties, Kotlarski's pseudo-norm criterion (`Ordinal.ksStep_of_le_of_ksPsn_lt`), Ketonen
   and Solovay's five stepping laws (`Ordinal.KSStep.add_left`, `Ordinal.KSStep.omega0_opow_mul`,
   `Ordinal.KSStep.omega0_opow`, `Ordinal.KSStep.succ_step`, `Ordinal.KSStep.ksFundSeq_of_lt`),
   and step-index monotonicity (`Ordinal.KSStep.mono_index`).

## Main declarations

- `Ordinal.ksPsn`: recursive base-$\omega$ Cantor normal form pseudo-norm $\mathrm{psn}(\alpha)$.
- `Ordinal.le_ksFundSeq_of_ksPsn_lt`: Bigorajska–Kotlarski lower bound
  $\mathrm{psn}(\alpha) < x \implies \alpha \le \{\beta\}(x)$ for $\alpha < \beta < \varepsilon_0$.
- `Ordinal.ksPsn_ksFundSeq_le`, `Ordinal.ksPsn_sub_one_le_ksPsn_ksFundSeq`: sharp one-step
  pseudo-norm bounds along $\{\alpha\}(x)$.
- `Ordinal.KSStep`: Ketonen–Solovay stepping relation $\beta \Rightarrow_x \alpha$.
- `Ordinal.ksStep_of_le_of_ksPsn_lt`: Kotlarski's criterion
  $\alpha \le \beta < \varepsilon_0 \land \mathrm{psn}(\alpha) < x \implies
  \beta \Rightarrow_x \alpha$.
- `Ordinal.KSStep.mono_index`: step-index monotonicity
  $1 \le x \le y \land \beta \Rightarrow_x \alpha \implies \beta \Rightarrow_y \alpha$.

## References

* Quentin Le Houérou, Ludovic Patey, *Partition theorems for Ketonen-Solovay largeness:
  Hardy-like version*, arXiv:2602.08778 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

section PseudoNormAndStepping

universe u

namespace Ordinal

private lemma ordPred_add_one_of_succ {γ : Ordinal.{u}}
    (hγ0 : γ ≠ 0) (hnlim : ¬ Order.IsSuccLimit γ) :
    ordPred γ + 1 = γ := by
  induction hγ : γ using Ordinal.limitRecOn with
  | zero => exact (hγ0 hγ).elim
  | add_one δ _ => rw [ordPred_add_one]
  | limit δ hlim _ => exact (hnlim (hγ ▸ hlim)).elim

private lemma ordPred_lt {γ : Ordinal.{u}} (hγ0 : γ ≠ 0) (hnlim : ¬ Order.IsSuccLimit γ) :
    ordPred γ < γ := by
  conv_rhs => rw [← ordPred_add_one_of_succ hγ0 hnlim]
  exact lt_add_one _

/-- For every $\alpha$ with $1 < \alpha < \varepsilon_0$ and $x \ge 1$, $\{\alpha\}(x) > 0$. -/
theorem ksFundSeq_pos {α : Ordinal.{u}} (hα1 : 1 < α) (hα : α < epsilon.{u} 0)
    {x : ℕ} (hx : 1 ≤ x) : 0 < ksFundSeq α x := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  by_cases hγ0 : shortCNFExp α = 0
  · rw [ksFundSeq_of_shortCNFExp_eq_zero hα0 hα hγ0]
    by_contra! hle
    have hb0 : shortCNFBase α = 0 := nonpos_iff_eq_zero.mp hle
    have hαeq : α = 1 := by
      rw [shortCNF_eq hα0, hγ0, hb0, zero_add, opow_zero]
    exact hα1.ne' hαeq
  · by_cases hlim : Order.IsSuccLimit (shortCNFExp α)
    · rw [ksFundSeq_of_isSuccLimit_shortCNFExp hα0 hα hlim]
      exact lt_of_lt_of_le (opow_pos _ omega0_pos) le_add_self
    · rw [ksFundSeq_of_succ_shortCNFExp hα0 hα hγ0 hlim]
      have hxpos : (0 : Ordinal.{u}) < (Nat.cast x : Ordinal.{u}) := Nat.cast_lt.mpr hx
      exact lt_of_lt_of_le (mul_pos (opow_pos _ omega0_pos) hxpos) le_add_self

/-- At every limit ordinal $\alpha < \varepsilon_0$, the sequence $x \mapsto \{\alpha\}(x)$ is
strictly increasing. -/
theorem ksFundSeq_strictMono_of_isSuccLimit {α : Ordinal.{u}}
    (hα : α < epsilon.{u} 0) (hlim : Order.IsSuccLimit α) :
    StrictMono (ksFundSeq α) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro x y hxy
    have hα0 : 0 < α := hlim.pos
    have hγ_lt : shortCNFExp α < α := shortCNFExp_lt_of_lt_epsilon0 hα0 hα
    have hγ_eps : shortCNFExp α < epsilon.{u} 0 := hγ_lt.trans hα
    have hγ0 : shortCNFExp α ≠ 0 := by
      intro h0
      have hsucc : α = shortCNFBase α + 1 := by
        conv_lhs => rw [shortCNF_eq hα0, h0, opow_zero]
      rw [hsucc, ← Order.succ_eq_add_one] at hlim
      exact Order.not_isSuccLimit_succ (a := shortCNFBase α) hlim
    by_cases hγlim : Order.IsSuccLimit (shortCNFExp α)
    · rw [ksFundSeq_of_isSuccLimit_shortCNFExp hα0 hα hγlim,
        ksFundSeq_of_isSuccLimit_shortCNFExp hα0 hα hγlim]
      exact (isNormal_add_right _).strictMono
        ((opow_lt_opow_iff_right one_lt_omega0).mpr (ih (shortCNFExp α) hγ_lt hγ_eps hγlim hxy))
    · rw [ksFundSeq_of_succ_shortCNFExp hα0 hα hγ0 hγlim,
        ksFundSeq_of_succ_shortCNFExp hα0 hα hγ0 hγlim]
      refine (isNormal_add_right _).strictMono ?_
      exact (isNormal_mul_right (opow_pos _ omega0_pos)).strictMono (Nat.cast_lt.mpr hxy)

/-- Natural-sum splitting: for any $\alpha, \beta < \varepsilon_0$, there exist
$\alpha', \beta' < \varepsilon_0$ with $\beta' \gg \alpha'$,
$\beta \oplus \alpha = \beta' + \alpha'$,
and $\{\beta\}(x) \oplus \alpha = \{\beta'\}(x) \oplus \alpha'$ for all $x \in \mathbb{N}$. -/
theorem exists_split_nadd {α β : Ordinal.{u}}
    (hα : α < epsilon.{u} 0) (hβ : β < epsilon.{u} 0) :
    ∃ α' β' : Ordinal.{u},
      α' < epsilon.{u} 0 ∧ β' < epsilon.{u} 0 ∧ CNFSeparated β' α' ∧
      nadd β α = β' + α' ∧
      (0 < β → 0 < β') ∧
      ∀ x : ℕ, nadd (ksFundSeq β x) α = nadd (ksFundSeq β' x) α' := by
  classical
  rcases eq_or_lt_of_le (zero_le (a := β)) with rfl | hβ0
  · exact ⟨α, 0, hα, epsilon_pos 0, cnfSeparated_zero_left α, by simp,
      fun h ↦ (lt_irrefl _ h).elim, fun _ ↦ rfl⟩
  · set γ₀ := shortCNFExp β
    let fsum := cnfCoeff α + cnfCoeff β
    let fge : Ordinal.{u} →₀ ℕ :=
      Finsupp.onFinset fsum.support (fun e ↦ if γ₀ ≤ e then fsum e else 0) fun e he ↦ by
        by_cases h : γ₀ ≤ e
        · rw [Finsupp.mem_support_iff]; simp only [h, ↓reduceIte, ne_eq] at he; exact he
        · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false] at he
    let flt : Ordinal.{u} →₀ ℕ :=
      Finsupp.onFinset fsum.support (fun e ↦ if γ₀ ≤ e then 0 else fsum e) fun e he ↦ by
        by_cases h : γ₀ ≤ e
        · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false] at he
        · rw [Finsupp.mem_support_iff]; simp only [h, ↓reduceIte, ne_eq] at he; exact he
    have hfsum : fge + flt = fsum := by
      ext e
      simp only [fge, flt, add_apply, Finsupp.onFinset_apply]
      split_ifs <;> omega
    set β' := cnfEval fge
    set α' := cnfEval flt
    have hsep : CNFSeparated β' α' := by
      right; right
      intro e₁ he₁ e₂ he₂
      rw [cnfCoeff_cnfEval, Finsupp.mem_support_iff, Finsupp.onFinset_apply] at he₁ he₂
      have h1 : γ₀ ≤ e₁ := by by_contra h; simp [h] at he₁
      have h2 : ¬ γ₀ ≤ e₂ := by by_contra h; simp [h] at he₂
      exact ((lt_of_not_ge h2).trans_le h1).le
    have hnadd_eq : nadd β α = β' + α' := by
      rw [cnfSeparated_iff_add_eq_nadd.mp hsep, nadd_comm β α, nadd_def]
      change cnfEval fsum = _
      rw [← hfsum, cnfEval_add_eq_nadd]
    have hnadd_eps : nadd β α < epsilon.{u} 0 := by
      rw [← omega0_opow_epsilon 0] at hα hβ ⊢
      exact nadd_lt_omega0_opow hβ hα
    have hβ'_le : β' ≤ nadd β α := hnadd_eq ▸ le_self_add
    have hα'_le : α' ≤ nadd β α := hnadd_eq ▸ le_add_self
    have hβ'_eps : β' < epsilon.{u} 0 := hβ'_le.trans_lt hnadd_eps
    have hα'_eps : α' < epsilon.{u} 0 := hα'_le.trans_lt hnadd_eps
    have hγ₀_mem_β : γ₀ ∈ (cnfCoeff β).support := shortCNFExp_mem_support hβ0
    have hγ₀_le_β' : ∀ e ∈ (cnfCoeff β').support, γ₀ ≤ e := by
      intro e he
      rw [cnfCoeff_cnfEval, Finsupp.mem_support_iff, Finsupp.onFinset_apply] at he
      by_contra h
      simp [h] at he
    have hγ₀_mem_β' : γ₀ ∈ (cnfCoeff β').support := by
      rw [cnfCoeff_cnfEval, Finsupp.mem_support_iff, Finsupp.onFinset_apply]
      simp only [le_rfl, ↓reduceIte, fsum, add_apply]
      have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hγ₀_mem_β)
      omega
    have hβ'0 : 0 < β' := by
      rw [pos_iff_ne_zero, ne_eq, ← cnfCoeff_eq_zero_iff, ← Finsupp.support_eq_empty]
      exact Finset.ne_empty_of_mem hγ₀_mem_β'
    have hexp_β' : shortCNFExp β' = γ₀ :=
      le_antisymm (shortCNFExp_le_of_mem_support hγ₀_mem_β')
        (hγ₀_le_β' _ (shortCNFExp_mem_support hβ'0))
    have hbase_nadd : nadd (shortCNFBase β') α' = nadd (shortCNFBase β) α := by
      rw [nadd_def, nadd_def]
      congr 1
      ext e
      simp only [cnfCoeff_shortCNFBase, add_apply, cnfDecAt_apply]
      rw [hexp_β']
      have hpos : 1 ≤ β.cnfCoeff γ₀ :=
        Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hγ₀_mem_β))
      dsimp only [β', α', γ₀] at hpos ⊢
      simp only [cnfCoeff_cnfEval, fge, flt, fsum, Finsupp.onFinset_apply, γ₀]
      by_cases hge : β.shortCNFExp ≤ e <;> by_cases heq : e = β.shortCNFExp <;>
        simp [hge, heq] <;> omega
    refine ⟨α', β', hα'_eps, hβ'_eps, hsep, hnadd_eq, fun _ ↦ hβ'0, fun x ↦ ?_⟩
    by_cases hγ0 : γ₀ = 0
    · have hγ0' : shortCNFExp β' = 0 := hexp_β'.trans hγ0
      rw [ksFundSeq_of_shortCNFExp_eq_zero hβ0 hβ hγ0,
        ksFundSeq_of_shortCNFExp_eq_zero hβ'0 hβ'_eps hγ0', hbase_nadd]
    · by_cases hlim : Order.IsSuccLimit γ₀
      · have hlim' : Order.IsSuccLimit (shortCNFExp β') := hexp_β'.symm ▸ hlim
        have hsep1 : CNFSeparated (shortCNFBase β) (ω ^ ksFundSeq γ₀ x) := by
          rw [cnfSeparated_opow_right_iff]
          rcases cnfSeparated_opow_right_iff.mp (cnfSeparated_shortCNF β) with hb0 | hb
          · exact Or.inl hb0
          · exact Or.inr fun e he ↦
              (ksFundSeq_lt hlim.pos ((shortCNFExp_lt_of_lt_epsilon0 hβ0 hβ).trans hβ) x).le.trans
                (hb e he)
        have hsep2 : CNFSeparated (shortCNFBase β') (ω ^ ksFundSeq γ₀ x) := by
          rw [cnfSeparated_opow_right_iff]
          rcases cnfSeparated_opow_right_iff.mp (cnfSeparated_shortCNF β') with hb0 | hb
          · exact Or.inl hb0
          · rw [hexp_β'] at hb
            exact Or.inr fun e he ↦
              (ksFundSeq_lt hlim.pos ((shortCNFExp_lt_of_lt_epsilon0 hβ0 hβ).trans hβ) x).le.trans
                (hb e he)
        rw [ksFundSeq_of_isSuccLimit_shortCNFExp hβ0 hβ hlim,
          ksFundSeq_of_isSuccLimit_shortCNFExp hβ'0 hβ'_eps hlim', hexp_β',
          cnfSeparated_iff_add_eq_nadd.mp hsep1, cnfSeparated_iff_add_eq_nadd.mp hsep2,
          nadd_right_comm, ← hbase_nadd, nadd_right_comm]
      · have hγ0' : shortCNFExp β' ≠ 0 := hexp_β'.symm ▸ hγ0
        have hlim' : ¬ Order.IsSuccLimit (shortCNFExp β') := hexp_β'.symm ▸ hlim
        have hsep1 :
            CNFSeparated (shortCNFBase β) (ω ^ ordPred γ₀ * (Nat.cast x : Ordinal.{u})) := by
          rcases eq_or_ne x 0 with rfl | hx0
          · simp
          · right
            rcases eq_or_ne (shortCNFBase β) 0 with hb0 | hbne
            · exact Or.inl hb0
            · right
              intro e₁ he₁ e₂ he₂
              rw [cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ hx0,
                Finset.mem_singleton] at he₂
              subst he₂
              rcases cnfSeparated_opow_right_iff.mp (cnfSeparated_shortCNF β) with hb0 | hb
              · exact (hbne hb0).elim
              · exact (ordPred_lt hγ0 hlim).le.trans (hb e₁ he₁)
        have hsep2 :
            CNFSeparated (shortCNFBase β') (ω ^ ordPred γ₀ * (Nat.cast x : Ordinal.{u})) := by
          rcases eq_or_ne x 0 with rfl | hx0
          · simp
          · right
            rcases eq_or_ne (shortCNFBase β') 0 with hb0 | hbne
            · exact Or.inl hb0
            · right
              intro e₁ he₁ e₂ he₂
              rw [cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ hx0,
                Finset.mem_singleton] at he₂
              subst he₂
              rcases cnfSeparated_opow_right_iff.mp (cnfSeparated_shortCNF β') with hb0 | hb
              · exact (hbne hb0).elim
              · rw [hexp_β'] at hb
                exact (ordPred_lt hγ0 hlim).le.trans (hb e₁ he₁)
        rw [ksFundSeq_of_succ_shortCNFExp hβ0 hβ hγ0 hlim,
          ksFundSeq_of_succ_shortCNFExp hβ'0 hβ'_eps hγ0' hlim', hexp_β',
          cnfSeparated_iff_add_eq_nadd.mp hsep1, cnfSeparated_iff_add_eq_nadd.mp hsep2,
          nadd_right_comm, ← hbase_nadd, nadd_right_comm]

/-- One-step natural-sum inequality for fundamental sequences: for $0 < \beta < \varepsilon_0$,
$\alpha < \varepsilon_0$, and every $x \in \mathbb{N}$,
$\{\beta\}(x) \oplus \alpha \le \{\beta \oplus \alpha\}(x)$. -/
theorem ksFundSeq_nadd_le_ksFundSeq {β α : Ordinal.{u}}
    (hβ : β < epsilon.{u} 0) (hα : α < epsilon.{u} 0) (hβ0 : 0 < β) (x : ℕ) :
    nadd (ksFundSeq β x) α ≤ ksFundSeq (nadd β α) x := by
  classical
  obtain ⟨α', β', hα', hβ', hsep, hnadd_eq, hβ'_pos, hstep_eq⟩ := exists_split_nadd hα hβ
  rw [hnadd_eq, hstep_eq x]
  have hβ'0 : 0 < β' := hβ'_pos hβ0
  rcases eq_or_lt_of_le (zero_le (a := α')) with rfl | hα'0
  · simp
  · rw [ksFundSeq_of_cnfSeparated hβ' hα' hsep hα'0 x]
    set γ := shortCNFExp β'
    have hγ_lt : γ < β' := shortCNFExp_lt_of_lt_epsilon0 hβ'0 hβ'
    have hγ_eps : γ < epsilon.{u} 0 := hγ_lt.trans hβ'
    have hrem_lt : ksFundSeq (ω ^ γ) x < ω ^ γ :=
      ksFundSeq_lt (opow_pos _ omega0_pos) (omega0_opow_lt_epsilon0 hγ_eps) x
    have hks_β' : ksFundSeq β' x = shortCNFBase β' + ksFundSeq (ω ^ γ) x := by
      conv_lhs => rw [shortCNF_eq hβ'0]
      exact ksFundSeq_of_cnfSeparated ((shortCNFBase_lt hβ'0).trans hβ')
        (omega0_opow_lt_epsilon0 hγ_eps) (cnfSeparated_shortCNF β') (opow_pos _ omega0_pos) x
    have hsep_rem : CNFSeparated (shortCNFBase β') (ksFundSeq (ω ^ γ) x) := by
      rcases eq_or_ne (ksFundSeq (ω ^ γ) x) 0 with hr0 | hrne
      · rw [hr0]; exact cnfSeparated_zero_right _
      · rcases cnfSeparated_opow_right_iff.mp (cnfSeparated_shortCNF β') with hb0 | hb
        · rw [hb0]; exact cnfSeparated_zero_left _
        · right; right
          intro e₁ he₁ e₂ he₂
          have he₂_lt : e₂ < γ := mem_support_cnfCoeff_lt_of_lt_opow hrem_lt he₂
          exact he₂_lt.le.trans (hb e₁ he₁)
    let fhi : Ordinal.{u} →₀ ℕ :=
      Finsupp.onFinset (cnfCoeff α').support (fun e ↦ if e = γ then cnfCoeff α' e else 0)
        fun e he ↦ by
          by_cases h : e = γ
          · subst h; rw [Finsupp.mem_support_iff]; simp only [↓reduceIte, ne_eq] at he; exact he
          · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false] at he
    let flo : Ordinal.{u} →₀ ℕ :=
      Finsupp.onFinset (cnfCoeff α').support (fun e ↦ if e = γ then 0 else cnfCoeff α' e)
        fun e he ↦ by
          by_cases h : e = γ
          · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false] at he
          · rw [Finsupp.mem_support_iff]; simp only [h, ↓reduceIte, ne_eq] at he; exact he
    have hfα' : cnfCoeff α' = fhi + flo := by
      ext e
      simp only [fhi, flo, add_apply, Finsupp.onFinset_apply]
      split_ifs <;> omega
    have hα'_le_γ : ∀ e ∈ (cnfCoeff α').support, e ≤ γ := by
      intro e he
      rcases cnfSeparated_opow_right_iff.mp (cnfSeparated_shortCNF β') with hb0 | hb
      · rw [shortCNF_eq hβ'0, hb0, zero_add] at hsep
        rcases hsep with hα0' | hpow0 | hsep'
        · exact (hα'0.ne' hα0').elim
        · exact ((opow_pos γ omega0_pos).ne' hpow0).elim
        · have h1 : (ω ^ γ : Ordinal.{u}) = ω ^ γ * (Nat.cast 1 : Ordinal.{u}) := by simp
          exact hsep' γ (by
            rw [h1, cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ Nat.one_ne_zero]
            exact Finset.mem_singleton_self γ) e he
      · rcases hsep with rfl | rfl | hsep'
        · exact (hα'0.ne' rfl).elim
        · exact (hβ'0.ne' rfl).elim
        · exact hsep' γ (shortCNFExp_mem_support hβ'0) e he
    have hflo_lt : cnfEval flo < ω ^ γ := by
      refine cnfEval_lt_opow fun e he ↦ ?_
      rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply] at he
      have hne : e ≠ γ := by intro h; simp [h] at he
      have hmem : e ∈ (cnfCoeff α').support := by
        rw [Finsupp.mem_support_iff]; simp only [hne, ↓reduceIte] at he; exact he
      exact lt_of_le_of_ne (hα'_le_γ e hmem) hne
    have hhi_eq : cnfEval fhi = ω ^ γ * (Nat.cast (cnfCoeff α' γ) : Ordinal.{u}) := by
      have hfhi_single : fhi = Finsupp.single γ (cnfCoeff α' γ) := by
        ext e
        simp only [fhi, Finsupp.onFinset_apply]
        by_cases h : e = γ
        · subst h; simp
        · simp [h, Finsupp.single_eq_of_ne h]
      rw [hfhi_single, cnfEval_single]
    have hsep_hi_lo : CNFSeparated (cnfEval fhi) (cnfEval flo) := by
      rcases eq_or_ne (cnfEval flo) 0 with h0 | hne
      · rw [h0]; exact cnfSeparated_zero_right _
      · rcases eq_or_ne (cnfCoeff α' γ) 0 with hc0 | hcne
        · right; left
          rw [hhi_eq, hc0, Nat.cast_zero, mul_zero]
        · right; right
          intro e₁ he₁ e₂ he₂
          rw [hhi_eq, cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ hcne,
            Finset.mem_singleton] at he₁
          subst he₁
          exact (mem_support_cnfCoeff_lt_of_lt_opow hflo_lt he₂).le
    have hα'_split : α' = cnfEval fhi + cnfEval flo := by
      conv_lhs => rw [← cnfEval_cnfCoeff α', hfα']
      refine cnfEval_add fun e₁ he₁ e₂ he₂ ↦ ?_
      rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply] at he₁ he₂
      have h1 : e₁ = γ := by by_contra h; simp [h] at he₁
      have h2 : e₂ ≠ γ := by intro h; simp [h] at he₂
      have hmem2 : e₂ ∈ (cnfCoeff α').support := by
        rw [Finsupp.mem_support_iff]; simp only [h2, ↓reduceIte] at he₂; exact he₂
      exact h1 ▸ hα'_le_γ e₂ hmem2
    have hsep_base_hi : CNFSeparated (shortCNFBase β') (cnfEval fhi) := by
      rcases eq_or_ne (cnfCoeff α' γ) 0 with hc0 | hcne
      · rw [hhi_eq, hc0, Nat.cast_zero, mul_zero]; exact cnfSeparated_zero_right _
      · rcases cnfSeparated_opow_right_iff.mp (cnfSeparated_shortCNF β') with hb0 | hb
        · rw [hb0]; exact cnfSeparated_zero_left _
        · right; right
          intro e₁ he₁ e₂ he₂
          rw [hhi_eq, cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ hcne,
            Finset.mem_singleton] at he₂
          subst he₂
          exact hb e₁ he₁
    have hrem_nadd_lt : nadd (ksFundSeq (ω ^ γ) x) (cnfEval flo) < ω ^ γ :=
      nadd_lt_omega0_opow hrem_lt hflo_lt
    have hsep_base_rem :
        CNFSeparated (shortCNFBase β' + cnfEval fhi)
          (nadd (ksFundSeq (ω ^ γ) x) (cnfEval flo)) := by
      rcases eq_or_ne (nadd (ksFundSeq (ω ^ γ) x) (cnfEval flo)) 0 with h0 | hne
      · rw [h0]; exact cnfSeparated_zero_right _
      · rcases eq_or_ne (shortCNFBase β' + cnfEval fhi) 0 with hb0 | hbne
        · rw [hb0]; exact cnfSeparated_zero_left _
        · right; right
          intro e₁ he₁ e₂ he₂
          have he₂_lt : e₂ < γ := mem_support_cnfCoeff_lt_of_lt_opow hrem_nadd_lt he₂
          rw [cnfSeparated_iff_add_eq_nadd.mp hsep_base_hi, cnfCoeff_nadd] at he₁
          rcases Finset.mem_union.mp (Finsupp.support_add he₁) with h1 | h2
          · rcases cnfSeparated_opow_right_iff.mp (cnfSeparated_shortCNF β') with hb0' | hb
            · rw [hb0', cnfCoeff_zero, Finsupp.support_zero] at h1
              exact (Finset.notMem_empty _ h1).elim
            · exact he₂_lt.le.trans (hb e₁ h1)
          · have hcne : cnfCoeff α' γ ≠ 0 := by
              intro hc0
              rw [hhi_eq, hc0, Nat.cast_zero, mul_zero, cnfCoeff_zero, Finsupp.support_zero] at h2
              exact Finset.notMem_empty _ h2
            rw [hhi_eq, cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ hcne,
              Finset.mem_singleton] at h2
            subst h2
            exact he₂_lt.le
    have hcomm_hi : cnfEval fhi + ω ^ γ = ω ^ γ + cnfEval fhi := by
      rw [hhi_eq, ← mul_add_one, ← Nat.cast_succ, Nat.succ_eq_add_one, add_comm (cnfCoeff α' γ) 1,
        Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    have hβ'_hi_eq : shortCNFBase β' + cnfEval fhi + ω ^ γ = β' + cnfEval fhi := by
      have hsc : shortCNFBase β' + ω ^ γ = β' := (shortCNF_eq hβ'0).symm
      rw [add_assoc (shortCNFBase β'), hcomm_hi, ← add_assoc (shortCNFBase β'), hsc]
    have hlhs_eq : nadd (ksFundSeq β' x) α' =
        shortCNFBase β' + cnfEval fhi + nadd (ksFundSeq (ω ^ γ) x) (cnfEval flo) := by
      rw [hks_β', hα'_split, cnfSeparated_iff_add_eq_nadd.mp hsep_rem,
        cnfSeparated_iff_add_eq_nadd.mp hsep_hi_lo,
        cnfSeparated_iff_add_eq_nadd.mp hsep_base_rem,
        cnfSeparated_iff_add_eq_nadd.mp hsep_base_hi]
      simp only [nadd_assoc, nadd_left_comm]
    rw [hlhs_eq]
    rcases eq_or_ne (cnfEval flo) 0 with hflo0 | hflone
    · rw [hflo0, nadd_zero]
      have hα'_eq_hi : α' = ω ^ γ * (Nat.cast (cnfCoeff α' γ) : Ordinal.{u}) := by
        conv_lhs => rw [hα'_split]
        rw [hflo0, add_zero, hhi_eq]
      have hc_pos : 1 ≤ cnfCoeff α' γ := by
        by_contra! h0
        have hc0 : cnfCoeff α' γ = 0 := by omega
        rw [hα'_eq_hi, hc0, Nat.cast_zero, mul_zero] at hα'0
        exact (lt_irrefl _ hα'0).elim
      have hc_split : (Nat.cast (cnfCoeff α' γ) : Ordinal.{u}) =
          (Nat.cast (cnfCoeff α' γ - 1) : Ordinal.{u}) + 1 := by
        have hnat : cnfCoeff α' γ = (cnfCoeff α' γ - 1) + 1 := (Nat.sub_add_cancel hc_pos).symm
        conv_lhs => rw [hnat]
        rw [Nat.cast_add, Nat.cast_one]
      have hks_α'_exact : ksFundSeq α' x =
          ω ^ γ * (Nat.cast (cnfCoeff α' γ - 1) : Ordinal.{u}) + ksFundSeq (ω ^ γ) x := by
        rcases eq_or_lt_of_le hc_pos with hc1 | hcgt
        · rw [← hc1, Nat.sub_self, Nat.cast_zero, mul_zero, zero_add]
          conv_lhs => rw [hα'_eq_hi, ← hc1, Nat.cast_one, mul_one]
        · have hsub_ne : cnfCoeff α' γ - 1 ≠ 0 := by omega
          have hsep_c :
              CNFSeparated (ω ^ γ * (Nat.cast (cnfCoeff α' γ - 1) : Ordinal.{u})) (ω ^ γ) := by
            rw [cnfSeparated_opow_right_iff]
            right; intro e he
            rw [cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ hsub_ne,
              Finset.mem_singleton] at he
            exact he.ge
          have hα'_decomp : α' = ω ^ γ * (Nat.cast (cnfCoeff α' γ - 1) : Ordinal.{u}) + ω ^ γ := by
            conv_lhs => rw [hα'_eq_hi]
            rw [hc_split, mul_add_one]
          conv_lhs => rw [hα'_decomp]
          exact ksFundSeq_of_cnfSeparated
            ((le_self_add (a := ω ^ γ * (Nat.cast (cnfCoeff α' γ - 1) : Ordinal.{u}))
              (b := ω ^ γ)).trans_lt (hα'_decomp ▸ hα'))
            (omega0_opow_lt_epsilon0 hγ_eps) hsep_c (opow_pos _ omega0_pos) x
      rw [hks_α'_exact, hhi_eq, hc_split, mul_add_one, ← add_assoc, ← add_assoc]
      have hcomm2 :
          ω ^ γ * (Nat.cast (cnfCoeff α' γ - 1) : Ordinal.{u}) + ω ^ γ =
            ω ^ γ + ω ^ γ * (Nat.cast (cnfCoeff α' γ - 1) : Ordinal.{u}) := by
        rw [← mul_add_one, ← Nat.cast_succ, Nat.succ_eq_add_one,
          add_comm (cnfCoeff α' γ - 1) 1, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      have hsc : shortCNFBase β' + ω ^ γ = β' := (shortCNF_eq hβ'0).symm
      rw [add_assoc (shortCNFBase β'), hcomm2, ← add_assoc (shortCNFBase β'), hsc]
    · have hflo_pos : 0 < cnfEval flo := pos_iff_ne_zero.mpr hflone
      have hsep_hi_ks : CNFSeparated (cnfEval fhi) (ksFundSeq (ω ^ γ) x) := by
        rcases eq_or_ne (ksFundSeq (ω ^ γ) x) 0 with hr0 | hrne
        · rw [hr0]; exact cnfSeparated_zero_right _
        · rcases eq_or_ne (cnfCoeff α' γ) 0 with hc0 | hcne
          · rw [hhi_eq, hc0, Nat.cast_zero, mul_zero]; exact cnfSeparated_zero_left _
          · right; right
            intro e₁ he₁ e₂ he₂
            rw [hhi_eq, cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ hcne,
              Finset.mem_singleton] at he₁
            subst he₁
            exact (mem_support_cnfCoeff_lt_of_lt_opow hrem_lt he₂).le
      have hks_α' : ksFundSeq α' x = cnfEval fhi + ksFundSeq (cnfEval flo) x := by
        rw [hα'_split]
        exact ksFundSeq_of_cnfSeparated
          ((le_self_add (a := cnfEval fhi) (b := cnfEval flo)).trans_lt (hα'_split ▸ hα'))
          ((le_add_self (a := cnfEval flo) (b := cnfEval fhi)).trans_lt (hα'_split ▸ hα'))
          hsep_hi_lo hflo_pos x
      calc shortCNFBase β' + cnfEval fhi + nadd (ksFundSeq (ω ^ γ) x) (cnfEval flo)
          ≤ shortCNFBase β' + cnfEval fhi + ω ^ γ :=
            (isNormal_add_right _).monotone hrem_nadd_lt.le
        _ = β' + cnfEval fhi := hβ'_hi_eq
        _ ≤ β' + (cnfEval fhi + ksFundSeq (cnfEval flo) x) :=
            (isNormal_add_right _).monotone
              (le_self_add (a := cnfEval fhi) (b := ksFundSeq (cnfEval flo) x))
        _ = β' + ksFundSeq α' x := by rw [← hks_α']

/-- Bigorajska–Kotlarski recursive base-$\omega$ Cantor normal form pseudo-norm
$\mathrm{psn}(\alpha) = \max(\mathrm{psn}(\alpha_0), \dots, \mathrm{psn}(\alpha_s),
a_0, \dots, a_s)$ for $\alpha = \omega^{\alpha_s} \cdot a_s + \cdots + \omega^{\alpha_0} \cdot a_0$.
-/
noncomputable def ksPsn : Ordinal.{u} → ℕ :=
  WellFounded.fix wellFounded_lt fun α rec ↦ by
    classical
    exact if hα : 0 < α then
      (cnfCoeff α).support.sup fun e ↦
        if he : e < α then max (rec e he) (cnfCoeff α e) else cnfCoeff α e
    else 0

@[simp, grind =]
lemma ksPsn_zero : ksPsn (0 : Ordinal.{u}) = 0 := by
  rw [ksPsn, WellFounded.fix_eq]
  simp

private lemma mem_support_cnfCoeff_lt_of_lt_epsilon0 {α e : Ordinal.{u}}
    (hα : α < epsilon.{u} 0) (he : e ∈ (cnfCoeff α).support) : e < α := by
  by_contra! hle
  have hc : 1 ≤ cnfCoeff α e :=
    Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he))
  have h2 : ω ^ e ≤ α := by
    have hsingle : cnfEval (Finsupp.single e (cnfCoeff α e)) ≤ α := by
      by_contra! hgt
      obtain ⟨e₀, he₀, _⟩ := lt_iff_exists_cnfCoeff_lt.mp hgt
      by_cases heq : e₀ = e
      · subst heq; simp at he₀
      · simp [Finsupp.single_eq_of_ne heq] at he₀
    calc ω ^ e = ω ^ e * (Nat.cast 1 : Ordinal.{u}) := by simp
      _ ≤ ω ^ e * (Nat.cast (cnfCoeff α e) : Ordinal.{u}) := by gcongr
      _ = cnfEval (Finsupp.single e (cnfCoeff α e)) := (cnfEval_single _ _).symm
      _ ≤ α := hsingle
  have he_eps : e < epsilon.{u} 0 := (right_le_opow e one_lt_omega0).trans_lt (h2.trans_lt hα)
  exact he_eps.not_ge (epsilon_zero_le_of_omega0_opow_le.{u} (o := e) (h2.trans hle))

/-- Unfolding formula for `ksPsn` below $\varepsilon_0$. -/
lemma ksPsn_eq_sup {α : Ordinal.{u}} (hα : α < epsilon.{u} 0) :
    ksPsn α = (cnfCoeff α).support.sup fun e ↦ max (ksPsn e) (cnfCoeff α e) := by
  classical
  rcases eq_or_lt_of_le (zero_le (a := α)) with rfl | hα0
  · simp
  · rw [ksPsn, WellFounded.fix_eq]
    split_ifs
    refine Finset.sup_congr rfl fun e he ↦ ?_
    have he_lt : e < α := mem_support_cnfCoeff_lt_of_lt_epsilon0 hα he
    split_ifs
    rfl

/-- For every exponent $e$ in the Cantor normal form of $\alpha < \varepsilon_0$,
$\mathrm{psn}(e) \le \mathrm{psn}(\alpha)$. -/
lemma ksPsn_le_of_mem_support {α e : Ordinal.{u}}
    (hα : α < epsilon.{u} 0) (he : e ∈ (cnfCoeff α).support) :
    ksPsn e ≤ ksPsn α := by
  rw [ksPsn_eq_sup hα]
  exact (le_max_left _ _).trans
    (Finset.le_sup (f := fun x ↦ max (ksPsn x) (cnfCoeff α x)) he)

/-- Every Cantor normal form coefficient of $\alpha < \varepsilon_0$ is bounded by
$\mathrm{psn}(\alpha)$. -/
lemma cnfCoeff_le_ksPsn {α : Ordinal.{u}} (hα : α < epsilon.{u} 0) (e : Ordinal.{u}) :
    cnfCoeff α e ≤ ksPsn α := by
  by_cases he : e ∈ (cnfCoeff α).support
  · rw [ksPsn_eq_sup hα]
    exact (le_max_right _ _).trans
      (Finset.le_sup (f := fun x ↦ max (ksPsn x) (cnfCoeff α x)) he)
  · rw [Finsupp.notMem_support_iff.mp he]
    exact Nat.zero_le _

/-- Pseudo-norm of a natural number $n$ is $n$. -/
@[simp, grind =]
lemma ksPsn_natCast (n : ℕ) : ksPsn (Nat.cast n : Ordinal.{u}) = n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [ksPsn_eq_sup ((natCast_lt_omega0 n).trans (omega0_lt_epsilon 0)),
      cnfCoeff_natCast, Finsupp.support_single 0 hn0, Finset.sup_singleton, Finsupp.single_eq_same]
    simp

private lemma omega0_opow_mul_natCast_lt_epsilon0 {δ : Ordinal.{u}}
    (hδ : δ < epsilon.{u} 0) (k : ℕ) :
    ω ^ δ * (Nat.cast k : Ordinal.{u}) < epsilon.{u} 0 := by
  have h1 : ω ^ δ < epsilon.{u} 0 := omega0_opow_lt_epsilon0 hδ
  induction k with
  | zero => simp
  | succ m ihm =>
    rw [Nat.cast_succ, mul_add_one]
    exact add_lt_epsilon0 ihm h1

/-- Pseudo-norm of $\omega^\gamma \cdot c$ for $\gamma < \varepsilon_0$ and $c > 0$. -/
lemma ksPsn_omega0_opow_mul_natCast {γ : Ordinal.{u}} (hγ : γ < epsilon.{u} 0)
    {c : ℕ} (hc : 0 < c) :
    ksPsn (ω ^ γ * (Nat.cast c : Ordinal.{u})) = max (ksPsn γ) c := by
  rw [ksPsn_eq_sup (omega0_opow_mul_natCast_lt_epsilon0 hγ c),
    cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single γ hc.ne', Finset.sup_singleton,
    Finsupp.single_eq_same]

/-- Pseudo-norm of $\omega^\gamma$ for $\gamma < \varepsilon_0$. -/
lemma ksPsn_omega0_opow {γ : Ordinal.{u}} (hγ : γ < epsilon.{u} 0) :
    ksPsn (ω ^ γ) = max (ksPsn γ) 1 := by
  have h := ksPsn_omega0_opow_mul_natCast hγ Nat.one_pos
  simpa using h

/-- Pseudo-norm bounds for Hessenberg natural sums below $\varepsilon_0$. -/
theorem ksPsn_nadd {α β : Ordinal.{u}}
    (hα : α < epsilon.{u} 0) (hβ : β < epsilon.{u} 0) :
    max (ksPsn α) (ksPsn β) ≤ ksPsn (nadd α β) ∧ ksPsn (nadd α β) ≤ ksPsn α + ksPsn β := by
  have hnadd_eps : nadd α β < epsilon.{u} 0 := by
    rw [← omega0_opow_epsilon 0] at hα hβ ⊢
    exact nadd_lt_omega0_opow hα hβ
  have hleft : ksPsn α ≤ ksPsn (nadd α β) := by
    rw [ksPsn_eq_sup hα, ksPsn_eq_sup hnadd_eps]
    refine Finset.sup_le fun e he ↦ ?_
    have he' : e ∈ (cnfCoeff (nadd α β)).support := by
      rw [cnfCoeff_nadd, Finsupp.mem_support_iff, add_apply]
      have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he)
      omega
    have hcoeff : cnfCoeff α e ≤ cnfCoeff (nadd α β) e := by
      rw [cnfCoeff_nadd, add_apply]; omega
    exact (max_le_max_left _ hcoeff).trans
      (Finset.le_sup (f := fun x ↦ max (ksPsn x) (cnfCoeff (nadd α β) x)) he')
  have hright : ksPsn β ≤ ksPsn (nadd α β) := by
    rw [nadd_comm α β, ksPsn_eq_sup hβ, ksPsn_eq_sup (nadd_comm α β ▸ hnadd_eps)]
    refine Finset.sup_le fun e he ↦ ?_
    have he' : e ∈ (cnfCoeff (nadd β α)).support := by
      rw [cnfCoeff_nadd, Finsupp.mem_support_iff, add_apply]
      have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he)
      omega
    have hcoeff : cnfCoeff β e ≤ cnfCoeff (nadd β α) e := by
      rw [cnfCoeff_nadd, add_apply]; omega
    exact (max_le_max_left _ hcoeff).trans
      (Finset.le_sup (f := fun x ↦ max (ksPsn x) (cnfCoeff (nadd β α) x)) he')
  refine ⟨max_le hleft hright, ?_⟩
  rw [ksPsn_eq_sup hnadd_eps]
  refine Finset.sup_le fun e he ↦ max_le ?_ ?_
  · by_cases heα : e ∈ (cnfCoeff α).support
    · exact (ksPsn_le_of_mem_support hα heα).trans (Nat.le_add_right _ _)
    · by_cases heβ : e ∈ (cnfCoeff β).support
      · exact (ksPsn_le_of_mem_support hβ heβ).trans (Nat.le_add_left _ _)
      · have h0 : e ∉ (cnfCoeff (nadd α β)).support := by
          rw [cnfCoeff_nadd]
          intro hm
          rcases Finset.mem_union.mp (Finsupp.support_add hm) with h1 | h2
          · exact heα h1
          · exact heβ h2
        exact absurd he h0
  · rw [cnfCoeff_nadd, add_apply]
    exact Nat.add_le_add (cnfCoeff_le_ksPsn hα e) (cnfCoeff_le_ksPsn hβ e)

/-- Pseudo-norm of the short Cantor normal form components is bounded by $\mathrm{psn}(\alpha)$. -/
lemma ksPsn_shortCNF_le {α : Ordinal.{u}} (hα0 : 0 < α) (hα : α < epsilon.{u} 0) :
    ksPsn (shortCNFBase α) ≤ ksPsn α ∧ ksPsn (shortCNFExp α) ≤ ksPsn α := by
  have hsep := cnfSeparated_shortCNF α
  have heq := shortCNF_eq hα0
  have hbase_lt : shortCNFBase α < epsilon.{u} 0 := (shortCNFBase_lt hα0).trans hα
  have hexp_lt : shortCNFExp α < epsilon.{u} 0 := (shortCNFExp_lt_of_lt_epsilon0 hα0 hα).trans hα
  have hpow_lt : ω ^ shortCNFExp α < epsilon.{u} 0 := omega0_opow_lt_epsilon0 hexp_lt
  have hpsn_eq : ksPsn α = ksPsn (nadd (shortCNFBase α) (ω ^ shortCNFExp α)) := by
    rw [← cnfSeparated_iff_add_eq_nadd.mp hsep, ← heq]
  have hboth := (ksPsn_nadd hbase_lt hpow_lt).1
  rw [← hpsn_eq] at hboth
  refine ⟨(le_max_left _ _).trans hboth, ?_⟩
  rw [ksPsn_omega0_opow hexp_lt] at hboth
  exact (le_max_left _ _).trans ((le_max_right _ _).trans hboth)

/-- Bigorajska–Kotlarski lower bound (2006, Lemma 2.1): if $\alpha < \beta < \varepsilon_0$ and
$\mathrm{psn}(\alpha) < x$, then $\alpha \le \{\beta\}(x)$, with equality if and only if
$\beta = \alpha + 1$. -/
theorem le_ksFundSeq_of_ksPsn_lt {α β : Ordinal.{u}}
    (hαβ : α < β) (hβ : β < epsilon.{u} 0) {x : ℕ} (hx : ksPsn α < x) :
    α ≤ ksFundSeq β x ∧ (α = ksFundSeq β x ↔ β = α + 1) := by
  classical
  induction β using WellFoundedLT.induction generalizing α with
  | ind β ih =>
    have hβ0 : 0 < β := (zero_le (a := α)).trans_lt hαβ
    have hα_eps : α < epsilon.{u} 0 := hαβ.trans hβ
    set β₀ := shortCNFBase β
    set γ₀ := shortCNFExp β
    have hβ_short : β = β₀ + ω ^ γ₀ := shortCNF_eq hβ0
    have hsep_β : CNFSeparated β₀ (ω ^ γ₀) := cnfSeparated_shortCNF β
    have hγ₀_lt : γ₀ < β := shortCNFExp_lt_of_lt_epsilon0 hβ0 hβ
    have hγ₀_eps : γ₀ < epsilon.{u} 0 := hγ₀_lt.trans hβ
    by_cases hγ0 : γ₀ = 0
    · have hβ_succ : β = β₀ + 1 := by rw [hβ_short, hγ0, opow_zero]
      have hks : ksFundSeq β x = β₀ := ksFundSeq_of_shortCNFExp_eq_zero hβ0 hβ hγ0 x
      rw [hks]
      have hle : α ≤ β₀ := by
        rw [hβ_succ, ← Order.succ_eq_add_one] at hαβ
        exact Order.lt_succ_iff.mp hαβ
      refine ⟨hle, ?_⟩
      constructor
      · rintro rfl; exact hβ_succ
      · intro h
        rw [hβ_succ] at h
        exact Order.succ_injective (by simpa [Order.succ_eq_add_one] using h.symm)
    · have hne_succ : β ≠ α + 1 := by
        intro h
        have hβ₀_le : β₀ ≤ α := by
          have hlt1 : β₀ < α + 1 := by
            rw [← h, hβ_short]
            exact lt_add_of_pos_right β₀ (opow_pos _ omega0_pos)
          exact Order.lt_add_one_iff.mp hlt1
        obtain ⟨d, rfl⟩ := exists_add_of_le hβ₀_le
        rw [hβ_short, add_assoc, add_right_inj] at h
        have hlim := isSuccLimit_opow_left isSuccLimit_omega0 hγ0
        rw [h, ← Order.succ_eq_add_one] at hlim
        exact Order.not_isSuccLimit_succ (a := d) hlim
      suffices hlt : α < ksFundSeq β x by
        exact ⟨hlt.le, ⟨fun heq ↦ (hlt.ne heq).elim, fun h ↦ (hne_succ h).elim⟩⟩
      rcases lt_or_ge α β₀ with hlt_β₀ | hge_β₀
      · have hβ₀_le : β₀ ≤ ksFundSeq β x := by
          by_cases hlim : Order.IsSuccLimit γ₀
          · rw [ksFundSeq_of_isSuccLimit_shortCNFExp hβ0 hβ hlim]; exact le_self_add
          · rw [ksFundSeq_of_succ_shortCNFExp hβ0 hβ hγ0 hlim]; exact le_self_add
        exact hlt_β₀.trans_le hβ₀_le
      · obtain ⟨α', hα_eq⟩ := exists_add_of_le hge_β₀
        have hα'_lt : α' < ω ^ γ₀ := by
          rw [hα_eq, hβ_short] at hαβ
          exact (isNormal_add_right β₀).strictMono.lt_iff_lt.mp hαβ
        have hα'_eps : α' < epsilon.{u} 0 := hα'_lt.trans (omega0_opow_lt_epsilon0 hγ₀_eps)
        have hsep_α : CNFSeparated β₀ α' := by
          rcases eq_or_ne α' 0 with rfl | hα'0
          · exact cnfSeparated_zero_right β₀
          · rcases cnfSeparated_opow_right_iff.mp hsep_β with hb0 | hb
            · rw [hb0]; exact cnfSeparated_zero_left α'
            · right; right
              intro e₁ he₁ e₂ he₂
              exact (mem_support_cnfCoeff_lt_of_lt_opow hα'_lt he₂).le.trans (hb e₁ he₁)
        have hpsn_α' : ksPsn α' < x := by
          have heq_nadd : α = nadd β₀ α' := by
            rw [hα_eq, cnfSeparated_iff_add_eq_nadd.mp hsep_α]
          have hle := (le_max_right (ksPsn β₀) (ksPsn α')).trans
            (heq_nadd ▸ (ksPsn_nadd ((shortCNFBase_lt hβ0).trans hβ) hα'_eps).1)
          exact hle.trans_lt hx
        by_cases hlim : Order.IsSuccLimit γ₀
        · rw [ksFundSeq_of_isSuccLimit_shortCNFExp hβ0 hβ hlim, hα_eq]
          refine (isNormal_add_right β₀).strictMono ?_
          rcases eq_or_ne α' 0 with rfl | hα'0
          · exact opow_pos _ omega0_pos
          · set e_top := (cnfCoeff α').support.max' (by
              rw [← Finset.ne_empty_iff_nonempty, ne_eq, Finsupp.support_eq_empty,
                cnfCoeff_eq_zero_iff]
              exact hα'0)
            have he_top_mem : e_top ∈ (cnfCoeff α').support := Finset.max'_mem _ _
            have he_top_lt : e_top < γ₀ := mem_support_cnfCoeff_lt_of_lt_opow hα'_lt he_top_mem
            have hpsn_etop : ksPsn e_top < x :=
              (ksPsn_le_of_mem_support hα'_eps he_top_mem).trans_lt hpsn_α'
            have he_lt_ks : e_top < ksFundSeq γ₀ x := by
              obtain ⟨hle, hiff⟩ := ih γ₀ hγ₀_lt he_top_lt hγ₀_eps hpsn_etop
              refine lt_of_le_of_ne hle fun heq ↦ ?_
              have hγ_succ := hiff.mp heq
              rw [hγ_succ, ← Order.succ_eq_add_one] at hlim
              exact Order.not_isSuccLimit_succ (a := e_top) hlim
            have hα'_bound : α' < ω ^ (e_top + 1) := by
              rw [lt_omega0_opow_iff_forall_mem_support_cnfCoeff_lt]
              intro e he
              have hle : e ≤ e_top := Finset.le_max' _ e he
              rw [← Order.succ_eq_add_one]
              exact Order.lt_succ_of_le hle
            calc α' < ω ^ (e_top + 1) := hα'_bound
              _ ≤ ω ^ ksFundSeq γ₀ x :=
                (isNormal_opow one_lt_omega0).monotone (Order.add_one_le_iff.mpr he_lt_ks)
        · rw [ksFundSeq_of_succ_shortCNFExp hβ0 hβ hγ0 hlim, hα_eq]
          refine (isNormal_add_right β₀).strictMono ?_
          set δ := ordPred γ₀
          have hγ_eq : γ₀ = δ + 1 := (ordPred_add_one_of_succ hγ0 hlim).symm
          have hc_lt : cnfCoeff α' δ < x :=
            (cnfCoeff_le_ksPsn hα'_eps δ).trans_lt hpsn_α'
          have hα'_bound : α' < ω ^ δ * (Nat.cast x : Ordinal.{u}) := by
            rw [← cnfEval_cnfCoeff α', ← cnfEval_single δ x]
            refine cnfEval_lt_of_coeff_lt (by rw [Finsupp.single_eq_same]; exact hc_lt)
              fun e he ↦ ?_
            by_cases hmem : e ∈ (cnfCoeff α').support
            · have hlt_γ : e < δ + 1 :=
                hγ_eq ▸ mem_support_cnfCoeff_lt_of_lt_opow hα'_lt hmem
              rw [← Order.succ_eq_add_one] at hlt_γ
              exact (not_lt_of_ge (Order.lt_succ_iff.mp hlt_γ) he).elim
            · rw [Finsupp.notMem_support_iff.mp hmem, Finsupp.single_eq_of_ne (ne_of_gt he)]
          exact hα'_bound

private lemma ksPsn_pos {α : Ordinal.{u}} (hα0 : 0 < α) (hα : α < epsilon.{u} 0) :
    1 ≤ ksPsn α := by
  have hmem := shortCNFExp_mem_support hα0
  have hc : 1 ≤ cnfCoeff α (shortCNFExp α) :=
    Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem))
  exact hc.trans (cnfCoeff_le_ksPsn hα _)

private lemma cnfSeparated_omega0_opow_mul_natCast_iff {β δ : Ordinal.{u}}
    {k : ℕ} (hk : k ≠ 0) :
    CNFSeparated β (ω ^ δ * (Nat.cast k : Ordinal.{u})) ↔
      β = 0 ∨ ∀ e ∈ (cnfCoeff β).support, δ ≤ e := by
  have hsupp : (cnfCoeff (ω ^ δ * (Nat.cast k : Ordinal.{u}))).support = {δ} := by
    rw [cnfCoeff_omega0_opow_mul_natCast]
    exact Finsupp.support_single δ hk
  simp [cnfSeparated_def, hk]

private lemma mem_support_cnfCoeff_of_shortCNFBase {γ e : Ordinal.{u}}
    (he : e ∈ (cnfCoeff (shortCNFBase γ)).support) :
    e ∈ (cnfCoeff γ).support := by
  rw [cnfCoeff_shortCNFBase, Finsupp.mem_support_iff, cnfDecAt_apply] at he
  rw [Finsupp.mem_support_iff]
  split_ifs at he <;> omega

private lemma ksPsn_nadd_of_disjoint {α μ : Ordinal.{u}}
    (hα : α < epsilon.{u} 0) (hμ : μ < epsilon.{u} 0)
    (hdisj : Disjoint (cnfCoeff α).support (cnfCoeff μ).support) :
    ksPsn (nadd α μ) = max (ksPsn α) (ksPsn μ) := by
  classical
  have hnadd_eps : nadd α μ < epsilon.{u} 0 := by
    rw [← omega0_opow_epsilon 0] at hα hμ ⊢
    exact nadd_lt_omega0_opow hα hμ
  apply le_antisymm
  · rw [ksPsn_eq_sup hnadd_eps]
    refine Finset.sup_le fun e he ↦ ?_
    rw [cnfCoeff_nadd] at he
    rcases Finset.mem_union.mp (Finsupp.support_add he) with heα | heμ
    · have hμ0 : cnfCoeff μ e = 0 :=
        Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj heα)
      have hcoeff : cnfCoeff (nadd α μ) e = cnfCoeff α e := by
        rw [cnfCoeff_nadd, add_apply, hμ0, add_zero]
      rw [hcoeff]
      exact (max_le (ksPsn_le_of_mem_support hα heα) (cnfCoeff_le_ksPsn hα e)).trans
        (le_max_left (ksPsn α) (ksPsn μ))
    · have hα0 : cnfCoeff α e = 0 :=
        Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj heμ)
      have hcoeff : cnfCoeff (nadd α μ) e = cnfCoeff μ e := by
        rw [cnfCoeff_nadd, add_apply, hα0, zero_add]
      rw [hcoeff]
      exact (max_le (ksPsn_le_of_mem_support hμ heμ) (cnfCoeff_le_ksPsn hμ e)).trans
        (le_max_right (ksPsn α) (ksPsn μ))
  · exact (ksPsn_nadd hα hμ).1

private lemma ksPsn_add_one_bounds {δ : Ordinal.{u}} (hδ : δ < epsilon.{u} 0) :
    ksPsn δ ≤ ksPsn (δ + 1) ∧ ksPsn (δ + 1) ≤ ksPsn δ + 1 := by
  have h1_eps : (1 : Ordinal.{u}) < epsilon.{u} 0 := one_lt_omega0.trans (omega0_lt_epsilon 0)
  have hpsn1 : ksPsn (1 : Ordinal.{u}) = 1 := by
    have h1 : (1 : Ordinal.{u}) = (Nat.cast 1 : Ordinal.{u}) := by simp
    rw [h1, ksPsn_natCast]
  rw [← nadd_one]
  have hb := ksPsn_nadd hδ h1_eps
  rw [hpsn1] at hb
  exact ⟨(le_max_left _ _).trans hb.1, hb.2⟩

/-- Upper one-step pseudo-norm bound:
$\mathrm{psn}(\{\alpha\}(x)) \le \max(\mathrm{psn}(\alpha), x)$
for all $\alpha < \varepsilon_0$ and $x \in \mathbb{N}$. -/
theorem ksPsn_ksFundSeq_le {α : Ordinal.{u}} (hα : α < epsilon.{u} 0) (x : ℕ) :
    ksPsn (ksFundSeq α x) ≤ max (ksPsn α) x := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    rcases eq_or_lt_of_le (zero_le (a := α)) with rfl | hα0
    · simp
    · set β := shortCNFBase α
      set γ := shortCNFExp α
      have hγ_lt : γ < α := shortCNFExp_lt_of_lt_epsilon0 hα0 hα
      have hγ_eps : γ < epsilon.{u} 0 := hγ_lt.trans hα
      have hβ_eps : β < epsilon.{u} 0 := (shortCNFBase_lt hα0).trans hα
      obtain ⟨hβ_psn, hγ_psn⟩ := ksPsn_shortCNF_le hα0 hα
      by_cases hγ0 : γ = 0
      · rw [ksFundSeq_of_shortCNFExp_eq_zero hα0 hα hγ0]
        exact hβ_psn.trans (le_max_left _ _)
      · by_cases hlim : Order.IsSuccLimit γ
        · rw [ksFundSeq_of_isSuccLimit_shortCNFExp hα0 hα hlim]
          set γ' := ksFundSeq γ x
          have hγ'_lt : γ' < γ := ksFundSeq_lt hlim.pos hγ_eps x
          have hγ'_eps : γ' < epsilon.{u} 0 := hγ'_lt.trans hγ_eps
          have hsep : CNFSeparated β (ω ^ γ') := by
            rw [cnfSeparated_opow_right_iff]
            rcases cnfSeparated_opow_right_iff.mp (cnfSeparated_shortCNF α) with hb0 | hb
            · exact Or.inl hb0
            · exact Or.inr fun e he ↦ hγ'_lt.le.trans (hb e he)
          have hdisj : Disjoint (cnfCoeff β).support (cnfCoeff (ω ^ γ')).support := by
            rw [Finset.disjoint_left]
            intro e heβ hepow
            have h1 : (ω ^ γ' : Ordinal.{u}) = ω ^ γ' * (Nat.cast 1 : Ordinal.{u}) := by simp
            rw [h1, cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ Nat.one_ne_zero,
              Finset.mem_singleton] at hepow
            subst hepow
            have hle_γ :=
              shortCNFExp_le_of_mem_support (mem_support_cnfCoeff_of_shortCNFBase heβ)
            exact not_lt_of_ge hle_γ hγ'_lt
          rw [cnfSeparated_iff_add_eq_nadd.mp hsep,
            ksPsn_nadd_of_disjoint hβ_eps (omega0_opow_lt_epsilon0 hγ'_eps) hdisj,
            ksPsn_omega0_opow hγ'_eps]
          have hγ'_psn : ksPsn γ' ≤ max (ksPsn α) x :=
            (ih γ hγ_lt hγ_eps).trans (max_le_max_right x hγ_psn)
          have h1_le : 1 ≤ max (ksPsn α) x := (ksPsn_pos hα0 hα).trans (le_max_left _ _)
          exact max_le (hβ_psn.trans (le_max_left _ _)) (max_le hγ'_psn h1_le)
        · rw [ksFundSeq_of_succ_shortCNFExp hα0 hα hγ0 hlim]
          rcases eq_or_ne x 0 with rfl | hx0
          · simp only [Nat.cast_zero, mul_zero, add_zero]
            exact hβ_psn.trans (le_max_left _ _)
          · set δ := ordPred γ
            have hδ_lt : δ < γ := ordPred_lt hγ0 hlim
            have hδ_eps : δ < epsilon.{u} 0 := hδ_lt.trans hγ_eps
            have hδ_psn : ksPsn δ ≤ ksPsn γ := by
              have hγ_eq : γ = δ + 1 := (ordPred_add_one_of_succ hγ0 hlim).symm
              rw [hγ_eq]
              exact (ksPsn_add_one_bounds hδ_eps).1
            set μ := ω ^ δ * (Nat.cast x : Ordinal.{u})
            have hsep : CNFSeparated β μ := by
              rw [cnfSeparated_omega0_opow_mul_natCast_iff hx0]
              rcases cnfSeparated_opow_right_iff.mp (cnfSeparated_shortCNF α) with hb0 | hb
              · exact Or.inl hb0
              · exact Or.inr fun e he ↦ hδ_lt.le.trans (hb e he)
            have hdisj : Disjoint (cnfCoeff β).support (cnfCoeff μ).support := by
              rw [Finset.disjoint_left]
              intro e heβ heμ
              rw [cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ hx0,
                Finset.mem_singleton] at heμ
              subst heμ
              have hle_γ := shortCNFExp_le_of_mem_support (mem_support_cnfCoeff_of_shortCNFBase heβ)
              exact not_lt_of_ge hle_γ hδ_lt
            rw [cnfSeparated_iff_add_eq_nadd.mp hsep,
              ksPsn_nadd_of_disjoint hβ_eps (omega0_opow_mul_natCast_lt_epsilon0 hδ_eps x) hdisj,
              ksPsn_omega0_opow_mul_natCast hδ_eps (Nat.pos_of_ne_zero hx0)]
            exact max_le (hβ_psn.trans (le_max_left _ _))
              (max_le ((hδ_psn.trans hγ_psn).trans (le_max_left _ _)) (le_max_right _ _))

/-- Lower one-step pseudo-norm bound (repaired for $x \ge 1$): for $\alpha < \varepsilon_0$ and
$x \ge 1$, $\mathrm{psn}(\alpha) - 1 \le \mathrm{psn}(\{\alpha\}(x))$. -/
theorem ksPsn_sub_one_le_ksPsn_ksFundSeq {α : Ordinal.{u}}
    (hα : α < epsilon.{u} 0) {x : ℕ} (hx : 1 ≤ x) :
    ksPsn α - 1 ≤ ksPsn (ksFundSeq α x) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    rcases eq_or_lt_of_le (zero_le (a := α)) with rfl | hα0
    · simp
    · set β := shortCNFBase α
      set γ := shortCNFExp α
      have hγ_lt : γ < α := shortCNFExp_lt_of_lt_epsilon0 hα0 hα
      have hγ_eps : γ < epsilon.{u} 0 := hγ_lt.trans hα
      have hβ_eps : β < epsilon.{u} 0 := (shortCNFBase_lt hα0).trans hα
      have hpsn_α_le : ksPsn α ≤ max (ksPsn β + 1) (ksPsn γ) := by
        rw [ksPsn_eq_sup hα]
        refine Finset.sup_le fun e he ↦ ?_
        by_cases heγ : e = γ
        · have hc_eq : cnfCoeff α e = cnfCoeff β e + 1 := by
            have h1 : (ω ^ e : Ordinal.{u}) = ω ^ e * (Nat.cast 1 : Ordinal.{u}) := by simp
            have heq : β + ω ^ e = α := by
              have hsc : β + ω ^ γ = α := (shortCNF_eq hα0).symm
              rwa [← heγ] at hsc
            rw [cnfSeparated_iff_add_eq_nadd.mp (heγ ▸ cnfSeparated_shortCNF α), h1] at heq
            have hcoeff := congrArg cnfCoeff heq
            rw [cnfCoeff_nadd, cnfCoeff_omega0_opow_mul_natCast] at hcoeff
            have hval := DFunLike.congr_fun hcoeff e
            simp only [add_apply, Finsupp.single_eq_same] at hval
            exact hval.symm
          have hc_le : cnfCoeff β e + 1 ≤ ksPsn β + 1 :=
            Nat.add_le_add_right (cnfCoeff_le_ksPsn hβ_eps e) 1
          exact max_le (heγ ▸ le_max_right _ _) (hc_eq ▸ hc_le.trans (le_max_left _ _))
        · have heβ : e ∈ (cnfCoeff β).support := by
            dsimp only [β]
            rw [cnfCoeff_shortCNFBase, Finsupp.mem_support_iff, cnfDecAt_apply]
            have hne' : e ≠ shortCNFExp α := heγ
            simp only [hne', ↓reduceIte, ne_eq]
            exact Finsupp.mem_support_iff.mp he
          have hc_eq : cnfCoeff α e = cnfCoeff β e := by
            dsimp only [β]
            rw [cnfCoeff_shortCNFBase, cnfDecAt_apply]
            have hne' : e ≠ shortCNFExp α := heγ
            simp only [hne', ↓reduceIte]
          have h1 : ksPsn e ≤ ksPsn β + 1 :=
            (ksPsn_le_of_mem_support hβ_eps heβ).trans (Nat.le_succ _)
          have h2 : cnfCoeff α e ≤ ksPsn β + 1 :=
            hc_eq ▸ (cnfCoeff_le_ksPsn hβ_eps e).trans (Nat.le_succ _)
          exact (max_le h1 h2).trans (le_max_left _ _)
      have hsub_le : ksPsn α - 1 ≤ max (ksPsn β) (ksPsn γ) := by omega
      by_cases hγ0 : γ = 0
      · rw [ksFundSeq_of_shortCNFExp_eq_zero hα0 hα hγ0]
        rw [hγ0, ksPsn_zero] at hsub_le
        simpa using hsub_le
      · by_cases hlim : Order.IsSuccLimit γ
        · rw [ksFundSeq_of_isSuccLimit_shortCNFExp hα0 hα hlim]
          set γ' := ksFundSeq γ x
          have hγ'_lt : γ' < γ := ksFundSeq_lt hlim.pos hγ_eps x
          have hγ'_eps : γ' < epsilon.{u} 0 := hγ'_lt.trans hγ_eps
          have hsep : CNFSeparated β (ω ^ γ') := by
            rw [cnfSeparated_opow_right_iff]
            rcases cnfSeparated_opow_right_iff.mp (cnfSeparated_shortCNF α) with hb0 | hb
            · exact Or.inl hb0
            · exact Or.inr fun e he ↦ hγ'_lt.le.trans (hb e he)
          have hdisj : Disjoint (cnfCoeff β).support (cnfCoeff (ω ^ γ')).support := by
            rw [Finset.disjoint_left]
            intro e heβ hepow
            have h1 : (ω ^ γ' : Ordinal.{u}) = ω ^ γ' * (Nat.cast 1 : Ordinal.{u}) := by simp
            rw [h1, cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ Nat.one_ne_zero,
              Finset.mem_singleton] at hepow
            subst hepow
            have hle_γ := shortCNFExp_le_of_mem_support (mem_support_cnfCoeff_of_shortCNFBase heβ)
            exact not_lt_of_ge hle_γ hγ'_lt
          rw [cnfSeparated_iff_add_eq_nadd.mp hsep,
            ksPsn_nadd_of_disjoint hβ_eps (omega0_opow_lt_epsilon0 hγ'_eps) hdisj,
            ksPsn_omega0_opow hγ'_eps]
          have hγ_ih : ksPsn γ - 1 ≤ ksPsn γ' := ih γ hγ_lt hγ_eps
          have h1 : ksPsn γ ≤ max (ksPsn γ') 1 + 1 := by omega
          have h2 : max (ksPsn β) (ksPsn γ) ≤ max (ksPsn β) (max (ksPsn γ') 1) + 1 := by omega
          omega
        · rw [ksFundSeq_of_succ_shortCNFExp hα0 hα hγ0 hlim]
          have hx0 : x ≠ 0 := by omega
          set δ := ordPred γ
          have hδ_lt : δ < γ := ordPred_lt hγ0 hlim
          have hδ_eps : δ < epsilon.{u} 0 := hδ_lt.trans hγ_eps
          have hγ_sub : ksPsn γ - 1 ≤ ksPsn δ := by
            have hγ_eq : γ = δ + 1 := (ordPred_add_one_of_succ hγ0 hlim).symm
            rw [hγ_eq]
            have hb := (ksPsn_add_one_bounds hδ_eps).2
            omega
          set μ := ω ^ δ * (Nat.cast x : Ordinal.{u})
          have hsep : CNFSeparated β μ := by
            rw [cnfSeparated_omega0_opow_mul_natCast_iff hx0]
            rcases cnfSeparated_opow_right_iff.mp (cnfSeparated_shortCNF α) with hb0 | hb
            · exact Or.inl hb0
            · exact Or.inr fun e he ↦ hδ_lt.le.trans (hb e he)
          have hdisj : Disjoint (cnfCoeff β).support (cnfCoeff μ).support := by
            rw [Finset.disjoint_left]
            intro e heβ heμ
            rw [cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ hx0,
              Finset.mem_singleton] at heμ
            subst heμ
            have hle_γ := shortCNFExp_le_of_mem_support (mem_support_cnfCoeff_of_shortCNFBase heβ)
            exact not_lt_of_ge hle_γ hδ_lt
          rw [cnfSeparated_iff_add_eq_nadd.mp hsep,
            ksPsn_nadd_of_disjoint hβ_eps (omega0_opow_mul_natCast_lt_epsilon0 hδ_eps x) hdisj,
            ksPsn_omega0_opow_mul_natCast hδ_eps hx]
          have h1 : ksPsn γ ≤ max (ksPsn δ) x + 1 := by omega
          omega

/-- Sharpness witness at step index `x = 0`: for $\alpha = \omega^2$,
$\mathrm{psn}(\omega^2) - 1 = 1$ whereas $\mathrm{psn}(\{\omega^2\}(0)) = \mathrm{psn}(0) = 0$. -/
theorem ksPsn_ksFundSeq_omega0_sq_zero :
    ksPsn ((ω : Ordinal.{u}) ^ (2 : Ordinal.{u})) - 1 = 1 ∧
      ksPsn (ksFundSeq ((ω : Ordinal.{u}) ^ (2 : Ordinal.{u})) 0) = 0 := by
  have h2 : (2 : Ordinal.{u}) = (Nat.cast 2 : Ordinal.{u}) := by simp
  have h2_eps : (2 : Ordinal.{u}) < epsilon.{u} 0 := by
    rw [h2]; exact (natCast_lt_omega0 2).trans (omega0_lt_epsilon 0)
  have hpsn2 : ksPsn (2 : Ordinal.{u}) = 2 := by rw [h2, ksPsn_natCast]
  have hks0 : ksFundSeq ((ω : Ordinal.{u}) ^ (2 : Ordinal.{u})) 0 = 0 := by
    have h11 : (2 : Ordinal.{u}) = 1 + 1 := one_add_one_eq_two.symm
    have h1_eps : (1 : Ordinal.{u}) < epsilon.{u} 0 := one_lt_omega0.trans (omega0_lt_epsilon 0)
    rw [h11, ksFundSeq_opow_succ h1_eps 0, Nat.cast_zero, mul_zero]
  rw [ksPsn_omega0_opow h2_eps, hpsn2, hks0, ksPsn_zero]
  simp

/-- Ketonen–Solovay stepping relation $\beta \Rightarrow_x \alpha$: the reflexive-transitive closure
of the fundamental-sequence step $\xi \mapsto \{\xi\}(x)$. -/
inductive KSStep : Ordinal.{u} → ℕ → Ordinal.{u} → Prop where
  | refl (α : Ordinal.{u}) (x : ℕ) : KSStep α x α
  | step {β α : Ordinal.{u}} {x : ℕ} (h : KSStep (ksFundSeq β x) x α) : KSStep β x α

/-- Transitivity of `KSStep`. -/
theorem KSStep.trans {γ β α : Ordinal.{u}} {x : ℕ}
    (h1 : KSStep γ x β) (h2 : KSStep β x α) : KSStep γ x α := by
  induction h1 with
  | refl => exact h2
  | step _ ih => exact KSStep.step (ih h2)

/-- Every stepping chain below $\varepsilon_0$ is non-increasing:
$\beta \Rightarrow_x \alpha \implies \alpha \le \beta$. -/
theorem KSStep.le {β α : Ordinal.{u}} {x : ℕ}
    (hβ : β < epsilon.{u} 0) (h : KSStep β x α) : α ≤ β := by
  induction h with
  | refl => exact le_rfl
  | @step γ α' x' _ ih =>
    rcases eq_or_lt_of_le (zero_le (a := γ)) with rfl | hγ0
    · rw [ksFundSeq_zero] at ih
      exact ih (epsilon_pos 0)
    · have hlt := ksFundSeq_lt hγ0 hβ x'
      exact (ih (hlt.trans hβ)).trans hlt.le

/-- Stepping from a predecessor ordinal $\alpha + 1 < \varepsilon_0$ to $\alpha$. -/
lemma KSStep.add_one_right {α : Ordinal.{u}} (hα : α < epsilon.{u} 0) (x : ℕ) :
    KSStep (α + 1) x α := by
  refine KSStep.step ?_
  rw [ksFundSeq_add_one hα x]
  exact KSStep.refl α x

/-- Every ordinal below $\varepsilon_0$ steps down to `0` at every index `x`. -/
theorem KSStep.zero_right {β : Ordinal.{u}} (hβ : β < epsilon.{u} 0) (x : ℕ) :
    KSStep β x 0 := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    rcases eq_or_lt_of_le (zero_le (a := β)) with rfl | hβ0
    · exact KSStep.refl 0 x
    · have hlt := ksFundSeq_lt hβ0 hβ x
      exact KSStep.step (ih _ hlt (hlt.trans hβ))

/-- Kotlarski's pseudo-norm criterion (2019, Lemma 1.4.3): if $\alpha \le \beta < \varepsilon_0$ and
$\mathrm{psn}(\alpha) < x$, then $\beta \Rightarrow_x \alpha$. -/
theorem ksStep_of_le_of_ksPsn_lt {α β : Ordinal.{u}}
    (hαβ : α ≤ β) (hβ : β < epsilon.{u} 0) {x : ℕ} (hx : ksPsn α < x) :
    KSStep β x α := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · exact KSStep.refl α x
    · have hβ0 : 0 < β := (zero_le (a := α)).trans_lt hlt
      have hks_lt := ksFundSeq_lt hβ0 hβ x
      obtain ⟨hle, _⟩ := le_ksFundSeq_of_ksPsn_lt hlt hβ hx
      exact KSStep.step (ih (ksFundSeq β x) hks_lt hle (hks_lt.trans hβ))

private lemma cnfSeparated_ksFundSeq {lam γ : Ordinal.{u}}
    (hγ : γ < epsilon.{u} 0) (hsep : CNFSeparated lam γ) (x : ℕ) :
    CNFSeparated lam (ksFundSeq γ x) := by
  classical
  rcases eq_or_lt_of_le (zero_le (a := γ)) with rfl | hγ0
  · simp
  · rcases eq_or_ne (ksFundSeq γ x) 0 with h0 | hne
    · rw [h0]; exact cnfSeparated_zero_right lam
    · rcases hsep with rfl | rfl | hsep0
      · exact (hγ0.ne' rfl).elim
      · exact cnfSeparated_zero_left _
      · right; right
        intro e₁ he₁ e₂ he₂
        have he₂_mem_or : e₂ ∈ (cnfCoeff γ).support ∨ e₂ ≤ shortCNFExp γ := by
          by_cases hexp0 : shortCNFExp γ = 0
          · left
            rw [ksFundSeq_of_shortCNFExp_eq_zero hγ0 hγ hexp0] at he₂
            exact mem_support_cnfCoeff_of_shortCNFBase he₂
          · have hγ_lt : shortCNFExp γ < γ := shortCNFExp_lt_of_lt_epsilon0 hγ0 hγ
            have hγ_eps : shortCNFExp γ < epsilon.{u} 0 := hγ_lt.trans hγ
            by_cases hlim : Order.IsSuccLimit (shortCNFExp γ)
            · rw [ksFundSeq_of_isSuccLimit_shortCNFExp hγ0 hγ hlim] at he₂
              have hsep_b : CNFSeparated (shortCNFBase γ) (ω ^ ksFundSeq (shortCNFExp γ) x) := by
                rw [cnfSeparated_opow_right_iff]
                rcases cnfSeparated_opow_right_iff.mp (cnfSeparated_shortCNF γ) with hb0 | hb
                · exact Or.inl hb0
                · exact Or.inr fun e he ↦ (ksFundSeq_lt hlim.pos hγ_eps x).le.trans (hb e he)
              rw [cnfSeparated_iff_add_eq_nadd.mp hsep_b, cnfCoeff_nadd] at he₂
              rcases Finset.mem_union.mp (Finsupp.support_add he₂) with h1 | h2
              · exact Or.inl (mem_support_cnfCoeff_of_shortCNFBase h1)
              · right
                have h1 : (ω ^ ksFundSeq (shortCNFExp γ) x : Ordinal.{u}) =
                    ω ^ ksFundSeq (shortCNFExp γ) x * (Nat.cast 1 : Ordinal.{u}) := by simp
                rw [h1, cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ Nat.one_ne_zero,
                  Finset.mem_singleton] at h2
                subst h2
                exact (ksFundSeq_lt hlim.pos hγ_eps x).le
            · rw [ksFundSeq_of_succ_shortCNFExp hγ0 hγ hexp0 hlim] at he₂
              rcases eq_or_ne x 0 with rfl | hx0
              · simp only [Nat.cast_zero, mul_zero, add_zero] at he₂
                exact Or.inl (mem_support_cnfCoeff_of_shortCNFBase he₂)
              · have hsep_b : CNFSeparated (shortCNFBase γ)
                    (ω ^ ordPred (shortCNFExp γ) * (Nat.cast x : Ordinal.{u})) := by
                  rw [cnfSeparated_omega0_opow_mul_natCast_iff hx0]
                  rcases cnfSeparated_opow_right_iff.mp (cnfSeparated_shortCNF γ) with hb0 | hb'
                  · exact Or.inl hb0
                  · exact Or.inr fun a ha ↦ (ordPred_lt hexp0 hlim).le.trans (hb' a ha)
                rw [cnfSeparated_iff_add_eq_nadd.mp hsep_b, cnfCoeff_nadd] at he₂
                rcases Finset.mem_union.mp (Finsupp.support_add he₂) with h1 | h2
                · exact Or.inl (mem_support_cnfCoeff_of_shortCNFBase h1)
                · right
                  rw [cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ hx0,
                    Finset.mem_singleton] at h2
                  subst h2
                  exact (ordPred_lt hexp0 hlim).le
        rcases he₂_mem_or with hmem | hle
        · exact hsep0 e₁ he₁ e₂ hmem
        · exact hle.trans (hsep0 e₁ he₁ (shortCNFExp γ) (shortCNFExp_mem_support hγ0))

/-- Ketonen–Solovay stepping law (1): if $\lambda \gg \beta$ and $\beta \Rightarrow_x \alpha$ below
$\varepsilon_0$, then $\lambda + \beta \Rightarrow_x \lambda + \alpha$. -/
theorem KSStep.add_left {lam β α : Ordinal.{u}} {x : ℕ}
    (hlam : lam < epsilon.{u} 0) (hβ : β < epsilon.{u} 0)
    (hsep : CNFSeparated lam β) (h : KSStep β x α) :
    KSStep (lam + β) x (lam + α) := by
  induction h with
  | refl => exact KSStep.refl _ _
  | @step γ α' x' hstep ih =>
    rcases eq_or_lt_of_le (zero_le (a := γ)) with rfl | hγ0
    · rw [ksFundSeq_zero] at hstep ih
      have h0 : α' = 0 := nonpos_iff_eq_zero.mp (hstep.le (epsilon_pos 0))
      subst h0
      exact KSStep.refl _ _
    · have hks_lt := ksFundSeq_lt hγ0 hβ x'
      refine KSStep.step ?_
      rw [ksFundSeq_of_cnfSeparated hlam hβ hsep hγ0 x']
      exact ih (hks_lt.trans hβ) (cnfSeparated_ksFundSeq hβ hsep x')

/-- Ketonen–Solovay stepping law (2): for $\alpha < \varepsilon_0$ and $k \le \ell$,
$\omega^\alpha \cdot \ell \Rightarrow_x \omega^\alpha \cdot k$. -/
theorem KSStep.omega0_opow_mul {α : Ordinal.{u}} (hα : α < epsilon.{u} 0)
    {k l : ℕ} (hkl : k ≤ l) (x : ℕ) :
    KSStep (ω ^ α * (Nat.cast l : Ordinal.{u})) x (ω ^ α * (Nat.cast k : Ordinal.{u})) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  induction d with
  | zero => simp [KSStep.refl]
  | succ m ih =>
    have hpow_eps : ω ^ α < epsilon.{u} 0 := omega0_opow_lt_epsilon0 hα
    have hmul_eps : ω ^ α * (Nat.cast (k + m) : Ordinal.{u}) < epsilon.{u} 0 :=
      omega0_opow_mul_natCast_lt_epsilon0 hα (k + m)
    have hsep : CNFSeparated (ω ^ α * (Nat.cast (k + m) : Ordinal.{u})) (ω ^ α) := by
      rcases eq_or_ne (k + m) 0 with h0 | hne
      · simp [h0]
      · rw [cnfSeparated_opow_right_iff]
        right; intro e he
        rw [cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ hne,
          Finset.mem_singleton] at he
        exact he.ge
    have hstep1 : KSStep (ω ^ α * (Nat.cast (k + m) : Ordinal.{u}) + ω ^ α) x
        (ω ^ α * (Nat.cast (k + m) : Ordinal.{u}) + 0) :=
      KSStep.add_left hmul_eps hpow_eps hsep (KSStep.zero_right hpow_eps x)
    rw [add_zero] at hstep1
    have hsucc_eq : ω ^ α * (Nat.cast (k + (m + 1)) : Ordinal.{u}) =
        ω ^ α * (Nat.cast (k + m) : Ordinal.{u}) + ω ^ α := by
      rw [← Nat.add_assoc, Nat.cast_succ, mul_add_one]
    rw [hsucc_eq]
    exact hstep1.trans (ih (Nat.le_add_right k m))

/-- Ketonen–Solovay stepping law (4): if $\beta \Rightarrow_x \alpha$ below $\varepsilon_0$ and
$x \ge 1$, then $\omega^\beta \Rightarrow_x \omega^\alpha$. -/
theorem KSStep.omega0_opow {β α : Ordinal.{u}} {x : ℕ}
    (hβ : β < epsilon.{u} 0) (hx : 1 ≤ x) (h : KSStep β x α) :
    KSStep (ω ^ β) x (ω ^ α) := by
  induction h with
  | refl => exact KSStep.refl _ _
  | @step γ α' x' hstep ih =>
    rcases eq_or_lt_of_le (zero_le (a := γ)) with rfl | hγ0
    · rw [ksFundSeq_zero] at hstep ih
      have h0 : α' = 0 := nonpos_iff_eq_zero.mp (hstep.le (epsilon_pos 0))
      subst h0
      exact KSStep.refl _ _
    · have hks_lt := ksFundSeq_lt hγ0 hβ x'
      have hstep_pow : KSStep (ω ^ γ) x' (ω ^ ksFundSeq γ x') := by
        induction hγ : γ using Ordinal.limitRecOn with
        | zero => exact (hγ0.ne' hγ).elim
        | add_one δ _ =>
          have hδ : δ < epsilon.{u} 0 := (lt_add_one δ).trans (hγ ▸ hβ)
          refine KSStep.step ?_
          rw [ksFundSeq_opow_succ hδ x', ksFundSeq_add_one hδ x']
          have hmul := KSStep.omega0_opow_mul hδ hx x'
          simpa using hmul
        | limit δ hlim _ =>
          refine KSStep.step ?_
          rw [ksFundSeq_opow_limit (hγ ▸ hβ) hlim x']
          exact KSStep.refl _ _
      exact hstep_pow.trans (ih (hks_lt.trans hβ) hx)

/-- Ketonen–Solovay stepping law (5): for $\alpha < \varepsilon_0$, $1 \le x$, and $k \le \ell$,
$\{\alpha\}(\ell) \Rightarrow_x \{\alpha\}(k)$. -/
theorem KSStep.ksFundSeq_of_lt {α : Ordinal.{u}} (hα : α < epsilon.{u} 0)
    {x k l : ℕ} (hx : 1 ≤ x) (hkl : k ≤ l) :
    KSStep (ksFundSeq α l) x (ksFundSeq α k) := by
  induction α using WellFoundedLT.induction generalizing k l with
  | ind α ih =>
    rcases eq_or_lt_of_le (zero_le (a := α)) with rfl | hα0
    · simp [KSStep.refl]
    · set β := shortCNFBase α
      set γ := shortCNFExp α
      have hβ_eps : β < epsilon.{u} 0 := (shortCNFBase_lt hα0).trans hα
      have hγ_lt : γ < α := shortCNFExp_lt_of_lt_epsilon0 hα0 hα
      have hγ_eps : γ < epsilon.{u} 0 := hγ_lt.trans hα
      by_cases hγ0 : γ = 0
      · rw [ksFundSeq_of_shortCNFExp_eq_zero hα0 hα hγ0,
          ksFundSeq_of_shortCNFExp_eq_zero hα0 hα hγ0]
        exact KSStep.refl _ x
      · by_cases hlim : Order.IsSuccLimit γ
        · rw [ksFundSeq_of_isSuccLimit_shortCNFExp hα0 hα hlim,
            ksFundSeq_of_isSuccLimit_shortCNFExp hα0 hα hlim]
          have hsep : CNFSeparated β (ω ^ ksFundSeq γ l) := by
            rw [cnfSeparated_opow_right_iff]
            rcases cnfSeparated_opow_right_iff.mp (cnfSeparated_shortCNF α) with hb0 | hb
            · exact Or.inl hb0
            · exact Or.inr fun e he ↦ (ksFundSeq_lt hlim.pos hγ_eps l).le.trans (hb e he)
          exact KSStep.add_left hβ_eps
            (omega0_opow_lt_epsilon0 (ksFundSeq_lt_epsilon0 hγ_eps l)) hsep
            (KSStep.omega0_opow (ksFundSeq_lt_epsilon0 hγ_eps l) hx (ih γ hγ_lt hγ_eps hkl))
        · rw [ksFundSeq_of_succ_shortCNFExp hα0 hα hγ0 hlim,
            ksFundSeq_of_succ_shortCNFExp hα0 hα hγ0 hlim]
          set δ := ordPred γ
          have hδ_eps : δ < epsilon.{u} 0 := (ordPred_lt hγ0 hlim).trans hγ_eps
          rcases eq_or_ne l 0 with rfl | hl0
          · have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkl
            subst hk0
            simp [KSStep.refl]
          · have hsep : CNFSeparated β (ω ^ δ * (Nat.cast l : Ordinal.{u})) := by
              rw [cnfSeparated_omega0_opow_mul_natCast_iff hl0]
              rcases cnfSeparated_opow_right_iff.mp (cnfSeparated_shortCNF α) with hb0 | hb
              · exact Or.inl hb0
              · exact Or.inr fun e he ↦ (ordPred_lt hγ0 hlim).le.trans (hb e he)
            exact KSStep.add_left hβ_eps (omega0_opow_mul_natCast_lt_epsilon0 hδ_eps l) hsep
              (KSStep.omega0_opow_mul hδ_eps hkl x)

private lemma ksStep_cases {β α : Ordinal.{u}} {x : ℕ} (h : KSStep β x α) :
    β = α ∨ KSStep (ksFundSeq β x) x α := by
  cases h with
  | refl => exact Or.inl rfl
  | step h' => exact Or.inr h'

/-- Ketonen–Solovay stepping law (3) (repaired for $x \ge 1$): if $\beta \Rightarrow_x \alpha$,
$\alpha + 1 < \beta < \varepsilon_0$, and $x \ge 1$, then $\beta \Rightarrow_{x+1} \alpha + 1$. -/
theorem KSStep.succ_step {β α : Ordinal.{u}} {x : ℕ}
    (hβ : β < epsilon.{u} 0) (hx : 1 ≤ x) (h : KSStep β x α) (hlt : α + 1 < β) :
    KSStep β (x + 1) (α + 1) := by
  induction β using WellFoundedLT.induction generalizing α with
  | ind β ih =>
    cases h with
    | refl => exact (not_lt_of_ge le_self_add hlt).elim
    | @step _ _ _ hstep =>
      have hβ0 : 0 < β := (zero_le (a := α + 1)).trans_lt hlt
      set β₀ := shortCNFBase β
      set γ := shortCNFExp β
      have hβ₀_eps : β₀ < epsilon.{u} 0 := (shortCNFBase_lt hβ0).trans hβ
      have hγ_lt : γ < β := shortCNFExp_lt_of_lt_epsilon0 hβ0 hβ
      have hγ_eps : γ < epsilon.{u} 0 := hγ_lt.trans hβ
      have hks_lt : ksFundSeq β x < β := ksFundSeq_lt hβ0 hβ x
      rcases lt_or_eq_of_le (hstep.le (hks_lt.trans hβ)) with hα_lt | rfl
      · have hks_step : KSStep (ksFundSeq β x) (x + 1) (α + 1) := by
          rcases eq_or_lt_of_le (Order.add_one_le_iff.mpr hα_lt) with heq | hα1_lt
          · rw [← heq]; exact KSStep.refl _ _
          · exact ih (ksFundSeq β x) hks_lt (hks_lt.trans hβ) hstep hα1_lt
        exact KSStep.step ((KSStep.ksFundSeq_of_lt hβ (by omega) (Nat.le_succ x)).trans hks_step)
      · by_cases hγ0 : γ = 0
        · have hβ_succ : β = β₀ + 1 := by
            have hsc := shortCNF_eq hβ0
            change β = β₀ + ω ^ γ at hsc
            rw [hsc, hγ0, opow_zero]
          have hks_eq : ksFundSeq β x = β₀ := ksFundSeq_of_shortCNFExp_eq_zero hβ0 hβ hγ0 x
          have hlt' : ksFundSeq β x + 1 < β := hlt
          rw [hks_eq] at hlt'
          rw [hβ_succ] at hlt'
          exact (lt_irrefl _ hlt').elim
        · have h1_lt_x1 : ksPsn (1 : Ordinal.{u}) < x + 1 := by
            have h1 : (1 : Ordinal.{u}) = (Nat.cast 1 : Ordinal.{u}) := by simp
            rw [h1, ksPsn_natCast]; omega
          have h1_le_pow : ∀ e : Ordinal.{u}, (1 : Ordinal.{u}) ≤ ω ^ e := fun e ↦ by
            simpa using (isNormal_opow one_lt_omega0).monotone (zero_le (a := e))
          by_cases hlim : Order.IsSuccLimit γ
          · refine KSStep.step ?_
            rw [ksFundSeq_of_isSuccLimit_shortCNFExp hβ0 hβ hlim,
              ksFundSeq_of_isSuccLimit_shortCNFExp hβ0 hβ hlim]
            set γ₁ := ksFundSeq γ x
            set γ₂ := ksFundSeq γ (x + 1)
            have hγ₁_lt_γ₂ : γ₁ < γ₂ :=
              ksFundSeq_strictMono_of_isSuccLimit hγ_eps hlim (Nat.lt_succ_self x)
            have hγ₂_eps : γ₂ < epsilon.{u} 0 := ksFundSeq_lt_epsilon0 hγ_eps (x + 1)
            have hγ₁_eps : γ₁ < epsilon.{u} 0 := ksFundSeq_lt_epsilon0 hγ_eps x
            have hγ₂_step : KSStep γ₂ (x + 1) (γ₁ + 1) := by
              rcases eq_or_lt_of_le (Order.add_one_le_iff.mpr hγ₁_lt_γ₂) with heq | hlt'
              · rw [← heq]; exact KSStep.refl _ _
              · have hγ_to_γ₁ : KSStep γ (x + 1) (γ₁ + 1) :=
                  ih γ hγ_lt hγ_eps (KSStep.step (KSStep.refl γ₁ x))
                    (hlt'.trans (ksFundSeq_lt hlim.pos hγ_eps (x + 1)))
                rcases ksStep_cases hγ_to_γ₁ with heq | hstep'
                · have hγ₂_lt_γ : γ₂ < γ := ksFundSeq_lt hlim.pos hγ_eps (x + 1)
                  rw [heq] at hγ₂_lt_γ
                  exact (lt_asymm hlt' hγ₂_lt_γ).elim
                · exact hstep'
            have hpow_step1 : KSStep (ω ^ γ₂) (x + 1) (ω ^ (γ₁ + 1)) :=
              KSStep.omega0_opow hγ₂_eps (by omega) hγ₂_step
            have hpow_step2 :
                KSStep (ω ^ (γ₁ + 1)) (x + 1) (ω ^ γ₁ * (Nat.cast 2 : Ordinal.{u})) := by
              refine KSStep.step ?_
              rw [ksFundSeq_opow_succ hγ₁_eps (x + 1)]
              exact KSStep.omega0_opow_mul hγ₁_eps (by omega) (x + 1)
            have htwo_eq : ω ^ γ₁ * (Nat.cast 2 : Ordinal.{u}) = ω ^ γ₁ + ω ^ γ₁ := by
              rw [Nat.cast_ofNat, ← one_add_one_eq_two, mul_add_one, mul_one]
            have hsep_pow : CNFSeparated (ω ^ γ₁) (ω ^ γ₁) := by
              rw [cnfSeparated_opow_right_iff]
              right; intro e he
              have h1 : (ω ^ γ₁ : Ordinal.{u}) = ω ^ γ₁ * (Nat.cast 1 : Ordinal.{u}) := by simp
              rw [h1, cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ Nat.one_ne_zero,
                Finset.mem_singleton] at he
              exact he.ge
            have hpow_step3 : KSStep (ω ^ γ₁ + ω ^ γ₁) (x + 1) (ω ^ γ₁ + 1) :=
              KSStep.add_left (omega0_opow_lt_epsilon0 hγ₁_eps) (omega0_opow_lt_epsilon0 hγ₁_eps)
                hsep_pow (ksStep_of_le_of_ksPsn_lt (h1_le_pow γ₁)
                  (omega0_opow_lt_epsilon0 hγ₁_eps) h1_lt_x1)
            have hsep_β₀ : CNFSeparated β₀ (ω ^ γ₂) := by
              rw [cnfSeparated_opow_right_iff]
              rcases cnfSeparated_opow_right_iff.mp (cnfSeparated_shortCNF β) with hb0 | hb
              · exact Or.inl hb0
              · exact Or.inr fun e he ↦ (ksFundSeq_lt hlim.pos hγ_eps (x + 1)).le.trans (hb e he)
            change (β₀ + ω ^ γ₂).KSStep (x + 1) (β₀ + ω ^ γ₁ + 1)
            rw [add_assoc β₀]
            refine KSStep.add_left hβ₀_eps (omega0_opow_lt_epsilon0 hγ₂_eps) hsep_β₀ ?_
            exact hpow_step1.trans (hpow_step2.trans (htwo_eq ▸ hpow_step3))
          · refine KSStep.step ?_
            rw [ksFundSeq_of_succ_shortCNFExp hβ0 hβ hγ0 hlim,
              ksFundSeq_of_succ_shortCNFExp hβ0 hβ hγ0 hlim]
            set δ := ordPred γ
            have hδ_eps : δ < epsilon.{u} 0 := (ordPred_lt hγ0 hlim).trans hγ_eps
            have hmul_eq : ω ^ δ * (Nat.cast (x + 1) : Ordinal.{u}) =
                ω ^ δ * (Nat.cast x : Ordinal.{u}) + ω ^ δ := by
              rw [Nat.cast_succ, mul_add_one]
            have hsep_mul : CNFSeparated (ω ^ δ * (Nat.cast x : Ordinal.{u})) (ω ^ δ) := by
              rw [cnfSeparated_opow_right_iff]
              right; intro e he
              rw [cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ (by omega : x ≠ 0),
                Finset.mem_singleton] at he
              exact he.ge
            have hmul_step : KSStep (ω ^ δ * (Nat.cast (x + 1) : Ordinal.{u})) (x + 1)
                (ω ^ δ * (Nat.cast x : Ordinal.{u}) + 1) := by
              rw [hmul_eq]
              exact KSStep.add_left (omega0_opow_mul_natCast_lt_epsilon0 hδ_eps x)
                (omega0_opow_lt_epsilon0 hδ_eps) hsep_mul
                (ksStep_of_le_of_ksPsn_lt (h1_le_pow δ) (omega0_opow_lt_epsilon0 hδ_eps) h1_lt_x1)
            have hsep_β₀ : CNFSeparated β₀ (ω ^ δ * (Nat.cast (x + 1) : Ordinal.{u})) := by
              rw [cnfSeparated_omega0_opow_mul_natCast_iff (Nat.succ_ne_zero x)]
              rcases cnfSeparated_opow_right_iff.mp (cnfSeparated_shortCNF β) with hb0 | hb
              · exact Or.inl hb0
              · exact Or.inr fun e he ↦ (ordPred_lt hγ0 hlim).le.trans (hb e he)
            change (β₀ + ω ^ δ * ↑(x + 1)).KSStep (x + 1) (β₀ + ω ^ δ * ↑x + 1)
            rw [add_assoc β₀]
            exact KSStep.add_left hβ₀_eps (omega0_opow_mul_natCast_lt_epsilon0 hδ_eps (x + 1))
              hsep_β₀ hmul_step

/-- Sharpness witness for `KSStep.succ_step` at `x = 0`:
$\omega^\omega \Rightarrow_0 1$ and $\omega^\omega > 2$, yet $\omega^\omega \not\Rightarrow_1 2$. -/
theorem not_ksStep_omega0_opow_omega0_one_two :
    ¬ KSStep ((ω : Ordinal.{u}) ^ (ω : Ordinal.{u})) 1 2 := by
  have hω_eps : (ω : Ordinal.{u}) < epsilon.{u} 0 := omega0_lt_epsilon 0
  have h1_eps : (1 : Ordinal.{u}) < epsilon.{u} 0 := one_lt_omega0.trans hω_eps
  have h0_eps : (0 : Ordinal.{u}) < epsilon.{u} 0 := epsilon_pos 0
  have hks_ω1 : ksFundSeq (ω : Ordinal.{u}) 1 = 1 := by
    have h01 : (ω : Ordinal.{u}) = ω ^ ((0 : Ordinal.{u}) + 1) := by simp
    rw [h01, ksFundSeq_opow_succ h0_eps 1]
    simp
  have hks1 : ksFundSeq ((ω : Ordinal.{u}) ^ (ω : Ordinal.{u})) 1 = ω := by
    rw [ksFundSeq_opow_limit hω_eps isSuccLimit_omega0 1, hks_ω1, opow_one]
  have h2_lt_ω : (2 : Ordinal.{u}) < ω := by
    have h2 : (2 : Ordinal.{u}) = (Nat.cast 2 : Ordinal.{u}) := by simp
    rw [h2]; exact natCast_lt_omega0 2
  intro h
  rcases ksStep_cases h with heq | h1
  · have h2_lt : (2 : Ordinal.{u}) < ω ^ ω :=
      h2_lt_ω.trans_le (right_le_opow _ one_lt_omega0)
    rw [heq] at h2_lt
    exact (lt_irrefl _ h2_lt).elim
  · rw [hks1] at h1
    rcases ksStep_cases h1 with heq1 | h2
    · have h2_lt : (2 : Ordinal.{u}) < ω := h2_lt_ω
      rw [heq1] at h2_lt
      exact (lt_irrefl _ h2_lt).elim
    · rw [hks_ω1] at h2
      exact not_lt_of_ge (h2.le h1_eps) one_lt_two

/-- Step-index monotonicity (Bigorajska–Kotlarski 1999, Lemma 2(viii)): if $1 \le x \le y$ and
$\beta \Rightarrow_x \alpha$ below $\varepsilon_0$, then $\beta \Rightarrow_y \alpha$. -/
theorem KSStep.mono_index {β α : Ordinal.{u}} {x y : ℕ}
    (hβ : β < epsilon.{u} 0) (hx : 1 ≤ x) (hxy : x ≤ y) (h : KSStep β x α) :
    KSStep β y α := by
  induction h with
  | refl => exact KSStep.refl _ _
  | @step γ α' x' hstep ih =>
    rcases eq_or_lt_of_le (zero_le (a := γ)) with rfl | hγ0
    · rw [ksFundSeq_zero] at hstep ih
      have h0 : α' = 0 := nonpos_iff_eq_zero.mp (hstep.le (epsilon_pos 0))
      subst h0
      exact KSStep.refl _ _
    · have hks_lt := ksFundSeq_lt hγ0 hβ x'
      have hy : 1 ≤ y := hx.trans hxy
      exact KSStep.step ((KSStep.ksFundSeq_of_lt hβ hy hxy).trans (ih (hks_lt.trans hβ) hx hxy))

end Ordinal

end PseudoNormAndStepping





