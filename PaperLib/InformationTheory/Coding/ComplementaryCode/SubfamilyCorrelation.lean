module

public import PaperLib.InformationTheory.Coding.ComplementaryCode.PathZCCS

/-!
# Uncorrelated Subfamilies and Column Sequence PMEPR for Disjoint-Path ZCCSs

Building on `PaperLib.InformationTheory.Coding.ComplementaryCode.PathZCCS`, this module proves
the two remaining structural properties of the disjoint-path type-II ZCCS construction:

* `PaperLib.InformationTheory.codeCrossCorr_multiPathCode_same_walsh_eq_zero`: complete
  cross-correlation vanishing
  $\mathcal{C}(C_{\alpha^s p^r + \delta}, C_{\alpha^t p^r + \delta})(\tau) = 0$ for all
  $\tau \in \mathbb{Z}$ whenever $\alpha^s \neq \alpha^t$ (Remark 1).
* `PaperLib.InformationTheory.pmepr_col_multiPathCode_le`: column-sequence Golay complementary
  set embedding and $\mathrm{PMEPR}(\mathbf{c}) \le p$ upper bound under the
  $\frac{q}{p}$-scaled quadratic row offset
  $g(\boldsymbol{\beta}) = \frac{q}{p} \sum_{\nu = 1}^{k - 1} \beta_{\nu - 1} \beta_\nu$
  (Remark 4).

## References

* Rajen Kumar, Prashant Kumar Srivastava, Sudhan Majhi, *A Construction of Arbitrarily Large
  Type-II $Z$ Complementary Code Set*, arXiv:2305.01290 (2023) (source licensed under CC BY
  4.0).
-/

public section

open scoped BigOperators

namespace PaperLib.InformationTheory

private lemma aperiodicCrossCorr_congr {N₁ N₂ : ℕ} (hN : N₁ = N₂)
    (a₁ : Fin N₁ → ℂ) (a₂ : Fin N₂ → ℂ)
    (ha : ∀ i : Fin N₁, a₁ i = a₂ ⟨i.val, hN ▸ i.isLt⟩) (τ : ℤ) :
    aperiodicCrossCorr a₁ a₁ τ = aperiodicCrossCorr a₂ a₂ τ := by
  subst hN
  have heq : a₁ = a₂ := funext ha
  rw [heq]

private lemma pathMVF_congr_len {p q m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (γ₁ : Fin m₁ → ZMod q) (γ₂ : Fin m₂ → ZMod q) (θ : ZMod q)
    (u₁ : Fin m₁ → Fin p) (u₂ : Fin m₂ → Fin p)
    (hγ : ∀ j : Fin m₁, γ₁ j = γ₂ ⟨j.val, hm ▸ j.isLt⟩)
    (hu : ∀ j : Fin m₁, u₁ j = u₂ ⟨j.val, hm ▸ j.isLt⟩) :
    pathMVF p q m₁ (Equiv.refl (Fin m₁)) γ₁ θ u₁ =
      pathMVF p q m₂ (Equiv.refl (Fin m₂)) γ₂ θ u₂ := by
  subst hm
  have h1 : γ₁ = γ₂ := funext hγ
  have h2 : u₁ = u₂ := funext hu
  subst h1 h2
  rfl

/-- Uncorrelated subfamily: for any fixed Walsh index $\delta \in \{0, \dots, p^r - 1\}$
and distinct path indices $\alpha^s \neq \alpha^t \in \{0, \dots, p^k - 1\}$, the codes
$C_{\alpha^s p^r + \delta}$ and $C_{\alpha^t p^r + \delta}$ have vanishing aperiodic
cross-correlation $\mathcal{C}(C_{\alpha^s p^r + \delta}, C_{\alpha^t p^r + \delta})(\tau) = 0$
for every integer shift $\tau \in \mathbb{Z}$. -/
theorem codeCrossCorr_multiPathCode_same_walsh_eq_zero {p q k r : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p ∣ q)
    (sz : Fin k → ℕ) (hsz : ∀ i, 1 ≤ sz i)
    (π : (Σ i : Fin k, Fin (sz i)) ≃ Fin (∑ i : Fin k, sz i))
    (γ : Fin (∑ i : Fin k, sz i) → ZMod q) (θ : Fin k → ZMod q)
    (g : (Fin k → Fin p) → ZMod q)
    {αs αt : Fin (p ^ k)} (hα : αs ≠ αt) (δ : Fin (p ^ r)) (τ : ℤ) :
    let hpPos : 0 < p := by omega
    let hqPos : 0 < q := by omega
    let s := (radixSplitEquiv p k r hpPos).symm (αs, δ)
    let t := (radixSplitEquiv p k r hpPos).symm (αt, δ)
    codeCrossCorr (multiPathCode p q k r hpPos hqPos sz hsz π γ θ g s)
      (multiPathCode p q k r hpPos hqPos sz hsz π γ θ g t) τ = 0 := by
  intro hpPos hqPos
  have hposCase : ∀ (a₁ a₂ : Fin (p ^ k)) (ha : a₁ ≠ a₂) (σ : ℤ) (hσ : 0 ≤ σ),
      let s₁ := (radixSplitEquiv p k r hpPos).symm (a₁, δ)
      let t₁ := (radixSplitEquiv p k r hpPos).symm (a₂, δ)
      codeCrossCorr (multiPathCode p q k r hpPos hqPos sz hsz π γ θ g s₁)
        (multiPathCode p q k r hpPos hqPos sz hsz π γ θ g t₁) σ = 0 := by
    intro a₁ a₂ ha σ hσ s₁ t₁
    by_cases hhigh : (p ^ ((∑ i : Fin k, sz i) + r) : ℤ) ≤ σ
    · refine codeCrossCorr_eq_zero_of_le _ _ ?_
      rw [abs_of_nonneg hσ]
      exact hhigh
    · have hltNR : σ < (p ^ ((∑ i : Fin k, sz i) + r) : ℤ) := lt_of_not_ge hhigh
      by_cases hmid : (p ^ r : ℤ) ≤ σ
      · have hzccs := isTypeIIZCCS_multiPathCode (r := r) hp hq hpq sz hsz π γ θ g
        rw [isTypeIIZCCS_def] at hzccs
        refine hzccs.2 s₁ t₁ σ ?_ ?_
        · set A : ℕ := p ^ ((∑ i : Fin k, sz i) + r)
          set B : ℕ := p ^ r
          have hAeq : (A : ℤ) = (p : ℤ) ^ ((∑ i : Fin k, sz i) + r) := by
            push_cast [A]
            rfl
          have hBeq : (B : ℤ) = (p : ℤ) ^ r := by
            push_cast [B]
            rfl
          rw [← hAeq] at hltNR
          rw [← hBeq] at hmid
          have hpr1 : 1 ≤ B := Nat.one_le_pow r p hpPos
          have hprLe : B ≤ A :=
            Nat.pow_le_pow_right hpPos (Nat.le_add_left r (∑ i : Fin k, sz i))
          rw [abs_of_nonneg hσ]
          omega
        · rw [abs_of_nonneg hσ]
          exact hltNR
      · have hltR : σ < (p ^ r : ℤ) := lt_of_not_ge hmid
        rw [codeCrossCorr_apply]
        simp_rw [aperiodicCrossCorr_eq_sum_diffPairs]
        let P := Finset.univ.filter
          (fun IJ : Fin (p ^ ((∑ i : Fin k, sz i) + r)) ×
              Fin (p ^ ((∑ i : Fin k, sz i) + r)) ↦
            (IJ.1 : ℤ) - (IJ.2 : ℤ) = σ)
        let P_eq := P.filter
          (fun IJ : Fin (p ^ ((∑ i : Fin k, sz i) + r)) ×
              Fin (p ^ ((∑ i : Fin k, sz i) + r)) ↦
            (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.1).1 =
              (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.2).1)
        let P_ne := P.filter
          (fun IJ : Fin (p ^ ((∑ i : Fin k, sz i) + r)) ×
              Fin (p ^ ((∑ i : Fin k, sz i) + r)) ↦
            (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.1).1 ≠
              (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.2).1)
        have hdisj : Disjoint P_eq P_ne :=
          Finset.disjoint_left.mpr fun IJ h1 h2 ↦
            (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hsplitP :
            (∑ β : Fin (p ^ k), ∑ IJ ∈ P,
              multiPathCode p q k r hpPos hqPos sz hsz π γ θ g s₁ β IJ.1 *
                star (multiPathCode p q k r hpPos hqPos sz hsz π γ θ g t₁ β IJ.2)) =
            (∑ β : Fin (p ^ k), ∑ IJ ∈ P_eq,
              multiPathCode p q k r hpPos hqPos sz hsz π γ θ g s₁ β IJ.1 *
                star (multiPathCode p q k r hpPos hqPos sz hsz π γ θ g t₁ β IJ.2)) +
            (∑ β : Fin (p ^ k), ∑ IJ ∈ P_ne,
              multiPathCode p q k r hpPos hqPos sz hsz π γ θ g s₁ β IJ.1 *
                star (multiPathCode p q k r hpPos hqPos sz hsz π γ θ g t₁ β IJ.2)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          have hunion : P_eq ∪ P_ne = P := by
            ext IJ
            simp only [P_eq, P_ne, Finset.mem_union, Finset.mem_filter]
            tauto
          rw [← Finset.sum_union hdisj, hunion]
        have hPne :
            (∑ β : Fin (p ^ k), ∑ IJ ∈ P_ne,
              multiPathCode p q k r hpPos hqPos sz hsz π γ θ g s₁ β IJ.1 *
                star (multiPathCode p q k r hpPos hqPos sz hsz π γ θ g t₁ β IJ.2)) = 0 := by
          have hfeq : P_ne = Finset.univ.filter
              (fun IJ : Fin (p ^ ((∑ i : Fin k, sz i) + r)) ×
                  Fin (p ^ ((∑ i : Fin k, sz i) + r)) ↦
                (IJ.1 : ℤ) - (IJ.2 : ℤ) = σ ∧
                  (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.1).1 ≠
                    (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.2).1) := by
            ext IJ
            simp only [P_ne, P, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hfeq]
          exact codeCrossCorr_multiPathCode_eq_zero_of_top_ne hp hq hpq sz hsz π γ θ g s₁ t₁ σ
        have hPeq :
            (∑ β : Fin (p ^ k), ∑ IJ ∈ P_eq,
              multiPathCode p q k r hpPos hqPos sz hsz π γ θ g s₁ β IJ.1 *
                star (multiPathCode p q k r hpPos hqPos sz hsz π γ θ g t₁ β IJ.2)) = 0 := by
          refine Finset.sum_eq_zero fun β _ ↦ ?_
          have hex : ∃ i₀ : Fin k,
              bigEndianDigit p k hpPos a₁ i₀ ≠ bigEndianDigit p k hpPos a₂ i₀ := by
            by_contra hAll
            push Not at hAll
            exact ha (eq_of_bigEndianDigit_eq hpPos hAll)
          rcases hex with ⟨i₀, hi₀⟩
          let v₀ : Fin (∑ i : Fin k, sz i) := π ⟨i₀, ⟨0, hsz i₀⟩⟩
          let act : Fin p →
              Fin (p ^ ((∑ i : Fin k, sz i) + r)) × Fin (p ^ ((∑ i : Fin k, sz i) + r)) →
              Fin (p ^ ((∑ i : Fin k, sz i) + r)) × Fin (p ^ ((∑ i : Fin k, sz i) + r)) :=
            fun m IJ ↦
              let I₁ := shiftDigitEquiv p (∑ i : Fin k, sz i) hpPos v₀ m
                (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.1).1
              let J₁ := shiftDigitEquiv p (∑ i : Fin k, sz i) hpPos v₀ m
                (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.2).1
              ((radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos).symm
                  (I₁, (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.1).2),
               (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos).symm
                  (J₁, (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.2).2))
          refine sum_eq_zero_of_fin_orbit hpPos P_eq
            (fun IJ ↦ multiPathCode p q k r hpPos hqPos sz hsz π γ θ g s₁ β IJ.1 *
              star (multiPathCode p q k r hpPos hqPos sz hsz π γ θ g t₁ β IJ.2))
            act (fun m IJ hIJ ↦ ?_) (fun m IJ₁ h₁ IJ₂ h₂ hEq ↦ ?_) (fun IJ hIJ ↦ ?_)
          · simp only [P_eq, P, Finset.mem_filter, Finset.mem_univ, true_and] at hIJ ⊢
            rcases hIJ with ⟨hsub, htopEq⟩
            have h1 := val_eq_radixSplitEquiv_add hpPos IJ.1
            have h2 := val_eq_radixSplitEquiv_add hpPos IJ.2
            have ha1 := val_radixSplitEquiv_symm hpPos
              (shiftDigitEquiv p (∑ i : Fin k, sz i) hpPos v₀ m
                (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.1).1)
              (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.1).2
            have ha2 := val_radixSplitEquiv_symm hpPos
              (shiftDigitEquiv p (∑ i : Fin k, sz i) hpPos v₀ m
                (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.2).1)
              (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.2).2
            refine ⟨?_, ?_⟩
            · dsimp only [act]
              rw [htopEq] at h1 ha1 ⊢
              set Q1 : ℕ :=
                (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.2).1.val * p ^ r
              set Q2 : ℕ :=
                (shiftDigitEquiv p (∑ i : Fin k, sz i) hpPos v₀ m
                  (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.2).1).val * p ^ r
              omega
            · dsimp only [act]
              simp only [Equiv.apply_symm_apply, htopEq]
          · dsimp only [act] at hEq
            rcases Prod.mk.inj hEq with ⟨hFst, hSnd⟩
            have hFst' := congrArg (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos) hFst
            have hSnd' := congrArg (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos) hSnd
            simp only [Equiv.apply_symm_apply] at hFst' hSnd'
            have h1 := Prod.ext
              ((shiftDigitEquiv p (∑ i : Fin k, sz i) hpPos v₀ m).injective
                (Prod.mk.inj hFst').1)
              (Prod.mk.inj hFst').2
            have h2 := Prod.ext
              ((shiftDigitEquiv p (∑ i : Fin k, sz i) hpPos v₀ m).injective
                (Prod.mk.inj hSnd').1)
              (Prod.mk.inj hSnd').2
            exact Prod.ext ((radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos).injective h1)
              ((radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos).injective h2)
          · simp only [P_eq, P, Finset.mem_filter, Finset.mem_univ, true_and] at hIJ
            rcases hIJ with ⟨_, htopEq⟩
            have hterm : ∀ m : Fin p,
                multiPathCode p q k r hpPos hqPos sz hsz π γ θ g s₁ β (act m IJ).1 *
                  star (multiPathCode p q k r hpPos hqPos sz hsz π γ θ g t₁ β (act m IJ).2) =
                rootOfUnity q hqPos
                  (multiPathMVF p q k r hpPos sz hsz π γ θ 0 s₁ β
                      (bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos (act m IJ).1) -
                    multiPathMVF p q k r hpPos sz hsz π γ θ 0 t₁ β
                      (bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos (act m IJ).2)) := by
              intro m
              rw [multiPathCode_mul_star_zero_offset, multiPathCode_apply, multiPathCode_apply,
                mvfChar_apply, mvfChar_apply, rootOfUnity_mul_star hqPos]
            rw [Finset.sum_congr rfl (fun m _ ↦ hterm m)]
            set baseDiff : ZMod q :=
              multiPathMVF p q k r hpPos sz hsz π γ θ 0 s₁ β
                  (bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.1) -
                multiPathMVF p q k r hpPos sz hsz π γ θ 0 t₁ β
                  (bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.2)
            let kZ : ℤ :=
              ((bigEndianDigit p k hpPos a₁ i₀).val : ℤ) -
                ((bigEndianDigit p k hpPos a₂ i₀).val : ℤ)
            have hkNotDvd : ¬ ((p : ℤ) ∣ kZ) := not_dvd_sub_fin_val hi₀
            refine sum_rootOfUnity_sub_mul_div_eq_zero hp hq hpq baseDiff hkNotDvd fun m ↦ ?_
            let top := (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.1).1
            let d := bigEndianDigit p (∑ i : Fin k, sz i) hpPos top v₀
            let δZ : ZMod q :=
              (((finDigitShift p hpPos m d).val : ℕ) : ZMod q) - ((d.val : ℕ) : ZMod q)
            have hdiffAt : ∀ top' : Fin (p ^ (∑ i : Fin k, sz i)),
                multiPathMVF p q k r hpPos sz hsz π γ θ 0 s₁ β
                    (bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos
                      ((radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos).symm
                        (top', (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.1).2))) -
                  multiPathMVF p q k r hpPos sz hsz π γ θ 0 t₁ β
                    (bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos
                      ((radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos).symm
                        (top', (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.2).2))) =
                ((q / p : ℕ) : ZMod q) *
                  (∑ i : Fin k,
                    (((bigEndianDigit p k hpPos a₁ i).val : ZMod q) -
                      ((bigEndianDigit p k hpPos a₂ i).val : ZMod q)) *
                    ((bigEndianDigit p (∑ a : Fin k, sz a) hpPos top'
                      (π ⟨i, ⟨0, hsz i⟩⟩)).val : ZMod q)) +
                (walshMVF p q r hpPos δ (bigEndianDigit p r hpPos
                    (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.1).2) -
                  walshMVF p q r hpPos δ (bigEndianDigit p r hpPos
                    (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.2).2)) := by
              intro top'
              simp only [multiPathMVF_apply, mvfDirectSum_apply, Pi.zero_apply, add_zero, s₁, t₁,
                Equiv.apply_symm_apply, bigEndianDigit_radixSplitEquiv_symm_castAdd,
                bigEndianDigit_radixSplitEquiv_symm_natAdd]
              rw [add_sub_add_comm, multiPathBaseMVF_sub_eq]
              have hpath0 :
                  (∑ i : Fin k,
                    (pathMVF p q (sz i) (Equiv.refl (Fin (sz i))) (fun j ↦ γ (π ⟨i, j⟩)) (θ i)
                        (fun j ↦ bigEndianDigit p (∑ a : Fin k, sz a) hpPos top' (π ⟨i, j⟩)) -
                      pathMVF p q (sz i) (Equiv.refl (Fin (sz i))) (fun j ↦ γ (π ⟨i, j⟩)) (θ i)
                        (fun j ↦ bigEndianDigit p (∑ a : Fin k, sz a) hpPos top'
                          (π ⟨i, j⟩)))) = 0 :=
                Finset.sum_eq_zero fun _ _ ↦ sub_self _
              rw [hpath0, zero_add]
              have hsumTerm :
                  (∑ i : Fin k,
                    (((bigEndianDigit p k hpPos a₁ i).val : ZMod q) *
                        ((bigEndianDigit p (∑ a : Fin k, sz a) hpPos top'
                          (π ⟨i, ⟨0, hsz i⟩⟩)).val : ZMod q) -
                      ((bigEndianDigit p k hpPos a₂ i).val : ZMod q) *
                        ((bigEndianDigit p (∑ a : Fin k, sz a) hpPos top'
                          (π ⟨i, ⟨0, hsz i⟩⟩)).val : ZMod q) +
                      (((bigEndianDigit p k hpPos β i).val : ZMod q) *
                          ((bigEndianDigit p (∑ a : Fin k, sz a) hpPos top'
                            (π ⟨i, ⟨sz i - 1, Nat.sub_lt (hsz i) zero_lt_one⟩⟩)).val : ZMod q) -
                        ((bigEndianDigit p k hpPos β i).val : ZMod q) *
                          ((bigEndianDigit p (∑ a : Fin k, sz a) hpPos top'
                            (π ⟨i, ⟨sz i - 1,
                              Nat.sub_lt (hsz i) zero_lt_one⟩⟩)).val : ZMod q)))) =
                  ∑ i : Fin k,
                    (((bigEndianDigit p k hpPos a₁ i).val : ZMod q) -
                      ((bigEndianDigit p k hpPos a₂ i).val : ZMod q)) *
                    ((bigEndianDigit p (∑ a : Fin k, sz a) hpPos top'
                      (π ⟨i, ⟨0, hsz i⟩⟩)).val : ZMod q) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                ring
              rw [hsumTerm]
            have hbase :
                baseDiff =
                  ((q / p : ℕ) : ZMod q) *
                    (∑ i : Fin k,
                      (((bigEndianDigit p k hpPos a₁ i).val : ZMod q) -
                        ((bigEndianDigit p k hpPos a₂ i).val : ZMod q)) *
                      ((bigEndianDigit p (∑ a : Fin k, sz a) hpPos top
                        (π ⟨i, ⟨0, hsz i⟩⟩)).val : ZMod q)) +
                  (walshMVF p q r hpPos δ (bigEndianDigit p r hpPos
                      (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.1).2) -
                    walshMVF p q r hpPos δ (bigEndianDigit p r hpPos
                      (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.2).2)) := by
              have h := hdiffAt top
              have hI₁ : (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos).symm
                  (top, (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.1).2) = IJ.1 :=
                Equiv.symm_apply_apply (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos) IJ.1
              have hI₂ : (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos).symm
                  (top, (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.2).2) = IJ.2 := by
                dsimp only [top]
                rw [htopEq, Equiv.symm_apply_apply]
              rwa [hI₁, hI₂] at h
            have hactDiff :
                multiPathMVF p q k r hpPos sz hsz π γ θ 0 s₁ β
                    (bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos (act m IJ).1) -
                  multiPathMVF p q k r hpPos sz hsz π γ θ 0 t₁ β
                    (bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos (act m IJ).2) =
                ((q / p : ℕ) : ZMod q) *
                  (∑ i : Fin k,
                    (((bigEndianDigit p k hpPos a₁ i).val : ZMod q) -
                      ((bigEndianDigit p k hpPos a₂ i).val : ZMod q)) *
                    ((bigEndianDigit p (∑ a : Fin k, sz a) hpPos
                      (shiftDigitEquiv p (∑ i : Fin k, sz i) hpPos v₀ m top)
                      (π ⟨i, ⟨0, hsz i⟩⟩)).val : ZMod q)) +
                (walshMVF p q r hpPos δ (bigEndianDigit p r hpPos
                    (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.1).2) -
                  walshMVF p q r hpPos δ (bigEndianDigit p r hpPos
                    (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.2).2)) := by
              have h := hdiffAt (shiftDigitEquiv p (∑ i : Fin k, sz i) hpPos v₀ m top)
              simpa only [act, top, htopEq] using h
            rw [hactDiff]
            have hsumStep :
                (∑ i : Fin k,
                  (((bigEndianDigit p k hpPos a₁ i).val : ZMod q) -
                    ((bigEndianDigit p k hpPos a₂ i).val : ZMod q)) *
                  ((bigEndianDigit p (∑ a : Fin k, sz a) hpPos
                    (shiftDigitEquiv p (∑ i : Fin k, sz i) hpPos v₀ m top)
                    (π ⟨i, ⟨0, hsz i⟩⟩)).val : ZMod q)) -
                (∑ i : Fin k,
                  (((bigEndianDigit p k hpPos a₁ i).val : ZMod q) -
                    ((bigEndianDigit p k hpPos a₂ i).val : ZMod q)) *
                  ((bigEndianDigit p (∑ a : Fin k, sz a) hpPos top
                    (π ⟨i, ⟨0, hsz i⟩⟩)).val : ZMod q)) =
                (((bigEndianDigit p k hpPos a₁ i₀).val : ZMod q) -
                  ((bigEndianDigit p k hpPos a₂ i₀).val : ZMod q)) * δZ := by
              rw [← Finset.sum_sub_distrib]
              have htermK : ∀ i : Fin k,
                  (((bigEndianDigit p k hpPos a₁ i).val : ZMod q) -
                    ((bigEndianDigit p k hpPos a₂ i).val : ZMod q)) *
                  ((bigEndianDigit p (∑ a : Fin k, sz a) hpPos
                    (shiftDigitEquiv p (∑ i : Fin k, sz i) hpPos v₀ m top)
                    (π ⟨i, ⟨0, hsz i⟩⟩)).val : ZMod q) -
                  (((bigEndianDigit p k hpPos a₁ i).val : ZMod q) -
                    ((bigEndianDigit p k hpPos a₂ i).val : ZMod q)) *
                  ((bigEndianDigit p (∑ a : Fin k, sz a) hpPos top
                    (π ⟨i, ⟨0, hsz i⟩⟩)).val : ZMod q) =
                  if i = i₀ then
                    (((bigEndianDigit p k hpPos a₁ i₀).val : ZMod q) -
                      ((bigEndianDigit p k hpPos a₂ i₀).val : ZMod q)) * δZ
                  else 0 := by
                intro i
                rw [bigEndianDigit_shiftDigitEquiv]
                by_cases hii : i = i₀
                · subst hii
                  have hvEq : π ⟨i, ⟨0, hsz i⟩⟩ = v₀ := rfl
                  rw [ite_eq_left hvEq, ite_eq_left rfl]
                  simp only [d, δZ, hvEq]
                  ring
                · have hvNe : π ⟨i, ⟨0, hsz i⟩⟩ ≠ v₀ := by
                    intro heq
                    exact hii (Sigma.ext_iff.mp (π.injective heq)).1
                  rw [ite_eq_right hvNe, ite_eq_right hii, sub_self]
              rw [Finset.sum_congr rfl (fun i _ ↦ htermK i), Finset.sum_ite_eq',
                ite_eq_left (Finset.mem_univ i₀)]
            have hmul := mul_div_zmod_sub_shiftDigit hpPos hpq d m
            have hscaled :
                ((q / p : ℕ) : ZMod q) *
                  ((((bigEndianDigit p k hpPos a₁ i₀).val : ZMod q) -
                    ((bigEndianDigit p k hpPos a₂ i₀).val : ZMod q)) * δZ) =
                -(((q / p : ℕ) : ZMod q) * ((kZ : ZMod q) * ((m.val : ℕ) : ZMod q))) := by
              calc ((q / p : ℕ) : ZMod q) *
                    ((((bigEndianDigit p k hpPos a₁ i₀).val : ZMod q) -
                      ((bigEndianDigit p k hpPos a₂ i₀).val : ZMod q)) * δZ)
                  = (((bigEndianDigit p k hpPos a₁ i₀).val : ZMod q) -
                      ((bigEndianDigit p k hpPos a₂ i₀).val : ZMod q)) *
                      (((q / p : ℕ) : ZMod q) * δZ) := by ring
                _ = (((bigEndianDigit p k hpPos a₁ i₀).val : ZMod q) -
                      ((bigEndianDigit p k hpPos a₂ i₀).val : ZMod q)) *
                      (-(((q / p : ℕ) : ZMod q) * ((m.val : ℕ) : ZMod q))) := by rw [hmul]
                _ = -(((q / p : ℕ) : ZMod q) * ((kZ : ZMod q) * ((m.val : ℕ) : ZMod q))) := by
                    simp only [kZ]
                    push_cast
                    ring
            have htot :
                ((q / p : ℕ) : ZMod q) *
                  (∑ i : Fin k,
                    (((bigEndianDigit p k hpPos a₁ i).val : ZMod q) -
                      ((bigEndianDigit p k hpPos a₂ i).val : ZMod q)) *
                    ((bigEndianDigit p (∑ a : Fin k, sz a) hpPos
                      (shiftDigitEquiv p (∑ i : Fin k, sz i) hpPos v₀ m top)
                      (π ⟨i, ⟨0, hsz i⟩⟩)).val : ZMod q)) +
                (walshMVF p q r hpPos δ (bigEndianDigit p r hpPos
                    (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.1).2) -
                  walshMVF p q r hpPos δ (bigEndianDigit p r hpPos
                    (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.2).2)) =
                baseDiff + ((q / p : ℕ) : ZMod q) *
                  ((((bigEndianDigit p k hpPos a₁ i₀).val : ZMod q) -
                    ((bigEndianDigit p k hpPos a₂ i₀).val : ZMod q)) * δZ) := by
              rw [hbase, ← hsumStep]
              ring
            rw [htot, hscaled, sub_eq_add_neg]
        rw [hsplitP, hPeq, hPne, add_zero]
  by_cases hτ : 0 ≤ τ
  · exact hposCase αs αt hα τ hτ
  · have hnegPos : 0 ≤ -τ := by omega
    have hsym :
        codeCrossCorr
            (multiPathCode p q k r hpPos hqPos sz hsz π γ θ g
              ((radixSplitEquiv p k r hpPos).symm (αs, δ)))
            (multiPathCode p q k r hpPos hqPos sz hsz π γ θ g
              ((radixSplitEquiv p k r hpPos).symm (αt, δ))) τ =
          star (codeCrossCorr
            (multiPathCode p q k r hpPos hqPos sz hsz π γ θ g
              ((radixSplitEquiv p k r hpPos).symm (αt, δ)))
            (multiPathCode p q k r hpPos hqPos sz hsz π γ θ g
              ((radixSplitEquiv p k r hpPos).symm (αs, δ))) (-τ)) := by
      have h := codeCrossCorr_neg
        (multiPathCode p q k r hpPos hqPos sz hsz π γ θ g
          ((radixSplitEquiv p k r hpPos).symm (αs, δ)))
        (multiPathCode p q k r hpPos hqPos sz hsz π γ θ g
          ((radixSplitEquiv p k r hpPos).symm (αt, δ))) (-τ)
      rwa [neg_neg] at h
    dsimp only
    rw [hsym, hposCase αt αs hα.symm (-τ) hnegPos, star_zero]

/-- Column-sequence Golay complementary set embedding and $\mathrm{PMEPR}(\mathbf{c}) \le p$
upper bound under the $\frac{q}{p}$-scaled quadratic row offset
$g(\boldsymbol{\beta}) := \frac{q}{p} \sum_{\nu = 1}^{k - 1} \beta_{\nu - 1} \beta_\nu$. -/
theorem pmepr_col_multiPathCode_le {p q k r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p ∣ q)
    (sz : Fin k → ℕ) (hsz : ∀ i, 1 ≤ sz i)
    (π : (Σ i : Fin k, Fin (sz i)) ≃ Fin (∑ i : Fin k, sz i))
    (γ : Fin (∑ i : Fin k, sz i) → ZMod q) (θ : Fin k → ZMod q)
    (s : Fin (p ^ (k + r))) (I : Fin (p ^ ((∑ i : Fin k, sz i) + r))) :
    let hpPos : 0 < p := by omega
    let hqPos : 0 < q := by omega
    let g : (Fin k → Fin p) → ZMod q := fun βVec ↦
      ((q / p : ℕ) : ZMod q) * ∑ ν : Fin (k - 1),
        ((βVec ⟨ν.val, Nat.lt_of_lt_pred ν.isLt⟩).val : ZMod q) *
          ((βVec ⟨ν.val + 1, Nat.add_lt_of_lt_sub ν.isLt⟩).val : ZMod q)
    pmepr (fun β : Fin (p ^ k) ↦
      multiPathCode p q k r hpPos hqPos sz hsz π γ θ g s β I) ≤ (p : ℝ) := by
  intro hpPos hqPos g
  have hkPow : 1 ≤ p ^ k := Nat.one_le_pow k p hpPos
  by_cases hk0 : k = 0
  · let colSeq : Fin (p ^ k) → ℂ := fun β ↦
      multiPathCode p q k r hpPos hqPos sz hsz π γ θ g s β I
    let fam : Fin p → Fin (p ^ k) → ℂ := fun _ β ↦ colSeq β
    have hGCS : IsGolayComplementarySet p (p ^ k) fam := by
      rw [isGolayComplementarySet_def]
      refine ⟨by omega, fun τ hτ ↦ ?_⟩
      have hle : ((p ^ k : ℕ) : ℤ) ≤ |τ| := by
        have hk1 : p ^ k = 1 := by rw [hk0, pow_zero]
        rw [hk1, Nat.cast_one]
        exact Int.one_le_abs hτ
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [aperiodicAutoCorr_apply]
      exact aperiodicCrossCorr_eq_zero_of_le (fam m) (fam m) hle
    exact pmepr_le_card_of_mem_isGolayComplementarySet hkPow hGCS
      (fun _ β ↦ norm_multiPathCode p q k r hpPos hqPos sz hsz π γ θ g s β I) ⟨0, hpPos⟩
  · have hkPos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    let αs := (radixSplitEquiv p k r hpPos s).1
    let δs := (radixSplitEquiv p k r hpPos s).2
    let baseConst : ZMod q :=
      (∑ i : Fin k,
        (pathMVF p q (sz i) (Equiv.refl (Fin (sz i))) (fun j ↦ γ (π ⟨i, j⟩)) (θ i)
            (fun j ↦ bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos I
              (Fin.castAdd r (π ⟨i, j⟩))) +
          ((q / p : ℕ) : ZMod q) *
            (((bigEndianDigit p k hpPos αs i).val : ZMod q) *
              ((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos I
                (Fin.castAdd r (π ⟨i, ⟨0, hsz i⟩⟩))).val : ZMod q)))) +
      walshMVF p q r hpPos δs
        (fun j ↦ bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos I
          (Fin.natAdd (∑ a : Fin k, sz a) j))
    let γCol : Fin k → ZMod q := fun i ↦
      ((q / p : ℕ) : ZMod q) *
        ((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos I
          (Fin.castAdd r (π ⟨i, ⟨sz i - 1, Nat.sub_lt (hsz i) zero_lt_one⟩⟩))).val : ZMod q)
    let szCol : Fin 1 → ℕ := fun _ ↦ k
    let hszCol : ∀ i : Fin 1, 1 ≤ szCol i := fun _ ↦ hkPos
    have hnCol : (∑ i : Fin 1, szCol i) = k := by simp only [Fin.sum_univ_one, szCol]
    let πCol : (Σ i : Fin 1, Fin (szCol i)) ≃ Fin (∑ i : Fin 1, szCol i) :=
      { toFun := fun x ↦ ⟨x.2.val, lt_of_lt_of_eq x.2.isLt hnCol.symm⟩
        invFun := fun j ↦ ⟨⟨0, zero_lt_one⟩, ⟨j.val, lt_of_lt_of_eq j.isLt hnCol⟩⟩
        left_inv := fun ⟨a, b⟩ ↦
          Sigma.ext (Fin.ext (Nat.lt_one_iff.mp a.isLt).symm) (heq_of_eq (Fin.ext rfl))
        right_inv := fun _ ↦ Fin.ext rfl }
    let γCol' : Fin (∑ i : Fin 1, szCol i) → ZMod q :=
      fun idx ↦ γCol ⟨idx.val, lt_of_lt_of_eq idx.isLt hnCol⟩
    have hp1 : p ^ 1 = p := pow_one p
    have hpCol : p ^ (∑ i : Fin 1, szCol i) = p ^ k := congrArg (p ^ ·) hnCol
    let CCol : Fin (p ^ 1) → Matrix (Fin (p ^ 1)) (Fin (p ^ (∑ i : Fin 1, szCol i))) ℂ :=
      fun s' ↦ Matrix.of fun m' β' ↦
        multiPathCode p q 1 0 hpPos hqPos szCol hszCol πCol γCol' (fun _ ↦ baseConst) 0
          ⟨s'.val, lt_of_lt_of_eq s'.isLt (congrArg (p ^ ·) (add_zero 1).symm)⟩
          m'
          ⟨β'.val, lt_of_lt_of_eq β'.isLt
            (congrArg (p ^ ·) (add_zero (∑ i : Fin 1, szCol i)).symm)⟩
    have hcccRaw := isCompleteComplementaryCode_multiPathCode_zero hp hq hpq
      szCol hszCol πCol γCol' (fun _ ↦ baseConst) 0
    have hccc : IsCompleteComplementaryCode (p ^ 1) (p ^ 1) (p ^ (∑ i : Fin 1, szCol i)) CCol :=
      (isCompleteComplementaryCode_congr rfl rfl rfl fun _ _ _ ↦ rfl).mp hcccRaw
    let s₀ : Fin (p ^ 1) := ⟨0, lt_of_lt_of_eq hpPos hp1.symm⟩
    let fam : Fin p → Fin (p ^ k) → ℂ := fun m β ↦
      CCol s₀ ⟨m.val, lt_of_lt_of_eq m.isLt hp1.symm⟩ ⟨β.val, lt_of_lt_of_eq β.isLt hpCol.symm⟩
    have hfam0 : ∀ β : Fin (p ^ k),
        fam ⟨0, hpPos⟩ β = multiPathCode p q k r hpPos hqPos sz hsz π γ θ g s β I := by
      intro β
      dsimp only [fam, CCol]
      rw [Matrix.of_apply]
      simp only [multiPathCode_apply, mvfChar_apply]
      congr 1
      rw [multiPathMVF_apply, mvfDirectSum_apply, multiPathBaseMVF_def, Pi.zero_apply, add_zero,
        Fin.sum_univ_one]
      let s0Fin : Fin (p ^ (1 + 0)) := ⟨0, lt_of_lt_of_eq hpPos (by rw [add_zero, pow_one])⟩
      let m0Fin : Fin (p ^ 1) := ⟨0, lt_of_lt_of_eq hpPos hp1.symm⟩
      let βFin : Fin (p ^ ((∑ i : Fin 1, szCol i) + 0)) :=
        ⟨β.val, lt_of_lt_of_eq β.isLt (by rw [add_zero, hnCol])⟩
      have h0dig1 :
          bigEndianDigit p 1 hpPos (radixSplitEquiv p 1 0 hpPos s0Fin).1
            ⟨0, zero_lt_one⟩ = ⟨0, hpPos⟩ := by
        rw [bigEndianDigit_radixSplitEquiv_fst]
        ext
        simp [s0Fin]
      have h0dig2 :
          bigEndianDigit p 1 hpPos m0Fin ⟨0, zero_lt_one⟩ = ⟨0, hpPos⟩ := by
        ext
        simp [m0Fin]
      have hwalsh0 :
          walshMVF p q 0 hpPos (radixSplitEquiv p 1 0 hpPos s0Fin).2
            (fun j ↦ bigEndianDigit p ((∑ i : Fin 1, szCol i) + 0) hpPos βFin
              (Fin.natAdd (∑ i : Fin 1, szCol i) j)) = 0 := by
        simp only [walshMVF_apply, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
      have hpathEq :
          pathMVF p q (szCol ⟨0, zero_lt_one⟩) (Equiv.refl (Fin (szCol ⟨0, zero_lt_one⟩)))
              (fun j ↦ γCol' (πCol ⟨⟨0, zero_lt_one⟩, j⟩)) baseConst
              (fun j ↦ bigEndianDigit p ((∑ i : Fin 1, szCol i) + 0) hpPos βFin
                (Fin.castAdd 0 (πCol ⟨⟨0, zero_lt_one⟩, j⟩))) =
          pathMVF p q k (Equiv.refl (Fin k)) γCol baseConst (bigEndianDigit p k hpPos β) := by
        refine pathMVF_congr_len rfl _ _ baseConst _ _ (fun _ ↦ rfl) fun j ↦ ?_
        ext
        simp only [bigEndianDigit_val, βFin, hnCol, πCol, Equiv.coe_fn_mk, Fin.val_castAdd,
          add_zero]
      have hzeroTerm :
          ((q / p : ℕ) : ZMod q) *
            (((bigEndianDigit p 1 hpPos (radixSplitEquiv p 1 0 hpPos s0Fin).1
                ⟨0, zero_lt_one⟩).val : ZMod q) *
              ((bigEndianDigit p ((∑ i : Fin 1, szCol i) + 0) hpPos βFin
                (Fin.castAdd 0 (πCol ⟨⟨0, zero_lt_one⟩, ⟨0, hszCol ⟨0, zero_lt_one⟩⟩⟩))).val :
                ZMod q) +
            ((bigEndianDigit p 1 hpPos m0Fin ⟨0, zero_lt_one⟩).val : ZMod q) *
              ((bigEndianDigit p ((∑ i : Fin 1, szCol i) + 0) hpPos βFin
                (Fin.castAdd 0 (πCol ⟨⟨0, zero_lt_one⟩,
                  ⟨szCol ⟨0, zero_lt_one⟩ - 1,
                    Nat.sub_lt (hszCol ⟨0, zero_lt_one⟩) zero_lt_one⟩⟩))).val : ZMod q)) = 0 := by
        rw [h0dig1, h0dig2]
        simp only [Nat.cast_zero, zero_mul, add_zero, mul_zero]
      change pathMVF p q (szCol ⟨0, zero_lt_one⟩) (Equiv.refl (Fin (szCol ⟨0, zero_lt_one⟩)))
          (fun j ↦ γCol' (πCol ⟨⟨0, zero_lt_one⟩, j⟩)) baseConst
          (fun j ↦ bigEndianDigit p ((∑ i : Fin 1, szCol i) + 0) hpPos βFin
            (Fin.castAdd 0 (πCol ⟨⟨0, zero_lt_one⟩, j⟩))) +
        ((q / p : ℕ) : ZMod q) *
          (((bigEndianDigit p 1 hpPos (radixSplitEquiv p 1 0 hpPos s0Fin).1
              ⟨0, zero_lt_one⟩).val : ZMod q) *
            ((bigEndianDigit p ((∑ i : Fin 1, szCol i) + 0) hpPos βFin
              (Fin.castAdd 0 (πCol ⟨⟨0, zero_lt_one⟩, ⟨0, hszCol ⟨0, zero_lt_one⟩⟩⟩))).val :
              ZMod q) +
          ((bigEndianDigit p 1 hpPos m0Fin ⟨0, zero_lt_one⟩).val : ZMod q) *
            ((bigEndianDigit p ((∑ i : Fin 1, szCol i) + 0) hpPos βFin
              (Fin.castAdd 0 (πCol ⟨⟨0, zero_lt_one⟩,
                ⟨szCol ⟨0, zero_lt_one⟩ - 1,
                  Nat.sub_lt (hszCol ⟨0, zero_lt_one⟩) zero_lt_one⟩⟩))).val : ZMod q)) +
        walshMVF p q 0 hpPos (radixSplitEquiv p 1 0 hpPos s0Fin).2
          (fun j ↦ bigEndianDigit p ((∑ i : Fin 1, szCol i) + 0) hpPos βFin
            (Fin.natAdd (∑ i : Fin 1, szCol i) j)) =
        multiPathMVF p q k r hpPos sz hsz π γ θ g s β
          (bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos I)
      rw [hpathEq, hzeroTerm, add_zero, hwalsh0, add_zero]
      dsimp only [baseConst, αs, δs]
      simp only [pathMVF_apply, pathQuadForm_def, Equiv.refl_apply, multiPathMVF_apply,
        mvfDirectSum_apply, multiPathBaseMVF_def, g, γCol, Finset.mul_sum, Finset.sum_add_distrib,
        mul_add, mul_assoc]
      have hcomm :
          (∑ x : Fin k,
            ((q / p : ℕ) : ZMod q) *
              (((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos I
                (Fin.castAdd r (π ⟨x, ⟨sz x - 1,
                  Nat.sub_lt (hsz x) zero_lt_one⟩⟩))).val : ZMod q) *
              ((bigEndianDigit p k hpPos β x).val : ZMod q))) =
          ∑ x : Fin k,
            ((q / p : ℕ) : ZMod q) *
              (((bigEndianDigit p k hpPos β x).val : ZMod q) *
                ((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos I
                  (Fin.castAdd r (π ⟨x, ⟨sz x - 1,
                    Nat.sub_lt (hsz x) zero_lt_one⟩⟩))).val : ZMod q)) :=
        Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hcomm]
      ring
    have hnorm : ∀ (m : Fin p) (β : Fin (p ^ k)), ‖fam m β‖ = 1 :=
      fun m β ↦ norm_multiPathCode p q 1 0 hpPos hqPos szCol hszCol πCol γCol'
        (fun _ ↦ baseConst) 0 _ _ _
    have hGCS : IsGolayComplementarySet p (p ^ k) fam := by
      rw [isGolayComplementarySet_def]
      refine ⟨by omega, fun τ hτ ↦ ?_⟩
      have hcccDef := (isCompleteComplementaryCode_def (p ^ 1) (p ^ 1)
        (p ^ (∑ i : Fin 1, szCol i)) CCol).mp hccc
      have hcc0 := hcccDef.2 s₀ s₀ τ
      have hne : ¬ (s₀ = s₀ ∧ τ = 0) := fun h ↦ hτ h.2
      rw [ite_eq_right hne, codeCrossCorr_apply] at hcc0
      have hsumEquiv :
          (∑ m : Fin p, aperiodicAutoCorr (fam m) τ) =
          ∑ m' : Fin (p ^ 1), aperiodicCrossCorr (CCol s₀ m') (CCol s₀ m') τ := by
        refine Fintype.sum_equiv (finCongr hp1.symm)
          (fun m ↦ aperiodicAutoCorr (fam m) τ)
          (fun m' ↦ aperiodicCrossCorr (CCol s₀ m') (CCol s₀ m') τ)
          fun m ↦ ?_
        rw [aperiodicAutoCorr_apply]
        exact aperiodicCrossCorr_congr hpCol.symm (fam m) (CCol s₀ ((finCongr hp1.symm) m))
          (fun β ↦ rfl) τ
      rw [hsumEquiv, hcc0]
    have hpmepr := pmepr_le_card_of_mem_isGolayComplementarySet hkPow hGCS hnorm ⟨0, hpPos⟩
    have hseq : fam ⟨0, hpPos⟩ =
        fun β : Fin (p ^ k) ↦ multiPathCode p q k r hpPos hqPos sz hsz π γ θ g s β I :=
      funext hfam0
    rwa [hseq] at hpmepr

end PaperLib.InformationTheory
