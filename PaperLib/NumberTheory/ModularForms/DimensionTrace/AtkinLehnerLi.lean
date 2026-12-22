module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Sign

import TauCeti.NumberTheory.ModularForms.Newforms.Associated

/-!
# Atkin–Lehner–Li Decompositions, Dimension Convolutions, and Sign-Pattern Traces

Formalization under standard Lean axioms of the Atkin–Lehner–Li oldform/newform direct-sum basis on
$S_k(\Gamma_0(N))$, divisor and Möbius-square dimension convolutions, normalized Atkin–Lehner
restrictions to $S_k^{\mathrm{new}}(\Gamma_0(N))$, squarefree old/new Atkin–Lehner trace
relations, and simultaneous Atkin–Lehner sign-pattern eigenspace decompositions and trace-dimension
convolutions.

## Main declarations

- `ModularForm.cuspFormsOldGamma0`, `ModularForm.cuspFormsNewGamma0`,
  `ModularForm.isCompl_cuspFormsOldGamma0_cuspFormsNewGamma0`,
  `ModularForm.cuspFormsNewGamma0EquivCharSpace`,
  `ModularForm.finrank_cuspFormsNewGamma0_eq_card_newform`,
  `ModularForm.finrank_cuspForm_gamma0_le_of_dvd`.
- `ModularForm.cuspFormsNewformBlock`, `ModularForm.finrank_cuspFormsNewformBlock`,
  `ModularForm.finite_divisorNewform`, `ModularForm.iSupIndep_cuspFormsNewformBlock`,
  `ModularForm.iSup_cuspFormsNewformBlock_eq_top`,
  `ModularForm.atkinLehnerLiBasis`, `ModularForm.finrank_cuspForm_gamma0_eq_sum_divisors`,
  `ModularForm.finrank_cuspFormsNewGamma0_eq_sum_moebius_sq`,
  `ModularForm.finrank_cuspFormsNewGamma0_rat_eq_sum_moebius_sq`.
- `ModularForm.isExactDivisor_of_dvd_of_squarefree`,
  `ModularForm.normalizedAtkinLehnerOperatorCusp_mem_cuspFormsOldGamma0`,
  `ModularForm.normalizedAtkinLehnerOperatorCusp_mem_cuspFormsNewGamma0`,
  `ModularForm.normalizedAtkinLehnerNewEnd`,
  `ModularForm.trace_normalizedAtkinLehnerOperatorCusp_eq_sum_new`,
  `ModularForm.trace_normalizedAtkinLehnerNewEnd_eq_sum_full`.
- `ModularForm.AtkinLehnerSignPattern`, `ModularForm.AtkinLehnerSignPattern.ofPrimeSigns`,
  `ModularForm.AtkinLehnerSignPattern.equivPrimeSigns`,
  `ModularForm.fintypeAtkinLehnerSignPattern`, `ModularForm.cuspFormsSignPattern`,
  `ModularForm.cuspFormsNewSignPattern`, `ModularForm.iSupIndep_cuspFormsSignPattern`,
  `ModularForm.iSup_cuspFormsSignPattern_eq_top`, `ModularForm.iSupIndep_cuspFormsNewSignPattern`,
  `ModularForm.iSup_cuspFormsNewSignPattern_eq`,
  `ModularForm.finrank_cuspFormsSignPattern_eq_sum_trace`,
  `ModularForm.finrank_cuspFormsNewSignPattern_eq_sum_trace`.

## References

* Erick Ross, *Dimension sequences of modular forms*, arXiv:2507.12340 (2025) (source licensed
  under CC BY 4.0).
-/

public section

namespace ModularForm

open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta MatrixGroups ModularForm
  TauCeti.ExactDivisor

/-! ### 1. Old and new subspaces on $S_k(\Gamma_0(N))$ -/

section OldNewGamma0

/-- The old subspace $S_k^{\mathrm{old}}(\Gamma_0(N)) \subseteq S_k(\Gamma_0(N))$ ($\bot$ at
$N = 0$). -/
noncomputable def cuspFormsOldGamma0 (N : ℕ) (k : ℤ) :
    Submodule ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :=
  if hN : N = 0 then ⊥ else
    have : NeZero N := ⟨hN⟩
    (TauCeti.cuspFormsOld N k).comap (CuspForm.restrictₗ k ℂ (Gamma1_map_le_Gamma0_map N))

/-- The new subspace $S_k^{\mathrm{new}}(\Gamma_0(N)) \subseteq S_k(\Gamma_0(N))$ ($\bot$ at
$N = 0$). -/
noncomputable def cuspFormsNewGamma0 (N : ℕ) (k : ℤ) :
    Submodule ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :=
  if hN : N = 0 then ⊥ else
    have : NeZero N := ⟨hN⟩
    (TauCeti.cuspFormsNew N k).comap (CuspForm.restrictₗ k ℂ (Gamma1_map_le_Gamma0_map N))

/-- Defining equation for `ModularForm.cuspFormsOldGamma0` at nonzero level $N$. -/
theorem cuspFormsOldGamma0_def (N : ℕ) [NeZero N] (k : ℤ) :
    cuspFormsOldGamma0 N k =
      (TauCeti.cuspFormsOld N k).comap (CuspForm.restrictₗ k ℂ (Gamma1_map_le_Gamma0_map N)) := by
  exact dite_eq_right (NeZero.ne N)

/-- Defining equation for `ModularForm.cuspFormsNewGamma0` at nonzero level $N$. -/
theorem cuspFormsNewGamma0_def (N : ℕ) [NeZero N] (k : ℤ) :
    cuspFormsNewGamma0 N k =
      (TauCeti.cuspFormsNew N k).comap (CuspForm.restrictₗ k ℂ (Gamma1_map_le_Gamma0_map N)) := by
  exact dite_eq_right (NeZero.ne N)

@[simp, grind =]
theorem cuspFormsOldGamma0_zero (k : ℤ) : cuspFormsOldGamma0 0 k = ⊥ := by exact dite_eq_left rfl

@[simp, grind =]
theorem cuspFormsNewGamma0_zero (k : ℤ) : cuspFormsNewGamma0 0 k = ⊥ := by exact dite_eq_left rfl

/-- Membership in `ModularForm.cuspFormsOldGamma0` ($N \neq 0$) via restriction to $\Gamma_1(N)$. -/
@[simp, grind =]
theorem mem_cuspFormsOldGamma0_iff {N : ℕ} [NeZero N] {k : ℤ}
    {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k} :
    f ∈ cuspFormsOldGamma0 N k ↔
      CuspForm.restrict (Gamma1_map_le_Gamma0_map N) f ∈ TauCeti.cuspFormsOld N k := by
  rw [cuspFormsOldGamma0_def, Submodule.mem_comap, CuspForm.restrictₗ_apply]

/-- Membership in `ModularForm.cuspFormsNewGamma0` ($N \neq 0$) via restriction to $\Gamma_1(N)$. -/
@[simp, grind =]
theorem mem_cuspFormsNewGamma0_iff {N : ℕ} [NeZero N] {k : ℤ}
    {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k} :
    f ∈ cuspFormsNewGamma0 N k ↔
      CuspForm.restrict (Gamma1_map_le_Gamma0_map N) f ∈ TauCeti.cuspFormsNew N k := by
  rw [cuspFormsNewGamma0_def, Submodule.mem_comap, CuspForm.restrictₗ_apply]

private lemma cuspForm_restrict_injective {G₁ G₂ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    (h : G₁ ≤ G₂) : Function.Injective (CuspForm.restrict (k := k) h) :=
  fun _ _ hfg ↦ DFunLike.coe_injective <| by
    simpa only [CuspForm.coe_restrict] using congrArg DFunLike.coe hfg

private lemma cuspForm_restrictₗ_injective {G₁ G₂ : Subgroup (GL (Fin 2) ℝ)} [G₁.HasDetOne]
    [G₂.HasDetOne] (h : G₁ ≤ G₂) (k : ℤ) : Function.Injective (CuspForm.restrictₗ k ℂ h) :=
  fun _ _ hfg ↦ cuspForm_restrict_injective h (by simpa only [CuspForm.restrictₗ_apply] using hfg)

/-- For $N \neq 0$, $S_k(\Gamma_0(N)) = S_k^{\mathrm{old}}(\Gamma_0(N)) \oplus
S_k^{\mathrm{new}}(\Gamma_0(N))$. -/
theorem isCompl_cuspFormsOldGamma0_cuspFormsNewGamma0 (N : ℕ) [NeZero N] (k : ℤ) :
    IsCompl (cuspFormsOldGamma0 N k) (cuspFormsNewGamma0 N k) := by
  refine ⟨Submodule.disjoint_def.mpr fun f hfo hfn ↦ ?_, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  · have h0 := (Submodule.disjoint_def.mp (TauCeti.disjoint_cuspFormsOld_cuspFormsNew N k)) _
      (mem_cuspFormsOldGamma0_iff.mp hfo) (mem_cuspFormsNewGamma0_iff.mp hfn)
    exact cuspForm_restrict_injective (Gamma1_map_le_Gamma0_map N) (h0.trans (by ext; simp))
  · rintro f -
    have hmem : CuspForm.restrict (Gamma1_map_le_Gamma0_map N) f ∈
        TauCeti.cuspFormsOld N k ⊓ TauCeti.cuspFormCharSpace k (1 : (ZMod N)ˣ →* ℂˣ) ⊔
          TauCeti.cuspFormsNew N k ⊓ TauCeti.cuspFormCharSpace k (1 : (ZMod N)ˣ →* ℂˣ) := by
      rw [TauCeti.sup_cuspFormsOld_cuspFormsNew_inf_cuspFormCharSpace]
      exact TauCeti.restrict_mem_cuspFormCharSpace_one f
    obtain ⟨o, ho, n, hn, hon⟩ := Submodule.mem_sup.mp hmem
    let e1 := TauCeti.cuspFormCharSpaceOneEquiv N k
    let o₀ := e1 ⟨o, ho.2⟩; let n₀ := e1 ⟨n, hn.2⟩
    have ho₀ : CuspForm.restrict (Gamma1_map_le_Gamma0_map N) o₀ = o :=
      (TauCeti.coe_cuspFormCharSpaceOneEquiv_symm_apply o₀).symm.trans
        (congrArg Subtype.val (e1.symm_apply_apply ⟨o, ho.2⟩))
    have hn₀ : CuspForm.restrict (Gamma1_map_le_Gamma0_map N) n₀ = n :=
      (TauCeti.coe_cuspFormCharSpaceOneEquiv_symm_apply n₀).symm.trans
        (congrArg Subtype.val (e1.symm_apply_apply ⟨n, hn.2⟩))
    have hf_eq : o₀ + n₀ = f := cuspForm_restrict_injective (Gamma1_map_le_Gamma0_map N) <| by
      have hadd : CuspForm.restrict (Gamma1_map_le_Gamma0_map N) (o₀ + n₀) =
          CuspForm.restrict (Gamma1_map_le_Gamma0_map N) o₀ +
            CuspForm.restrict (Gamma1_map_le_Gamma0_map N) n₀ := by ext; simp
      rw [hadd, ho₀, hn₀, hon]
    exact hf_eq ▸ Submodule.add_mem_sup (mem_cuspFormsOldGamma0_iff.mpr (ho₀ ▸ ho.1))
      (mem_cuspFormsNewGamma0_iff.mpr (hn₀ ▸ hn.1))

/-- Linear equivalence between $S_k^{\mathrm{new}}(\Gamma_0(N))$ and $S_k(N, 1)^{\mathrm{new}}$. -/
noncomputable def cuspFormsNewGamma0EquivCharSpace (N : ℕ) [NeZero N] (k : ℤ) :
    cuspFormsNewGamma0 N k ≃ₗ[ℂ]
      (TauCeti.cuspFormsNew N k).comap
        (TauCeti.cuspFormCharSpace k (1 : (ZMod N)ˣ →* ℂˣ)).subtype where
  toFun f := ⟨(TauCeti.cuspFormCharSpaceOneEquiv N k).symm f.val,
    by simpa [Submodule.mem_comap] using mem_cuspFormsNewGamma0_iff.mp f.property⟩
  map_add' f g := Subtype.ext (map_add _ f.val g.val)
  map_smul' c f := Subtype.ext (map_smul _ c f.val)
  invFun g := ⟨TauCeti.cuspFormCharSpaceOneEquiv N k g.val, by
    rw [mem_cuspFormsNewGamma0_iff, ← TauCeti.coe_cuspFormCharSpaceOneEquiv_symm_apply,
      LinearEquiv.symm_apply_apply]; exact g.property⟩
  left_inv f := Subtype.ext ((TauCeti.cuspFormCharSpaceOneEquiv N k).apply_symm_apply f.val)
  right_inv g := Subtype.ext ((TauCeti.cuspFormCharSpaceOneEquiv N k).symm_apply_apply g.val)

@[simp]
theorem coe_cuspFormsNewGamma0EquivCharSpace_symm_apply {N : ℕ} [NeZero N] {k : ℤ}
    (g : (TauCeti.cuspFormsNew N k).comap
      (TauCeti.cuspFormCharSpace k (1 : (ZMod N)ˣ →* ℂˣ)).subtype) :
    ((cuspFormsNewGamma0EquivCharSpace N k).symm g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) =
      TauCeti.cuspFormCharSpaceOneEquiv N k g.val := by rfl

/-- $\dim_{\mathbb{C}} S_k^{\mathrm{new}}(\Gamma_0(N))$ equals the number of trivial-nebentypus
primitive newforms of level $N$ and weight $k$. -/
theorem finrank_cuspFormsNewGamma0_eq_card_newform (N : ℕ) [NeZero N] (k : ℤ) :
    Module.finrank ℂ (cuspFormsNewGamma0 N k) =
      Nat.card {f : HeckeRing.GL2.Newform N k // f.χ = 1} :=
  (LinearEquiv.finrank_eq (cuspFormsNewGamma0EquivCharSpace N k)).trans
    (HeckeRing.GL2.Newform.finrank_cuspFormsNew_comap_cuspFormCharSpace (1 : (ZMod N)ˣ →* ℂˣ))

/-- At level $1$ there are no old cusp forms on $\Gamma_0(1)$. -/
@[simp]
theorem cuspFormsOldGamma0_one (k : ℤ) : cuspFormsOldGamma0 1 k = ⊥ := by
  rw [cuspFormsOldGamma0_def, TauCeti.cuspFormsOld_one]
  refine le_bot_iff.mp fun f hf ↦ ?_
  rw [Submodule.mem_comap, Submodule.mem_bot, CuspForm.restrictₗ_apply] at hf
  exact cuspForm_restrict_injective (Gamma1_map_le_Gamma0_map 1) (hf.trans (by ext; simp))

/-- At level $1$ every cusp form on $\Gamma_0(1)$ is new. -/
@[simp]
theorem cuspFormsNewGamma0_one (k : ℤ) : cuspFormsNewGamma0 1 k = ⊤ := by
  rw [cuspFormsNewGamma0_def, TauCeti.cuspFormsNew_one, Submodule.comap_top]

/-- At level $1$, $\dim_{\mathbb{C}} S_k^{\mathrm{new}}(\Gamma_0(1)) =
\dim_{\mathbb{C}} S_k(\Gamma_0(1))$. -/
theorem finrank_cuspFormsNewGamma0_one (k : ℤ) :
    Module.finrank ℂ (cuspFormsNewGamma0 1 k) =
      Module.finrank ℂ (CuspForm ((Gamma0 1).map (mapGL ℝ)) k) := by
  rw [cuspFormsNewGamma0_one, finrank_top]

/-- At odd weight $k$, the new subspace $S_k^{\mathrm{new}}(\Gamma_0(N))$ vanishes. -/
theorem cuspFormsNewGamma0_eq_bot_of_odd {N : ℕ} {k : ℤ} (hk : Odd k) :
    cuspFormsNewGamma0 N k = ⊥ := by
  refine le_bot_iff.mp fun f _ ↦ ?_
  have hinv : (⇑f : ℍ → ℂ) ∣[k] (-1 : SL(2, ℤ)) = ⇑f :=
    SlashInvariantFormClass.SL_slash_eq f (-1) CongruenceSubgroup.neg_one_mem_Gamma0
  obtain ⟨m, rfl⟩ := hk
  have hpow : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
    rw [zpow_add₀ (by norm_num), _root_.zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num,
      _root_.one_zpow, one_mul, zpow_one]
  rw [TauCeti.ModularForm.SL_slash_neg, SlashAction.slash_one, hpow, neg_one_smul] at hinv
  ext z; have hz : -(f z) = f z := congrFun hinv z; change f z = 0
  linear_combination -(1 / 2 : ℂ) * hz

/-- At nonpositive weight $k \le 0$, the new subspace $S_k^{\mathrm{new}}(\Gamma_0(N))$ vanishes. -/
theorem cuspFormsNewGamma0_eq_bot_of_nonpos {N : ℕ} {k : ℤ} (hk : k ≤ 0) :
    cuspFormsNewGamma0 N k = ⊥ := by
  rcases eq_or_ne N 0 with rfl | hN
  · exact cuspFormsNewGamma0_zero k
  · have : NeZero N := ⟨hN⟩
    refine le_bot_iff.mp fun f _ ↦ CuspForm.toModularFormₗ_injective ?_
    let 𝒢 := (Gamma0 N).map (mapGL ℝ)
    have hh : 0 < 𝒢.strictWidthInfty := TauCeti.Subgroup.strictWidthInfty_pos_of_finiteRelIndex
    have hper : 𝒢.strictWidthInfty ∈ 𝒢.strictPeriods := 𝒢.strictWidthInfty_mem_strictPeriods
    rw [map_zero]
    refine ModularForm.eq_of_coeff_eq_of_lt_sturmLength f.toModularFormₗ 0 fun i hi ↦ ?_
    have hlen : ModularForm.sturmLength 𝒢 k = 1 := by
      rw [ModularForm.sturmLength_def,
        Int.toNat_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hk (Nat.cast_nonneg _))]
    change i < ModularForm.sturmLength 𝒢 k at hi; rw [hlen] at hi; obtain rfl : i = 0 := by omega
    have hcoe : (⇑(f.toModularFormₗ) : ℍ → ℂ) = ⇑f := funext (CuspForm.toModularFormₗ_apply f)
    rw [hcoe, CuspFormClass.qExpansion_coeff_zero f hh hper,
      ← TauCeti.ModularForm.qExpansionLinearMap_apply hh hper (0 : ModularForm 𝒢 k),
      map_zero, map_zero]

/-- At nonpositive weight $k \le 0$, $\dim_{\mathbb{C}} S_k^{\mathrm{new}}(\Gamma_0(N)) = 0$. -/
theorem finrank_cuspFormsNewGamma0_eq_zero_of_nonpos {N : ℕ} {k : ℤ} (hk : k ≤ 0) :
    Module.finrank ℂ (cuspFormsNewGamma0 N k) = 0 := by
  rw [cuspFormsNewGamma0_eq_bot_of_nonpos hk, finrank_bot]

/-- Monotonicity of $\dim_{\mathbb{C}} S_k(\Gamma_0(M))$ along $M \mid N$ ($N \neq 0$). -/
theorem finrank_cuspForm_gamma0_le_of_dvd {M N : ℕ} [NeZero N] (hMN : M ∣ N) (k : ℤ) :
    Module.finrank ℂ (CuspForm ((Gamma0 M).map (mapGL ℝ)) k) ≤
      Module.finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :=
  LinearMap.finrank_le_finrank_of_injective
    (cuspForm_restrictₗ_injective (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd hMN)) k)

end OldNewGamma0

/-! ### 2. Atkin–Lehner–Li direct-sum basis and dimension convolutions -/

section AtkinLehnerLiBasis

/-- Level-raised vector $V_e g \in S_k(\Gamma_0(N))$ for $M \mid N$, trivial-nebentypus newform $g$
of level $M$, and $e \mid (N / M)$. -/
noncomputable def levelRaiseNewformGamma0 {N M : ℕ} [NeZero M] (hMN : M ∣ N) {k : ℤ}
    (g : HeckeRing.GL2.Newform M k) (hg : g.χ = 1) (e : (N / M).divisors) :
    CuspForm ((Gamma0 N).map (mapGL ℝ)) k :=
  have : NeZero e.val := ⟨(Nat.pos_of_mem_divisors e.property).ne'⟩
  TauCeti.CuspForm.levelRaise e.val
    (TauCeti.Gamma0_map_le_conjAct_scaleGL_of_dvd
      (mul_comm M e.val ▸ Nat.mul_dvd_of_dvd_div hMN (Nat.dvd_of_mem_divisors e.property)))
    (g.toCuspFormGamma0 hg)

@[simp]
theorem restrict_levelRaiseNewformGamma0 {N M : ℕ} [NeZero M] (hMN : M ∣ N) {k : ℤ}
    (g : HeckeRing.GL2.Newform M k) (hg : g.χ = 1) (e : (N / M).divisors) :
    have : NeZero e.val := ⟨(Nat.pos_of_mem_divisors e.property).ne'⟩
    CuspForm.restrict (Gamma1_map_le_Gamma0_map N) (levelRaiseNewformGamma0 hMN g hg e) =
      TauCeti.CuspForm.levelRaise e.val
        (TauCeti.Gamma1_map_le_conjAct_scaleGL_of_dvd
          (mul_comm M e.val ▸ Nat.mul_dvd_of_dvd_div hMN (Nat.dvd_of_mem_divisors e.property)))
        g.toCuspForm := by
  have : NeZero e.val :=
    ⟨(Nat.pos_of_mem_divisors e.property).ne'⟩; ext τ; simp [levelRaiseNewformGamma0]

/-- The oldform block $W_{(M, g)} = \mathrm{span}_{\mathbb{C}}\{V_e g : e \mid (N / M)\} \subseteq
S_k(\Gamma_0(N))$ generated by a primitive trivial-nebentypus newform $g$ of level $M \mid N$. -/
noncomputable def cuspFormsNewformBlock {N M : ℕ} [NeZero M] (hMN : M ∣ N) {k : ℤ}
    (g : HeckeRing.GL2.Newform M k) (hg : g.χ = 1) :
    Submodule ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :=
  Submodule.span ℂ (Set.range (levelRaiseNewformGamma0 hMN g hg))

/-- Defining equation for `ModularForm.cuspFormsNewformBlock`. -/
theorem cuspFormsNewformBlock_def {N M : ℕ} [NeZero M] (hMN : M ∣ N) {k : ℤ}
    (g : HeckeRing.GL2.Newform M k) (hg : g.χ = 1) :
    cuspFormsNewformBlock hMN g hg =
      Submodule.span ℂ (Set.range (levelRaiseNewformGamma0 hMN g hg)) := by rfl

/-- Linear independence of $\{V_e g : e \mid (N / M)\}$ for any primitive trivial-nebentypus
newform $g$ of level $M \mid N$. -/
theorem linearIndependent_levelRaiseNewformGamma0 {N M : ℕ} [NeZero M] (hMN : M ∣ N)
    {k : ℤ} (g : HeckeRing.GL2.Newform M k) (hg : g.χ = 1) :
    LinearIndependent ℂ (levelRaiseNewformGamma0 hMN g hg) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro c hc; by_contra! hne
  let S : Finset (N / M).divisors := Finset.univ.filter fun e ↦ c e ≠ 0
  obtain ⟨e₁, he₁⟩ := hne
  have hS : S.Nonempty := ⟨e₁, Finset.mem_filter.mpr ⟨Finset.mem_univ e₁, he₁⟩⟩
  let e₀ := S.min' hS
  have he₀_ne : c e₀ ≠ 0 := (Finset.mem_filter.mp (S.min'_mem hS)).2
  have he₀_pos : 0 < e₀.val := Nat.pos_of_mem_divisors e₀.property
  let ℓ :=
    CuspForm.qExpansionCoeffₗ one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N) k e₀.val ∘ₗ
    CuspForm.restrictₗ k ℂ (Gamma1_map_le_Gamma0_map N)
  have h0 : ℓ (∑ e, c e • levelRaiseNewformGamma0 hMN g hg e) = 0 := by rw [hc, map_zero]
  rw [map_sum] at h0
  have hterm : ∀ e : (N / M).divisors,
      ℓ (c e • levelRaiseNewformGamma0 hMN g hg e) = if e = e₀ then c e₀ else 0 := fun e ↦ by
    have : NeZero e.val := ⟨(Nat.pos_of_mem_divisors e.property).ne'⟩
    rw [map_smul, smul_eq_mul, LinearMap.comp_apply, CuspForm.restrictₗ_apply,
      restrict_levelRaiseNewformGamma0, CuspForm.qExpansionCoeffₗ_apply,
      TauCeti.CuspForm.qExpansion_levelRaise_coeff (TauCeti.one_mem_strictPeriods_Gamma1_map M)]
    by_cases hee₀ : e = e₀
    · subst hee₀; rw [ite_eq_left rfl, ite_eq_left dvd_rfl, Nat.div_self he₀_pos, g.isNorm, mul_one]
    · rw [ite_eq_right hee₀]
      by_cases hce : c e = 0
      · simp [hce]
      · have hlt : e₀.val < e.val := lt_of_le_of_ne
          (S.min'_le e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hce⟩))
          fun hval ↦ hee₀ (Subtype.ext hval.symm)
        rw [ite_eq_right fun hdvd ↦ (Nat.le_of_dvd he₀_pos hdvd).not_gt hlt, mul_zero]
  rw [Finset.sum_congr rfl fun e _ ↦ hterm e, Finset.sum_ite_eq' Finset.univ e₀] at h0
  exact he₀_ne (by simpa using h0)

/-- Basis $\{V_e g : e \mid (N / M)\}$ of the oldform block $W_{(M, g)}$. -/
noncomputable def cuspFormsNewformBlockBasis {N M : ℕ} [NeZero M] (hMN : M ∣ N)
    {k : ℤ} (g : HeckeRing.GL2.Newform M k) (hg : g.χ = 1) :
    Module.Basis (N / M).divisors ℂ (cuspFormsNewformBlock hMN g hg) :=
  Module.Basis.span (linearIndependent_levelRaiseNewformGamma0 hMN g hg)

@[simp]
theorem coe_cuspFormsNewformBlockBasis_apply {N M : ℕ} [NeZero M] (hMN : M ∣ N)
    {k : ℤ} (g : HeckeRing.GL2.Newform M k) (hg : g.χ = 1) (e : (N / M).divisors) :
    (cuspFormsNewformBlockBasis hMN g hg e : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) =
      levelRaiseNewformGamma0 hMN g hg e :=
  congrArg Subtype.val
    (Module.Basis.span_apply (linearIndependent_levelRaiseNewformGamma0 hMN g hg) e)

/-- Each oldform block $W_{(M, g)} \subseteq S_k(\Gamma_0(N))$ has dimension $d(N / M)$. -/
theorem finrank_cuspFormsNewformBlock {N M : ℕ} [NeZero M] (hMN : M ∣ N) {k : ℤ}
    (g : HeckeRing.GL2.Newform M k) (hg : g.χ = 1) :
    Module.finrank ℂ (cuspFormsNewformBlock hMN g hg) = (N / M).divisors.card := by
  rw [Module.finrank_eq_card_basis (cuspFormsNewformBlockBasis hMN g hg), Fintype.card_coe]

/-- Subtype of normalized primitive newforms of level $M \in N.\mathrm{divisors}$, weight $k$, and
trivial nebentypus. -/
abbrev DivisorNewform {N : ℕ} (M : N.divisors) (k : ℤ) : Type :=
  let _ : NeZero M.val := ⟨(Nat.pos_of_mem_divisors M.property).ne'⟩
  {f : HeckeRing.GL2.Newform M.val k // f.χ = 1}

/-- The set of normalized primitive trivial-nebentypus newforms of divisor level $M$ and weight
$k$ is finite. -/
theorem finite_divisorNewform {N : ℕ} (M : N.divisors) (k : ℤ) : Finite (DivisorNewform M k) := by
  let _ : NeZero M.val := ⟨(Nat.pos_of_mem_divisors M.property).ne'⟩; infer_instance

/-- Index type parametrizing primitive trivial-nebentypus newform blocks at level $N$. -/
abbrev NewformBlockIndex (N : ℕ) (k : ℤ) : Type := Σ M : N.divisors, DivisorNewform M k

/-- Block submodule $W_{(M, g)}$ indexed by `NewformBlockIndex N k`. -/
noncomputable abbrev cuspFormsNewformBlockOfIndex {N : ℕ} (k : ℤ)
    (j : NewformBlockIndex N k) : Submodule ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :=
  let _ : NeZero j.1.val := ⟨(Nat.pos_of_mem_divisors j.1.property).ne'⟩
  cuspFormsNewformBlock (Nat.dvd_of_mem_divisors j.1.property) j.2.val j.2.property

/-- The family of oldform blocks $\{W_{(M, g)}\}$ in $S_k(\Gamma_0(N))$ is independent. -/
theorem iSupIndep_cuspFormsNewformBlock (N : ℕ) [NeZero N] (k : ℤ) :
    iSupIndep (cuspFormsNewformBlockOfIndex (N := N) k) := by
  let res := CuspForm.restrictₗ k ℂ (Gamma1_map_le_Gamma0_map N)
  let ι := {p : ℕ // p.Prime ∧ Nat.Coprime p N}
  let T : ι → Module.End ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
    fun p ↦ HeckeRing.GL2.heckeTCuspNat k p.val (_hn := ⟨p.property.1.ne_zero⟩)
  let eig : NewformBlockIndex N k → ι → ℂ := fun j p ↦
    let _ : NeZero j.1.val := ⟨(Nat.pos_of_mem_divisors j.1.property).ne'⟩
    j.2.val.eigenvalue ⟨p.val,
      p.property.1.pos⟩ (p.property.2.coprime_dvd_right (Nat.dvd_of_mem_divisors j.1.property))
  have heig_inj : Function.Injective eig := by
    rintro ⟨M₁, g₁, hg₁⟩ ⟨M₂, g₂, hg₂⟩ h
    let _ : NeZero M₁.val := ⟨(Nat.pos_of_mem_divisors M₁.property).ne'⟩
    let _ : NeZero M₂.val := ⟨(Nat.pos_of_mem_divisors M₂.property).ne'⟩
    have hM₁ : M₁.val ∣ N := Nat.dvd_of_mem_divisors M₁.property
    have hM₂ : M₂.val ∣ N := Nat.dvd_of_mem_divisors M₂.property
    have hχ₁ : g₁.χ.comp (ZMod.unitsMap hM₁) = (1 : (ZMod N)ˣ →* ℂˣ) := by rw [hg₁]; ext; simp
    have hχ₂ : g₂.χ.comp (ZMod.unitsMap hM₂) = (1 : (ZMod N)ˣ →* ℂˣ) := by rw [hg₂]; ext; simp
    obtain ⟨hMeq, hcoe⟩ := HeckeRing.GL2.Newform.level_eq_and_coe_eq_of_comp_unitsMap_eq
      g₁ g₂ hM₁ hM₂ hχ₁ hχ₂ (S := ∅) fun p hp hpN _ ↦ congrFun h ⟨p, hp, hpN⟩
    obtain rfl : M₁ = M₂ := Subtype.ext hMeq
    have hg_eq : g₁ = g₂ := HeckeRing.GL2.Newform.ext (DFunLike.coe_injective hcoe)
    subst hg_eq; rfl
  have hle : ∀ j : NewformBlockIndex N k,
      (cuspFormsNewformBlockOfIndex k j).map res ≤ ⨅ p : ι, (T p).eigenspace (eig j p) := by
    intro j; let _ : NeZero j.1.val := ⟨(Nat.pos_of_mem_divisors j.1.property).ne'⟩
    rw [cuspFormsNewformBlockOfIndex, cuspFormsNewformBlock_def, Submodule.map_span,
      Submodule.span_le]
    rintro _ ⟨_, ⟨e, rfl⟩, rfl⟩; have : NeZero e.val := ⟨(Nat.pos_of_mem_divisors e.property).ne'⟩
    refine (Submodule.mem_iInf _).mpr fun p ↦ Module.End.mem_eigenspace_iff.mpr ?_
    rw [CuspForm.restrictₗ_apply, restrict_levelRaiseNewformGamma0]
    exact j.2.val.heckeTCuspNat_levelRaise_eq_eigenvalue_smul
      (mul_comm j.1.val e.val ▸ Nat.mul_dvd_of_dvd_div
        (Nat.dvd_of_mem_divisors j.1.property) (Nat.dvd_of_mem_divisors e.property))
      p.property.1 p.property.2
  have hind_map : iSupIndep fun j ↦ (cuspFormsNewformBlockOfIndex k j).map res :=
    ((TauCeti.iSupIndep_iInf_eigenspace T).comp heig_inj).mono hle
  rw [iSupIndep_def] at hind_map ⊢; intro j; rw [Submodule.disjoint_def]; intro x hxj hxsup
  have heq : (⨆ i ≠ j, cuspFormsNewformBlockOfIndex k i).map res =
      ⨆ i ≠ j, (cuspFormsNewformBlockOfIndex k i).map res := by simp_rw [Submodule.map_iSup]
  have h0 := (Submodule.disjoint_def.mp (hind_map j)) (res x) (Submodule.mem_map_of_mem hxj)
    (heq ▸ Submodule.mem_map_of_mem hxsup)
  exact cuspForm_restrictₗ_injective (Gamma1_map_le_Gamma0_map N) k (h0.trans (map_zero res).symm)

/-- The oldform blocks $\{W_{(M, g)}\}$ span $S_k(\Gamma_0(N))$. -/
theorem iSup_cuspFormsNewformBlock_eq_top (N : ℕ) [NeZero N] (k : ℤ) :
    ⨆ j : NewformBlockIndex N k, cuspFormsNewformBlockOfIndex k j = ⊤ := by
  refine eq_top_iff.mpr fun f _ ↦ ?_
  obtain ⟨I, b, hI, -, -, hb⟩ :=
    HeckeRing.GL2.exists_peterssonOrthonormalBasis_eigenformAwayFromLevel k (1 : (ZMod N)ˣ →* ℂˣ)
  let _ : Fintype I := Fintype.ofFinite I
  let e1 := TauCeti.cuspFormCharSpaceOneEquiv N k; let F₀ := e1.symm f
  have hf_sum : f = ∑ i : I, b.repr F₀ i • e1 (b i) :=
    calc f = e1 F₀ := (e1.apply_symm_apply f).symm
      _ = e1 (∑ i : I, b.repr F₀ i • b i) := by rw [b.sum_repr F₀]
      _ = ∑ i : I, b.repr F₀ i • e1 (b i) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  rw [hf_sum]; refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  obtain ⟨E, hEχ, hEcoe⟩ := hb i
  obtain ⟨M, _, hM, g, hgχ, -, hspan, -⟩ := E.exists_newform_mem_span_levelRaise
  have hg1 : g.χ = 1 := (MonoidHom.cancel_right (ZMod.unitsMap_surjective hM)).mp <| by
    rw [hgχ, hEχ]; ext; simp
  let j : NewformBlockIndex N k := ⟨⟨M, Nat.mem_divisors.mpr ⟨hM, NeZero.ne N⟩⟩, ⟨g, hg1⟩⟩
  refine Submodule.mem_iSup_of_mem j ?_
  let res := CuspForm.restrictₗ k ℂ (Gamma1_map_le_Gamma0_map N)
  have hsub : Submodule.span ℂ {G : CuspForm ((Gamma1 N).map (mapGL ℝ)) k |
      ∃ (d : ℕ) (_ : NeZero d) (h : d * M ∣ N),
        TauCeti.CuspForm.levelRaise d (TauCeti.Gamma1_map_le_conjAct_scaleGL_of_dvd h)
          g.toCuspForm = G} ≤ (cuspFormsNewformBlockOfIndex k j).map res := by
    refine Submodule.span_le.mpr fun _ ⟨e, _, heM, hG⟩ ↦ ?_; subst hG
    let e_sub : (N / M).divisors := ⟨e, Nat.mem_divisors.mpr
      ⟨Nat.dvd_div_of_mul_dvd (mul_comm e M ▸ heM),
        (Nat.div_ne_zero_iff_of_dvd hM).mpr ⟨NeZero.ne N, NeZero.ne M⟩⟩⟩
    exact ⟨levelRaiseNewformGamma0 hM g hg1 e_sub, Submodule.subset_span ⟨e_sub, rfl⟩,
      by rw [CuspForm.restrictₗ_apply, restrict_levelRaiseNewformGamma0 hM g hg1 e_sub]⟩
  obtain ⟨w, hw, hw_eq⟩ := hsub (hEcoe ▸ hspan)
  have hres_bi : res (e1 (b i)) = (b i).val := by
    rw [CuspForm.restrictₗ_apply]
    exact (TauCeti.coe_cuspFormCharSpaceOneEquiv_symm_apply (e1 (b i))).symm.trans
      (congrArg Subtype.val (e1.symm_apply_apply (b i)))
  exact cuspForm_restrictₗ_injective (Gamma1_map_le_Gamma0_map N) k (hw_eq.trans hres_bi.symm) ▸ hw

private lemma isInternal_cuspFormsNewformBlock (N : ℕ) [NeZero N] (k : ℤ)
    [DecidableEq (NewformBlockIndex N k)] :
    DirectSum.IsInternal (cuspFormsNewformBlockOfIndex (N := N) k) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨iSupIndep_cuspFormsNewformBlock N k, iSup_cuspFormsNewformBlock_eq_top N k⟩

/-- Collected Atkin–Lehner–Li basis of $S_k(\Gamma_0(N))$. -/
noncomputable def atkinLehnerLiBasis (N : ℕ) [NeZero N] (k : ℤ) :
    Module.Basis (Σ j : NewformBlockIndex N k, (N / j.1.val).divisors) ℂ
      (CuspForm ((Gamma0 N).map (mapGL ℝ)) k) := by
  classical
  exact (isInternal_cuspFormsNewformBlock N k).collectedBasis fun j ↦
    let _ : NeZero j.1.val := ⟨(Nat.pos_of_mem_divisors j.1.property).ne'⟩
    cuspFormsNewformBlockBasis (Nat.dvd_of_mem_divisors j.1.property) j.2.val j.2.property

@[simp]
theorem atkinLehnerLiBasis_apply {N : ℕ} [NeZero N] (k : ℤ)
    (idx : Σ j : NewformBlockIndex N k, (N / j.1.val).divisors) :
    atkinLehnerLiBasis N k idx =
      (let _ : NeZero idx.1.1.val := ⟨(Nat.pos_of_mem_divisors idx.1.1.property).ne'⟩
       levelRaiseNewformGamma0 (Nat.dvd_of_mem_divisors idx.1.1.property)
         idx.1.2.val idx.1.2.property idx.2) := by
  classical
  let _ : NeZero idx.1.1.val := ⟨(Nat.pos_of_mem_divisors idx.1.1.property).ne'⟩
  rw [atkinLehnerLiBasis, DirectSum.IsInternal.collectedBasis_coe]
  exact coe_cuspFormsNewformBlockBasis_apply _ _ _ _

/-- **Atkin–Lehner–Li dimension convolution**: $\dim S_k(\Gamma_0(N)) =
\sum_{M \mid N} d(N / M)\,\dim S_k^{\mathrm{new}}(\Gamma_0(M))$. -/
theorem finrank_cuspForm_gamma0_eq_sum_divisors (N : ℕ) [NeZero N] (k : ℤ) :
    Module.finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k) =
      ∑ M ∈ N.divisors, (N / M).divisors.card * Module.finrank ℂ (cuspFormsNewGamma0 M k) := by
  classical
  let _ : ∀ M : N.divisors, Fintype (DivisorNewform M k) := fun M ↦
    let _ : NeZero M.val := ⟨(Nat.pos_of_mem_divisors M.property).ne'⟩; Fintype.ofFinite _
  rw [Module.finrank_eq_card_basis (atkinLehnerLiBasis N k), Fintype.card_sigma,
    Fintype.sum_sigma, ← Finset.sum_attach N.divisors]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  have : NeZero M.val := ⟨(Nat.pos_of_mem_divisors M.property).ne'⟩
  have hcard : Fintype.card (DivisorNewform M k) =
    Module.finrank ℂ (cuspFormsNewGamma0 M.val k) := by
    rw [finrank_cuspFormsNewGamma0_eq_card_newform M.val k, ← Nat.card_eq_fintype_card]
  simp [Fintype.card_coe, Finset.card_univ, hcard, mul_comm]

/-- Multiplicativity of the Dirichlet square $\beta = \mu * \mu$. -/
theorem isMultiplicative_moebius_sq :
    (ArithmeticFunction.moebius * ArithmeticFunction.moebius).IsMultiplicative := by
  have hμ : ArithmeticFunction.moebius.IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_moebius
  exact hμ.mul hμ

/-- Prime-power values of $\beta = \mu * \mu$: $1$, $-2$, $1$, and $0$ for $r \ge 3$. -/
theorem moebius_sq_apply_prime_pow {p r : ℕ} (hp : p.Prime) :
    (ArithmeticFunction.moebius * ArithmeticFunction.moebius) (p ^ r) =
      if r = 0 then 1 else if r = 1 then -2 else if r = 2 then 1 else 0 := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal fun x y ↦ μ x * μ y, Nat.sum_divisors_prime_pow hp,
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hp.pos]]
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ 3 ≤ r by omega) with rfl | rfl | rfl | hr3
  · simp
  · rw [show Finset.range 2 = {0, 1} by decide]; simp [ArithmeticFunction.moebius_apply_prime hp]
  · rw [show Finset.range 3 = {0, 1, 2} by decide]
    simp [ArithmeticFunction.moebius_apply_prime hp,
      ArithmeticFunction.moebius_apply_prime_pow hp (by decide : (2 : ℕ) ≠ 0)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rcases (show 2 ≤ i ∨ 2 ≤ r - i by omega) with h2 | h2
    · rw [ArithmeticFunction.moebius_apply_prime_pow (k := i) hp (by omega),
        ite_eq_right (by omega), zero_mul]
    · rw [ArithmeticFunction.moebius_apply_prime_pow (k := r - i) hp (by omega),
        ite_eq_right (by omega), mul_zero]

private lemma zeta_sq_apply_of_ne_zero {d : ℕ} (hd : d ≠ 0) :
    ((ζ : ArithmeticFunction ℤ) * (ζ : ArithmeticFunction ℤ)) d = (d.divisors.card : ℤ) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal'
    fun x y ↦ (ζ : ArithmeticFunction ℤ) x * (ζ : ArithmeticFunction ℤ) y]
  have h1 : ∀ e ∈ d.divisors,
      (ζ : ArithmeticFunction ℤ) (d / e) * (ζ : ArithmeticFunction ℤ) e = 1 := fun e he ↦ by
    have he0 : e ≠ 0 := (Nat.pos_of_mem_divisors he).ne'
    have hde0 : d / e ≠ 0 :=
      (Nat.div_ne_zero_iff_of_dvd (Nat.dvd_of_mem_divisors he)).mpr ⟨hd, he0⟩
    simp [ArithmeticFunction.zeta_apply_ne hde0, ArithmeticFunction.zeta_apply_ne he0]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_one]

/-- **Atkin–Lehner–Li Möbius-square newspace dimension formula** over $\mathbb{Z}$. -/
theorem finrank_cuspFormsNewGamma0_eq_sum_moebius_sq (N : ℕ) [NeZero N] (k : ℤ) :
    (Module.finrank ℂ (cuspFormsNewGamma0 N k) : ℤ) =
      ∑ M ∈ N.divisors,
        (ArithmeticFunction.moebius * ArithmeticFunction.moebius) (N / M) *
          (Module.finrank ℂ (CuspForm ((Gamma0 M).map (mapGL ℝ)) k) : ℤ) := by
  let F : ArithmeticFunction ℤ :=
    ⟨fun m ↦ if m = 0 then 0 else (Module.finrank ℂ (CuspForm ((Gamma0 m).map (mapGL ℝ)) k) : ℤ),
      rfl⟩
  let G : ArithmeticFunction ℤ :=
    ⟨fun m ↦ if m = 0 then 0 else (Module.finrank ℂ (cuspFormsNewGamma0 m k) : ℤ), rfl⟩
  have hFG : F = ((ζ : ArithmeticFunction ℤ) * (ζ : ArithmeticFunction ℤ)) * G := by
    ext n; rcases eq_or_ne n 0 with rfl | hn
    · simp
    have : NeZero n := ⟨hn⟩
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal' fun x y ↦ ((ζ : ArithmeticFunction ℤ) * ζ) x * G y]
    change (if n = 0 then (0 : ℤ) else _) = _
    rw [ite_eq_right hn, finrank_cuspForm_gamma0_eq_sum_divisors n k, Nat.cast_sum]
    refine Finset.sum_congr rfl fun M hM ↦ ?_
    have hM0 : M ≠ 0 := (Nat.pos_of_mem_divisors hM).ne'
    rw [zeta_sq_apply_of_ne_zero
      ((Nat.div_ne_zero_iff_of_dvd (Nat.dvd_of_mem_divisors hM)).mpr ⟨hn, hM0⟩)]
    change _ = _ * (if M = 0 then (0 : ℤ) else _); rw [ite_eq_right hM0, Nat.cast_mul]
  have hGF : G = (ArithmeticFunction.moebius * ArithmeticFunction.moebius) * F :=
    calc G = ((μ * (ζ : ArithmeticFunction ℤ)) * (μ * (ζ : ArithmeticFunction ℤ))) * G := by
            rw [ArithmeticFunction.moebius_mul_coe_zeta, one_mul, one_mul]
      _ = (μ * μ) * (((ζ : ArithmeticFunction ℤ) * (ζ : ArithmeticFunction ℤ)) * G) := by ring
      _ = (μ * μ) * F := by rw [← hFG]
  have hN := congrArg (fun h : ArithmeticFunction ℤ ↦ h N) hGF
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' fun x y ↦ (μ * μ) x * F y] at hN
  change (if N = 0 then (0 : ℤ) else _) = _ at hN; rw [ite_eq_right (NeZero.ne N)] at hN
  refine hN.trans (Finset.sum_congr rfl fun M hM ↦ ?_)
  change _ * (if M = 0 then (0 : ℤ) else _) = _
  rw [ite_eq_right (Nat.pos_of_mem_divisors hM).ne']

/-- Rational-cast form of `ModularForm.finrank_cuspFormsNewGamma0_eq_sum_moebius_sq`. -/
theorem finrank_cuspFormsNewGamma0_rat_eq_sum_moebius_sq (N : ℕ) [NeZero N] (k : ℤ) :
    (Module.finrank ℂ (cuspFormsNewGamma0 N k) : ℚ) =
      ∑ M ∈ N.divisors,
        (((ArithmeticFunction.moebius * ArithmeticFunction.moebius : ArithmeticFunction ℤ)
            (N / M)) : ℚ) *
          (Module.finrank ℂ (CuspForm ((Gamma0 M).map (mapGL ℝ)) k) : ℚ) := by
  exact_mod_cast finrank_cuspFormsNewGamma0_eq_sum_moebius_sq N k

end AtkinLehnerLiBasis

/-! ### 3. Atkin–Lehner action on old/new subspaces and squarefree trace relations -/

section AtkinLehnerNewTrace

/-- At squarefree level $N$, every divisor $d \mid N$ is an exact divisor $d \parallel N$. -/
theorem isExactDivisor_of_dvd_of_squarefree {N d : ℕ} (hsq : Squarefree N) (hd : d ∣ N) : d ∥ N :=
  ⟨hd, Nat.coprime_of_squarefree_mul ((Nat.mul_div_cancel' hd).symm ▸ hsq)⟩

/-- Normalized Atkin–Lehner operators $\mathcal{W}_d$ preserve $S_k^{\mathrm{old}}(\Gamma_0(N))$. -/
theorem normalizedAtkinLehnerOperatorCusp_mem_cuspFormsOldGamma0 {N d : ℕ} (hd : d ∥ N) {k : ℤ}
    {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormsOldGamma0 N k) :
    hd.normalizedAtkinLehnerOperatorCusp k f ∈ cuspFormsOldGamma0 N k := by
  rcases eq_or_ne N 0 with rfl | hN
  · rw [cuspFormsOldGamma0_zero, Submodule.mem_bot] at hf ⊢; rw [hf, map_zero]
  · have : NeZero N := ⟨hN⟩; rw [mem_cuspFormsOldGamma0_iff] at hf ⊢
    exact hd.restrict_normalizedAtkinLehnerOperatorCusp_mem_cuspFormsOld hf

/-- Normalized Atkin–Lehner operators $\mathcal{W}_d$ preserve $S_k^{\mathrm{new}}(\Gamma_0(N))$. -/
theorem normalizedAtkinLehnerOperatorCusp_mem_cuspFormsNewGamma0 {N d : ℕ} (hd : d ∥ N) {k : ℤ}
    {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormsNewGamma0 N k) :
    hd.normalizedAtkinLehnerOperatorCusp k f ∈ cuspFormsNewGamma0 N k := by
  rcases eq_or_ne N 0 with rfl | hN
  · rw [cuspFormsNewGamma0_zero, Submodule.mem_bot] at hf ⊢; rw [hf, map_zero]
  · have : NeZero N := ⟨hN⟩; rw [mem_cuspFormsNewGamma0_iff] at hf ⊢
    exact hd.restrict_normalizedAtkinLehnerOperatorCusp_mem_cuspFormsNew hf

/-- The normalized Atkin–Lehner endomorphism $\mathcal{W}_d$ on
$S_k^{\mathrm{new}}(\Gamma_0(N))$. -/
noncomputable def normalizedAtkinLehnerNewEnd {N d : ℕ} (hd : d ∥ N) (k : ℤ) :
    Module.End ℂ (cuspFormsNewGamma0 N k) :=
  (hd.normalizedAtkinLehnerOperatorCusp k).restrict fun _ hf ↦
    normalizedAtkinLehnerOperatorCusp_mem_cuspFormsNewGamma0 hd hf

/-- Defining equation for `ModularForm.normalizedAtkinLehnerNewEnd`. -/
theorem normalizedAtkinLehnerNewEnd_def {N d : ℕ} (hd : d ∥ N) (k : ℤ) :
    normalizedAtkinLehnerNewEnd hd k =
      (hd.normalizedAtkinLehnerOperatorCusp k).restrict fun _ hf ↦
        normalizedAtkinLehnerOperatorCusp_mem_cuspFormsNewGamma0 hd hf := by rfl

@[simp, grind =]
theorem coe_normalizedAtkinLehnerNewEnd_apply {N d : ℕ} (hd : d ∥ N) (k : ℤ)
    (f : cuspFormsNewGamma0 N k) :
    (normalizedAtkinLehnerNewEnd hd k f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) =
      hd.normalizedAtkinLehnerOperatorCusp k f.val := by rfl

/-- $\mathcal{W}_d$ is an involution on $S_k^{\mathrm{new}}(\Gamma_0(N))$. -/
theorem normalizedAtkinLehnerNewEnd_involutive {N d : ℕ} (hd : d ∥ N) (k : ℤ) :
    Function.Involutive (normalizedAtkinLehnerNewEnd hd k) := fun _ ↦ Subtype.ext (by simp)

@[simp]
theorem normalizedAtkinLehnerNewEnd_self_apply {N d : ℕ} (hd : d ∥ N) (k : ℤ)
    (f : cuspFormsNewGamma0 N k) :
    normalizedAtkinLehnerNewEnd hd k (normalizedAtkinLehnerNewEnd hd k f) = f :=
  normalizedAtkinLehnerNewEnd_involutive hd k f

/-- At $d = 1$, $\mathcal{W}_1$ restricts to the identity on $S_k^{\mathrm{new}}(\Gamma_0(N))$. -/
@[simp]
theorem normalizedAtkinLehnerNewEnd_one {N : ℕ} (h1 : 1 ∥ N) (k : ℤ) :
    normalizedAtkinLehnerNewEnd h1 k = LinearMap.id := by ext; simp

/-- At $d = 1$, $\mathrm{Tr}_{S_k^{\mathrm{new}}(\Gamma_0(N))}(\mathcal{W}_1) =
\dim_{\mathbb{C}} S_k^{\mathrm{new}}(\Gamma_0(N))$. -/
theorem trace_normalizedAtkinLehnerNewEnd_one (N : ℕ) (h1 : 1 ∥ N) (k : ℤ) :
    LinearMap.trace ℂ (cuspFormsNewGamma0 N k) (normalizedAtkinLehnerNewEnd h1 k) =
      (Module.finrank ℂ (cuspFormsNewGamma0 N k) : ℂ) := by
  rw [normalizedAtkinLehnerNewEnd_one]
  by_cases hfin : Module.Finite ℂ (cuspFormsNewGamma0 N k)
  · exact LinearMap.trace_id ℂ (cuspFormsNewGamma0 N k)
  · classical
    have hno : ¬ ∃ s : Finset (cuspFormsNewGamma0 N k),
        Nonempty (Module.Basis s ℂ (cuspFormsNewGamma0 N k)) :=
      fun ⟨_, ⟨b⟩⟩ ↦ hfin (Module.Finite.of_basis b)
    rw [Module.finrank_of_not_finite hfin, Nat.cast_zero, LinearMap.trace, dite_eq_right hno,
      LinearMap.zero_apply]

private lemma trace_normalizedAtkinLehnerNewEnd_eq_sum_signs {N Q : ℕ} (M : N.divisors)
    (hQ : Q ∥ M.val) (k : ℤ) [Fintype (DivisorNewform M k)] :
    let _ : NeZero M.val := ⟨(Nat.pos_of_mem_divisors M.property).ne'⟩
    LinearMap.trace ℂ (cuspFormsNewGamma0 M.val k) (normalizedAtkinLehnerNewEnd hQ k) =
      ∑ g : DivisorNewform M k, g.val.atkinLehnerSign g.property hQ := by
  classical
  let _ : NeZero M.val := ⟨(Nat.pos_of_mem_divisors M.property).ne'⟩
  let b := (HeckeRing.GL2.Newform.basisCharSpace M.val k (1 : (ZMod M.val)ˣ →* ℂˣ)).map
    (cuspFormsNewGamma0EquivCharSpace M.val k).symm
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hb_coe : (b g : CuspForm ((Gamma0 M.val).map (mapGL ℝ)) k) =
    g.val.toCuspFormGamma0 g.property := by
    apply DFunLike.coe_injective; dsimp only [b]
    rw [Module.Basis.map_apply, coe_cuspFormsNewGamma0EquivCharSpace_symm_apply,
      TauCeti.coe_cuspFormCharSpaceOneEquiv_apply,
      HeckeRing.GL2.Newform.coe_coe_basisCharSpace_apply,
      HeckeRing.GL2.Newform.coe_toCuspFormGamma0]
  have heig : normalizedAtkinLehnerNewEnd hQ k (b g) =
    g.val.atkinLehnerSign g.property hQ • b g := by
    apply Subtype.ext
    rw [coe_normalizedAtkinLehnerNewEnd_apply, Submodule.coe_smul, hb_coe,
      g.val.normalizedAtkinLehnerOperatorCusp_toCuspFormGamma0_eq_atkinLehnerSign_smul g.property
        hQ]
  simp [LinearMap.toMatrix_apply, Matrix.diag, heig]

private lemma card_divisors_eq_two_pow_of_squarefree {m : ℕ} (hm : Squarefree m) :
    m.divisors.card = 2 ^ m.primeFactors.card := by
  have hm0 : m ≠ 0 := hm.ne_zero
  rw [Nat.card_divisors hm0, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hm0
    (Nat.dvd_of_mem_primeFactors hp)
  have hle := (Nat.squarefree_iff_factorization_le_one hm0).mp hm p
  omega

private lemma atkinLehner_apply_levelRaiseNewformGamma0 {N Q M : ℕ} [NeZero N] [NeZero M]
    (hsq : Squarefree N) (hQ : Q ∥ N) (hMN : M ∣ N) {k : ℤ} (g : HeckeRing.GL2.Newform M k)
    (hg : g.χ = 1) (e : (N / M).divisors) :
    ∃ (e' : (N / M).divisors) (c : ℂ),
      hQ.normalizedAtkinLehnerOperatorCusp k (levelRaiseNewformGamma0 hMN g hg e) =
        c • levelRaiseNewformGamma0 hMN g hg e' ∧
      (¬ Q ∣ M → e' ≠ e) ∧
      (∀ hQM : Q ∣ M, e' = e ∧
        c = g.atkinLehnerSign hg
          (isExactDivisor_of_dvd_of_squarefree (hsq.squarefree_of_dvd hMN) hQM)) := by
  have hMN_div0 : N / M ≠ 0 := (Nat.div_ne_zero_iff_of_dvd hMN).mpr ⟨NeZero.ne N, NeZero.ne M⟩
  have he_dvd : e.val ∣ N / M := Nat.dvd_of_mem_divisors e.property
  have : NeZero e.val := ⟨(Nat.pos_of_mem_divisors e.property).ne'⟩
  let R := N / Q; have hQR_mul : Q * R = N := Nat.mul_div_cancel' hQ.dvd
  let Q₁ := M.gcd Q; let M' := M.gcd R
  have hM_eq : M = Q₁ * M' := by rw [← hQ.coprime.gcd_mul M, hQR_mul, Nat.gcd_eq_left hMN]
  have h₁ : Q₁ ∥ M :=
    isExactDivisor_of_dvd_of_squarefree (hsq.squarefree_of_dvd hMN) (Nat.gcd_dvd_left M Q)
  let d₀ := Q / Q₁; let R₀ := R / M'
  have hQd₀ : d₀ * Q₁ = Q := Nat.div_mul_cancel (Nat.gcd_dvd_right M Q)
  have hRR₀ : R₀ * M' = R := Nat.div_mul_cancel (Nat.gcd_dvd_right M R)
  have hd₀R₀ : Nat.Coprime d₀ R₀ :=
    (hQ.coprime.coprime_dvd_left ⟨Q₁, hQd₀.symm⟩).coprime_dvd_right ⟨M', hRR₀.symm⟩
  have hNM_eq : N / M = d₀ * R₀ := Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne M)) <|
    by calc N = (d₀ * Q₁) * (R₀ * M') := by rw [hQd₀, hRR₀, hQR_mul]
          _ = (d₀ * R₀) * M := by rw [hM_eq]; ring
  let d₁ := e.val.gcd d₀; let e₁ := d₀ / d₁; let d₂ := e.val.gcd R₀; let e₂ := R₀ / d₂
  have hd₁e₁ : d₁ * e₁ = d₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_right e.val d₀)
  have he_eq : e.val = d₁ * d₂ := by rw [← hd₀R₀.gcd_mul e.val, ← hNM_eq, Nat.gcd_eq_left he_dvd]
  have hQ_eq : Q = d₁ * e₁ * Q₁ := by rw [hd₁e₁, hQd₀]
  have hN_eq : N = Q * (d₂ * e₂ * M') := by
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right e.val R₀), hRR₀, hQR_mul]
  have he'_dvd : e₁ * d₂ ∣ N / M :=
    hNM_eq ▸ mul_dvd_mul ⟨d₁, by rw [← hd₁e₁, mul_comm]⟩ (Nat.gcd_dvd_right e.val R₀)
  let e' : (N / M).divisors := ⟨e₁ * d₂, Nat.mem_divisors.mpr ⟨he'_dvd, hMN_div0⟩⟩
  have : NeZero e'.val := ⟨(Nat.pos_of_mem_divisors e'.property).ne'⟩
  have hinter := hQ.normalizedAtkinLehnerOperatorCusp_levelRaise (k := k) h₁ hQ_eq hN_eq hM_eq
    he_eq (rfl : e'.val = e₁ * d₂) (g.toCuspFormGamma0 hg)
  rw [g.normalizedAtkinLehnerOperatorCusp_toCuspFormGamma0_eq_atkinLehnerSign_smul hg h₁] at hinter
  have hlr_smul : ∀ {hsub}, TauCeti.CuspForm.levelRaise e'.val hsub
      (g.atkinLehnerSign hg h₁ • g.toCuspFormGamma0 hg) =
      g.atkinLehnerSign hg h₁ • levelRaiseNewformGamma0 hMN g hg e' := fun {_} ↦ by
    ext τ; simp [levelRaiseNewformGamma0]
  rw [hlr_smul, smul_smul] at hinter
  refine ⟨e', _, by simpa [levelRaiseNewformGamma0] using hinter, fun hQM heq ↦ ?_, fun hQM ↦ ?_⟩
  · have hd₂_pos : 0 < d₂ := Nat.pos_of_ne_zero fun h0 ↦
      (Nat.pos_of_mem_divisors e.property).ne' (by rw [he_eq, h0, mul_zero])
    have he₁d₁ : e₁ = d₁ :=
      Nat.eq_of_mul_eq_mul_right hd₂_pos ((congrArg Subtype.val heq).trans he_eq)
    have hd₀_sq : d₁ * d₁ = d₀ := he₁d₁ ▸ hd₁e₁
    have hd₀_sqf : Squarefree d₀ := hsq.squarefree_of_dvd ((Dvd.intro Q₁ hQd₀).trans hQ.dvd)
    have hd₁1 : d₁ = 1 := Nat.isUnit_iff.mp (hd₀_sqf d₁ ⟨1, by rw [hd₀_sq, mul_one]⟩)
    have hQQ₁ : Q = Q₁ := by rw [← hQd₀, ← hd₀_sq, hd₁1, mul_one, one_mul]
    exact hQM (hQQ₁ ▸ Nat.gcd_dvd_left M Q)
  · have hQ₁ : Q₁ = Q := Nat.gcd_eq_right hQM
    have hd₀1 : d₀ = 1 := by
      have := hQd₀; rw [hQ₁] at this
      exact Nat.eq_of_mul_eq_mul_right hQ.pos (this.trans (one_mul Q).symm)
    have hd₁1 : d₁ = 1 := Nat.eq_one_of_mul_eq_one_right (hd₁e₁.trans hd₀1)
    have he₁1 : e₁ = 1 := Nat.eq_one_of_mul_eq_one_left (hd₁e₁.trans hd₀1)
    refine ⟨Subtype.ext (show e₁ * d₂ = e.val by rw [he_eq, hd₁1, he₁1]), ?_⟩
    rw [hd₁1, he₁1, TauCeti.atkinLehnerNormalizer_one]
    simp only [Nat.cast_one, inv_one, _root_.one_zpow, one_mul]
    have hsign_eq : ∀ (Q' : ℕ) (hQ' : Q' ∥ M), Q' = Q → g.atkinLehnerSign hg hQ' =
        g.atkinLehnerSign hg
          (isExactDivisor_of_dvd_of_squarefree (hsq.squarefree_of_dvd hMN) hQM) := by
      rintro _ _ rfl; rfl
    exact hsign_eq Q₁ h₁ hQ₁

/-- **Squarefree old/new Atkin–Lehner trace relation (forward direction)**. -/
theorem trace_normalizedAtkinLehnerOperatorCusp_eq_sum_new {N d : ℕ} (hsq : Squarefree N)
    (hd : d ∥ N) (k : ℤ) :
    LinearMap.trace ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k)
        (hd.normalizedAtkinLehnerOperatorCusp k) =
      ∑ M ∈ (N.divisors.filter (d ∣ ·)).attach,
        ((2 : ℂ) ^ (N / M.val).primeFactors.card) *
          LinearMap.trace ℂ (cuspFormsNewGamma0 M.val k)
            (normalizedAtkinLehnerNewEnd
              (isExactDivisor_of_dvd_of_squarefree
                (hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors
                  (Finset.mem_filter.mp M.property).1))
                (Finset.mem_filter.mp M.property).2) k) := by
  classical
  have : NeZero N := ⟨hsq.ne_zero⟩
  let _ : ∀ M : N.divisors, Fintype (DivisorNewform M k) := fun M ↦
    let _ : NeZero M.val := ⟨(Nat.pos_of_mem_divisors M.property).ne'⟩; Fintype.ofFinite _
  let B := atkinLehnerLiBasis N k
  rw [LinearMap.trace_eq_matrix_trace ℂ B, Matrix.trace]
  have hdiag : ∀ idx : Σ j : NewformBlockIndex N k, (N / j.1.val).divisors,
      (LinearMap.toMatrix B B (hd.normalizedAtkinLehnerOperatorCusp k)).diag idx =
        if hdM : d ∣ idx.1.1.val then
          (let _ : NeZero idx.1.1.val := ⟨(Nat.pos_of_mem_divisors idx.1.1.property).ne'⟩
           idx.1.2.val.atkinLehnerSign idx.1.2.property
             (isExactDivisor_of_dvd_of_squarefree
               (hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors idx.1.1.property)) hdM))
        else 0 := fun ⟨⟨M, g, hg⟩, e⟩ ↦ by
    let _ : NeZero M.val := ⟨(Nat.pos_of_mem_divisors M.property).ne'⟩
    obtain ⟨e', c, heq, hne, heq_dvd⟩ :=
      atkinLehner_apply_levelRaiseNewformGamma0 hsq hd (Nat.dvd_of_mem_divisors M.property) g hg e
    have hBapp : hd.normalizedAtkinLehnerOperatorCusp k (B ⟨⟨M, ⟨g, hg⟩⟩, e⟩) =
        c • B ⟨⟨M, ⟨g, hg⟩⟩, e'⟩ := by simpa [B] using heq
    rw [Matrix.diag, LinearMap.toMatrix_apply, hBapp, map_smul, smul_apply,
      B.repr_self, smul_eq_mul]
    by_cases hdM : d ∣ M.val
    · obtain ⟨rfl, rfl⟩ := heq_dvd hdM; simp [hdM]
    · have hne' : (⟨⟨M, ⟨g, hg⟩⟩, e'⟩ : Σ j : NewformBlockIndex N k, (N / j.1.val).divisors) ≠
          ⟨⟨M, ⟨g, hg⟩⟩, e⟩ := fun h ↦ hne hdM (eq_of_heq (Sigma.ext_iff.mp h).2)
      rw [dite_eq_right hdM, Finsupp.single_eq_of_ne hne'.symm, mul_zero]
  rw [Finset.sum_congr rfl fun idx _ ↦ hdiag idx, Fintype.sum_sigma, Fintype.sum_sigma]
  have hsum_block : ∀ M : N.divisors,
      (∑ g : DivisorNewform M k, ∑ _ : (N / M.val).divisors,
          if hdM : d ∣ M.val then
            (let _ : NeZero M.val := ⟨(Nat.pos_of_mem_divisors M.property).ne'⟩
             g.val.atkinLehnerSign g.property
               (isExactDivisor_of_dvd_of_squarefree
                 (hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors M.property)) hdM))
          else 0) =
        if hdM : d ∣ M.val then
          ((2 : ℂ) ^ (N / M.val).primeFactors.card) *
            LinearMap.trace ℂ (cuspFormsNewGamma0 M.val k)
              (normalizedAtkinLehnerNewEnd
                (isExactDivisor_of_dvd_of_squarefree
                  (hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors M.property)) hdM) k)
        else 0 := fun M ↦ by
    let _ : NeZero M.val := ⟨(Nat.pos_of_mem_divisors M.property).ne'⟩
    by_cases hdM : d ∣ M.val
    · simp only [dite_eq_left hdM, Finset.sum_const, nsmul_eq_mul]
      rw [Finset.card_univ, Fintype.card_coe, card_divisors_eq_two_pow_of_squarefree
        (hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors M.property))),
        Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum,
        trace_normalizedAtkinLehnerNewEnd_eq_sum_signs M _ k]
    · simp [hdM]
  rw [Finset.sum_congr rfl fun M _ ↦ hsum_block M, ← Finset.sum_subset
    (Finset.subset_univ (Finset.univ.filter fun M : N.divisors ↦ d ∣ M.val))
    fun M _ hM ↦ dite_eq_right fun hdM ↦ hM (Finset.mem_filter.mpr ⟨Finset.mem_univ M, hdM⟩)]
  symm
  exact Finset.sum_bij (fun M _ ↦ ⟨M.val, (Finset.mem_filter.mp M.property).1⟩)
    (fun M _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp M.property).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : N.divisors → ℕ) h))
    (fun M hM ↦ ⟨⟨M.val, Finset.mem_filter.mpr ⟨M.property, (Finset.mem_filter.mp hM).2⟩⟩,
      Finset.mem_attach _ _, rfl⟩)
    (fun M _ ↦ by rw [dite_eq_left (Finset.mem_filter.mp M.property).2])

private lemma sum_neg_two_pow_mul_two_pow_of_squarefree {m : ℕ} (hm : Squarefree m) :
    ∑ e ∈ m.divisors,
      ((-2 : ℂ) ^ (m / e).primeFactors.card) * ((2 : ℂ) ^ e.primeFactors.card) =
      if m = 1 then 1 else 0 := by
  have hm0 : m ≠ 0 := hm.ne_zero
  rcases eq_or_ne m 1 with rfl | hm1
  · simp
  rw [ite_eq_right hm1]; obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
  let r := m / p; have hpr : p * r = m := Nat.mul_div_cancel' hpm
  have hr0 : r ≠ 0 := fun h ↦ hm0 (by rw [← hpr, h, mul_zero])
  have hcop : Nat.Coprime p r := Nat.coprime_of_squarefree_mul (hpr.symm ▸ hm)
  let emb : ℕ ↪ ℕ := ⟨(p * ·), mul_right_injective₀ hp.ne_zero⟩
  have hdiv_eq : m.divisors = r.divisors ∪ r.divisors.map emb := by
    ext e; simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_map, emb,
      Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨hem, _⟩ ↦ ?_, ?_⟩
    · rw [← hpr] at hem
      by_cases hpe : p ∣ e
      · obtain ⟨d, rfl⟩ := hpe
        exact Or.inr ⟨d, ⟨(mul_dvd_mul_iff_left hp.ne_zero).mp hem, hr0⟩, rfl⟩
      · exact Or.inl ⟨(hp.coprime_iff_not_dvd.mpr hpe).symm.dvd_of_dvd_mul_left hem, hr0⟩
    · rintro (⟨hdr, _⟩ | ⟨d, ⟨hdr, _⟩, rfl⟩)
      · exact ⟨hpr ▸ dvd_mul_of_dvd_right hdr p, hm0⟩
      · exact ⟨hpr ▸ mul_dvd_mul_left p hdr, hm0⟩
  have hdisj : Disjoint r.divisors (r.divisors.map emb) := Finset.disjoint_left.mpr fun _ hdr hm' ↦
    by obtain ⟨d, _, rfl⟩ := Finset.mem_map.mp hm'
       exact (hp.coprime_iff_not_dvd.mp hcop)
         ((dvd_mul_right p d).trans (Nat.dvd_of_mem_divisors hdr))
  rw [hdiv_eq, Finset.sum_union hdisj, Finset.sum_map, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun d hdr ↦ ?_
  have hd_dvd : d ∣ r := Nat.dvd_of_mem_divisors hdr
  have hm_div_d : m / d = p * (r / d) := by rw [← hpr, Nat.mul_div_assoc p hd_dvd]
  have hm_div_pd : m / (p * d) = r / d := by rw [← hpr, Nat.mul_div_mul_left r d hp.pos]
  have hcop_pd : Nat.Coprime p d := hcop.coprime_dvd_right hd_dvd
  have hcop_prd : Nat.Coprime p (r / d) := hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hd_dvd)
  have hcard1 : (p * (r / d)).primeFactors.card = 1 + (r / d).primeFactors.card := by
    rw [hcop_prd.primeFactors_mul, Finset.card_union_of_disjoint hcop_prd.disjoint_primeFactors,
      hp.primeFactors, Finset.card_singleton]
  have hcard2 : (p * d).primeFactors.card = 1 + d.primeFactors.card := by
    rw [hcop_pd.primeFactors_mul, Finset.card_union_of_disjoint hcop_pd.disjoint_primeFactors,
      hp.primeFactors, Finset.card_singleton]
  simp only [emb, Function.Embedding.coeFn_mk, hm_div_d, hm_div_pd, hcard1, hcard2, pow_add,
    pow_one]; ring

/-- **Squarefree old/new Atkin–Lehner trace inversion**. -/
theorem trace_normalizedAtkinLehnerNewEnd_eq_sum_full {N d : ℕ} (hsq : Squarefree N)
    (hd : d ∥ N) (k : ℤ) :
    LinearMap.trace ℂ (cuspFormsNewGamma0 N k) (normalizedAtkinLehnerNewEnd hd k) =
      ∑ M ∈ (N.divisors.filter (d ∣ ·)).attach,
        ((-2 : ℂ) ^ (N / M.val).primeFactors.card) *
          LinearMap.trace ℂ (CuspForm ((Gamma0 M.val).map (mapGL ℝ)) k)
            ((isExactDivisor_of_dvd_of_squarefree
                (hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors
                  (Finset.mem_filter.mp M.property).1))
                (Finset.mem_filter.mp M.property).2).normalizedAtkinLehnerOperatorCusp k) := by
  classical
  have hN0 : N ≠ 0 := hsq.ne_zero
  let Tnew : ℕ → ℂ := fun L ↦ if hL : L ∣ N ∧ d ∣ L then
    LinearMap.trace ℂ (cuspFormsNewGamma0 L k)
      (normalizedAtkinLehnerNewEnd
        (isExactDivisor_of_dvd_of_squarefree (hsq.squarefree_of_dvd hL.1) hL.2) k) else 0
  have hexpand : ∀ M ∈ (N.divisors.filter (d ∣ ·)).attach,
      ((-2 : ℂ) ^ (N / M.val).primeFactors.card) *
        LinearMap.trace ℂ (CuspForm ((Gamma0 M.val).map (mapGL ℝ)) k)
          ((isExactDivisor_of_dvd_of_squarefree
              (hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp M.property).1))
              (Finset.mem_filter.mp M.property).2).normalizedAtkinLehnerOperatorCusp k) =
      ∑ L ∈ N.divisors.filter (d ∣ ·),
        if L ∣ M.val then ((-2 : ℂ) ^ (N / M.val).primeFactors.card) *
          ((2 : ℂ) ^ (M.val / L).primeFactors.card) * Tnew L else 0 := fun M _ ↦ by
    have hMN : M.val ∣ N := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp M.property).1
    have hsqM : Squarefree M.val := hsq.squarefree_of_dvd hMN
    rw [trace_normalizedAtkinLehnerOperatorCusp_eq_sum_new hsqM, Finset.mul_sum,
      ← Finset.sum_filter]
    refine Finset.sum_bij (fun L _ ↦ L.val)
      (fun L _ ↦ by
        have hLM : L.val ∣ M.val := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp L.property).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨hLM.trans hMN, hN0⟩, (Finset.mem_filter.mp L.property).2⟩, hLM⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun L hL ↦ ⟨⟨L, Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hL).2, hsqM.ne_zero⟩,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2⟩⟩, Finset.mem_attach _ _, rfl⟩)
      (fun L _ ↦ by
        have hLP : L.val ∣ N ∧ d ∣ L.val :=
          ⟨(Nat.dvd_of_mem_divisors (Finset.mem_filter.mp L.property).1).trans hMN,
            (Finset.mem_filter.mp L.property).2⟩
        dsimp only [Tnew]; rw [dite_eq_left hLP]; ring)
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
  have hinner : ∀ L ∈ N.divisors.filter (d ∣ ·),
      (∑ M ∈ (N.divisors.filter (d ∣ ·)).attach,
        if L ∣ M.val then ((-2 : ℂ) ^ (N / M.val).primeFactors.card) *
          ((2 : ℂ) ^ (M.val / L).primeFactors.card) * Tnew L else 0) =
      if L = N then Tnew N else 0 := fun L hL ↦ by
    obtain ⟨hLdiv, hdL⟩ := Finset.mem_filter.mp hL
    have hLN : L ∣ N := Nat.dvd_of_mem_divisors hLdiv
    have hL0 : L ≠ 0 := (Nat.pos_of_mem_divisors hLdiv).ne'
    have hm_sq : Squarefree (N / L) := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hLN)
    have hbij : (∑ M ∈ (N.divisors.filter (d ∣ ·)).attach,
        if L ∣ M.val then ((-2 : ℂ) ^ (N / M.val).primeFactors.card) *
          ((2 : ℂ) ^ (M.val / L).primeFactors.card) * Tnew L else 0) =
        (∑ e ∈ (N / L).divisors,
          ((-2 : ℂ) ^ ((N / L) / e).primeFactors.card) * ((2 : ℂ) ^ e.primeFactors.card)) *
          Tnew L := by
      rw [Finset.sum_mul, ← Finset.sum_filter]; symm
      refine Finset.sum_bij
        (fun e he ↦ ⟨L * e, Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_of_dvd_div hLN (Nat.dvd_of_mem_divisors he), hN0⟩,
            hdL.trans (dvd_mul_right L e)⟩⟩)
        (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, dvd_mul_right L e⟩)
        (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hL0)
          (congrArg Subtype.val h))
        (fun M hM ↦ by
          have hLM : L ∣ M.val := (Finset.mem_filter.mp hM).2
          obtain ⟨c, hc⟩ := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp M.property).1
          have heNL : M.val / L ∣ N / L := ⟨c, Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hL0) <|
            calc N = M.val * c := hc
              _ = (L * (M.val / L)) * c := by rw [Nat.mul_div_cancel' hLM]
              _ = (M.val / L * c) * L := by ring⟩
          exact ⟨M.val / L, Nat.mem_divisors.mpr ⟨heNL, hm_sq.ne_zero⟩,
            Subtype.ext (Nat.mul_div_cancel' hLM)⟩)
        (fun e _ ↦ by
          dsimp only; rw [Nat.div_div_eq_div_mul, mul_comm L e, mul_comm e L,
            Nat.mul_div_cancel_left e (Nat.pos_of_ne_zero hL0)])
    rw [hbij, sum_neg_two_pow_mul_two_pow_of_squarefree hm_sq]
    have hNL1 : N / L = 1 ↔ L = N := ⟨fun h1 ↦ by
      have := Nat.mul_div_cancel' hLN; rwa [h1, mul_one] at this,
      by rintro rfl; exact Nat.div_self (Nat.pos_of_ne_zero hN0)⟩
    split_ifs with h1 h2 h2
    · subst h2; ring
    · exact absurd (hNL1.mp h1) h2
    · exact absurd (hNL1.mpr h2) h1
    · ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' _ N,
    ite_eq_left (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, hN0⟩, hd.dvd⟩)]
  dsimp only [Tnew]; rw [dite_eq_left (⟨dvd_rfl, hd.dvd⟩ : N ∣ N ∧ d ∣ N)]

end AtkinLehnerNewTrace

/-! ### 4. Atkin–Lehner sign patterns and simultaneous eigenspace trace formulas -/

section SignPatterns

/-- An Atkin–Lehner sign pattern for level $N$: a function $\sigma : \mathbb{N} \to \mathbb{Z}$
supported on the divisors of $N$ with $\sigma(1) = 1$, coprime multiplicativity along divisors of
$N$, and $\sigma(p) \in \{1, -1\}$ at every prime $p \mid N$. -/
structure AtkinLehnerSignPattern (N : ℕ) where
  /-- Underlying arithmetic function $\mathbb{N} \to \mathbb{Z}$. -/
  toFun : ℕ → ℤ
  /-- Normalization $\sigma(1) = 1$. -/
  map_one' : toFun 1 = 1
  /-- Coprime multiplicativity $\sigma(d_1 d_2) = \sigma(d_1)\sigma(d_2)$ when $d_1 d_2 \mid N$. -/
  map_mul_of_dvd' : ∀ {d₁ d₂ : ℕ}, d₁ * d₂ ∣ N → Nat.Coprime d₁ d₂ →
    toFun (d₁ * d₂) = toFun d₁ * toFun d₂
  /-- Prime signs $\sigma(p) \in \{1, -1\}$ for every prime $p \mid N$. -/
  map_prime_mem' : ∀ {p : ℕ}, p.Prime → p ∣ N → toFun p = 1 ∨ toFun p = -1
  /-- Vanishing outside divisors of $N$: $\sigma(n) = 0$ whenever $n \nmid N$. -/
  map_of_not_dvd' : ∀ {n : ℕ}, ¬ n ∣ N → toFun n = 0

namespace AtkinLehnerSignPattern

instance {N : ℕ} : FunLike (AtkinLehnerSignPattern N) ℕ ℤ where
  coe := AtkinLehnerSignPattern.toFun
  coe_injective σ₁ σ₂ h := by cases σ₁; cases σ₂; congr

@[ext]
theorem ext {N : ℕ} {σ₁ σ₂ : AtkinLehnerSignPattern N} (h : ∀ n, σ₁ n = σ₂ n) : σ₁ = σ₂ :=
  DFunLike.ext σ₁ σ₂ h

@[simp, grind =]
theorem map_one {N : ℕ} (σ : AtkinLehnerSignPattern N) : σ 1 = 1 := σ.map_one'

theorem map_mul_of_dvd {N d₁ d₂ : ℕ} (σ : AtkinLehnerSignPattern N) (hd : d₁ * d₂ ∣ N)
    (hcop : Nat.Coprime d₁ d₂) : σ (d₁ * d₂) = σ d₁ * σ d₂ := σ.map_mul_of_dvd' hd hcop

theorem map_prime_mem {N p : ℕ} (σ : AtkinLehnerSignPattern N) (hp : p.Prime) (hpN : p ∣ N) :
    σ p = 1 ∨ σ p = -1 := σ.map_prime_mem' hp hpN

theorem map_of_not_dvd {N n : ℕ} (σ : AtkinLehnerSignPattern N) (hn : ¬ n ∣ N) : σ n = 0 :=
  σ.map_of_not_dvd' hn

@[simp, grind =]
theorem map_zero {N : ℕ} [NeZero N] (σ : AtkinLehnerSignPattern N) : σ 0 = 0 :=
  σ.map_of_not_dvd (by simp [NeZero.ne N])

private lemma map_prod_primes {N : ℕ} (σ : AtkinLehnerSignPattern N) {s : Finset ℕ}
    (hsp : ∀ p ∈ s, p.Prime) (hsd : (∏ p ∈ s, p) ∣ N) :
    σ (∏ p ∈ s, p) = ∏ p ∈ s, σ p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    rw [Finset.prod_insert hps] at hsd ⊢
    have hp : p.Prime := hsp p (Finset.mem_insert_self p s)
    have hsp' : ∀ q ∈ s, q.Prime := fun q hq ↦ hsp q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := Nat.coprime_prod_right_iff.mpr fun q hq ↦
      hp.coprime_iff_not_dvd.mpr fun hdvd ↦
        hps (((Nat.prime_dvd_prime_iff_eq hp (hsp' q hq)).mp hdvd) ▸ hq)
    rw [σ.map_mul_of_dvd hsd hcop, ih hsp' (dvd_of_mul_left_dvd hsd), Finset.prod_insert hps]

/-- At squarefree level $N$, $\sigma(d) = \prod_{p \in d.\mathrm{primeFactors}} \sigma(p)$ for
$d \mid N$. -/
theorem map_eq_prod_primeFactors {N d : ℕ} (hsq : Squarefree N) (σ : AtkinLehnerSignPattern N)
    (hd : d ∣ N) : σ d = ∏ p ∈ d.primeFactors, σ p := by
  have hd_sq : Squarefree d := hsq.squarefree_of_dvd hd
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hd_sq]
  exact σ.map_prod_primes (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp)
    ((Nat.prod_primeFactors_of_squarefree hd_sq).symm ▸ hd)

/-- At squarefree level $N$, a sign pattern is determined by its values at primes $p \mid N$. -/
theorem ext_prime {N : ℕ} (hsq : Squarefree N) {σ₁ σ₂ : AtkinLehnerSignPattern N}
    (h : ∀ p : ℕ, p.Prime → p ∣ N → σ₁ p = σ₂ p) : σ₁ = σ₂ := by
  ext n; by_cases hn : n ∣ N
  · rw [σ₁.map_eq_prod_primeFactors hsq hn, σ₂.map_eq_prod_primeFactors hsq hn]
    exact Finset.prod_congr rfl fun p hp ↦
      h p (Nat.prime_of_mem_primeFactors hp) ((Nat.dvd_of_mem_primeFactors hp).trans hn)
  · rw [σ₁.map_of_not_dvd hn, σ₂.map_of_not_dvd hn]

/-- Construct an Atkin–Lehner sign pattern at squarefree level $N$ from prime signs in
$\{1, -1\}$. -/
def ofPrimeSigns {N : ℕ} (hsq : Squarefree N)
    (ε : N.primeFactors → ({1, -1} : Finset ℤ)) : AtkinLehnerSignPattern N where
  toFun n := if n ∣ N then
    ∏ p ∈ n.primeFactors, if hp : p ∈ N.primeFactors then (ε ⟨p, hp⟩ : ℤ) else 1 else 0
  map_one' := by simp
  map_mul_of_dvd' hd hcop := by
    rw [ite_eq_left hd, ite_eq_left (dvd_of_mul_right_dvd hd),
      ite_eq_left (dvd_of_mul_left_dvd hd), hcop.primeFactors_mul,
      Finset.prod_union hcop.disjoint_primeFactors]
  map_prime_mem' {p} hp hpN := by
    have hmem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpN, hsq.ne_zero⟩
    rw [ite_eq_left hpN, hp.primeFactors, Finset.prod_singleton, dite_eq_left hmem]
    exact (Finset.mem_insert.mp (ε ⟨p, hmem⟩).property).imp_right Finset.mem_singleton.mp
  map_of_not_dvd' hn := ite_eq_right hn

@[simp]
theorem ofPrimeSigns_apply_prime {N : ℕ} (hsq : Squarefree N)
    (ε : N.primeFactors → ({1, -1} : Finset ℤ)) (p : N.primeFactors) :
    ofPrimeSigns hsq ε p.val = (ε p : ℤ) := by
  change (if p.val ∣ N then _ else 0) = _
  rw [ite_eq_left (Nat.dvd_of_mem_primeFactors p.property),
    (Nat.prime_of_mem_primeFactors p.property).primeFactors, Finset.prod_singleton,
      dite_eq_left p.property]

/-- Canonical bijection between `AtkinLehnerSignPattern N` ($N$ squarefree) and
$\{1, -1\}^{\omega(N)}$. -/
def equivPrimeSigns {N : ℕ} (hsq : Squarefree N) :
    AtkinLehnerSignPattern N ≃ (N.primeFactors → ({1, -1} : Finset ℤ)) where
  toFun σ p := ⟨σ p.val, by
    rcases σ.map_prime_mem (Nat.prime_of_mem_primeFactors p.property)
      (Nat.dvd_of_mem_primeFactors p.property)
      with h1 | h1 <;> simp [h1]⟩
  invFun := ofPrimeSigns hsq
  left_inv σ := ext_prime hsq fun p hp hpN ↦
    ofPrimeSigns_apply_prime hsq _ ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpN, hsq.ne_zero⟩⟩
  right_inv ε := funext fun p ↦ Subtype.ext (ofPrimeSigns_apply_prime hsq ε p)

@[simp]
theorem equivPrimeSigns_apply {N : ℕ} (hsq : Squarefree N) (σ : AtkinLehnerSignPattern N)
    (p : N.primeFactors) : (equivPrimeSigns hsq σ p : ℤ) = σ p.val := by rfl

@[simp]
theorem equivPrimeSigns_symm_apply {N : ℕ} (hsq : Squarefree N)
    (ε : N.primeFactors → ({1, -1} : Finset ℤ)) :
    (equivPrimeSigns hsq).symm ε = ofPrimeSigns hsq ε := by rfl

/-- At squarefree level $N$, $\sigma(d)^2 = 1$ for every divisor $d \mid N$. -/
theorem mul_self_of_dvd {N d : ℕ} (hsq : Squarefree N) (σ : AtkinLehnerSignPattern N)
    (hd : d ∣ N) : σ d * σ d = 1 := by
  rw [σ.map_eq_prod_primeFactors hsq hd, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun p hp ↦ ?_
  rcases σ.map_prime_mem (Nat.prime_of_mem_primeFactors hp)
    ((Nat.dvd_of_mem_primeFactors hp).trans hd) with h1 | h1 <;> rw [h1] <;> norm_num

/-- At squarefree level $N$, $\sigma(d)\sigma(e) = \sigma(d e / \gcd(d, e)^2)$ for $d, e \mid N$. -/
theorem mul_eq_mul_div_gcd_sq {N d e : ℕ} (hsq : Squarefree N) (σ : AtkinLehnerSignPattern N)
    (hd : d ∣ N) (he : e ∣ N) : σ d * σ e = σ (d * e / Nat.gcd d e ^ 2) := by
  have hd_ex : d ∥ N := isExactDivisor_of_dvd_of_squarefree hsq hd
  have he_ex : e ∥ N := isExactDivisor_of_dvd_of_squarefree hsq he
  let g := Nat.gcd d e; let q := d / g; let r := e / g
  have hqg : q * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d e)
  have hrg : r * g = e := Nat.div_mul_cancel (Nat.gcd_dvd_right d e)
  have hqR : Nat.Coprime q e := hd_ex.coprime_div_gcd he_ex
  have hqg_cop : Nat.Coprime q g := hqR.coprime_dvd_right (Nat.gcd_dvd_right d e)
  have hrg_cop : Nat.Coprime r g := by
    have hrQ : Nat.Coprime r d := by simpa [g, r, Nat.gcd_comm] using he_ex.coprime_div_gcd hd_ex
    exact hrQ.coprime_dvd_right (Nat.gcd_dvd_left d e)
  have hqr_cop : Nat.Coprime q r := hqR.coprime_dvd_right ⟨g, by rw [← hrg, mul_comm]⟩
  have hsymm_eq : d * e / g ^ 2 = q * r := by
    rw [sq, ← Nat.div_mul_div_comm (Nat.gcd_dvd_left d e) (Nat.gcd_dvd_right d e)]
  have hqr_dvd : q * r ∣ N := hsymm_eq ▸ (hd_ex.mul_div_gcd_sq he_ex).dvd
  have hqd : q * g ∣ N := hqg.symm ▸ hd
  have hre : r * g ∣ N := hrg.symm ▸ he
  rw [hsymm_eq, ← hqg, σ.map_mul_of_dvd hqd hqg_cop, ← hrg, σ.map_mul_of_dvd hre hrg_cop,
    σ.map_mul_of_dvd hqr_dvd hqr_cop]
  calc (σ q * σ g) * (σ r * σ g) = σ q * σ r * (σ g * σ g) := by ring
    _ = σ q * σ r := by rw [σ.mul_self_of_dvd hsq ((Nat.gcd_dvd_left d e).trans hd), mul_one]

end AtkinLehnerSignPattern

/-- Canonical `Fintype` structure on `AtkinLehnerSignPattern N` for squarefree $N$. -/
@[instance_reducible]
def fintypeAtkinLehnerSignPattern {N : ℕ} (hsq : Squarefree N) :
    Fintype (AtkinLehnerSignPattern N) :=
  Fintype.ofEquiv _ (AtkinLehnerSignPattern.equivPrimeSigns hsq).symm

/-- At squarefree level $N$, there are $2^{\omega(N)}$ sign patterns (`Fintype.card`). -/
theorem card_fintypeAtkinLehnerSignPattern {N : ℕ} (hsq : Squarefree N) :
    @Fintype.card (AtkinLehnerSignPattern N) (fintypeAtkinLehnerSignPattern hsq) =
      2 ^ N.primeFactors.card := by
  let _ := fintypeAtkinLehnerSignPattern hsq
  rw [Fintype.card_congr (AtkinLehnerSignPattern.equivPrimeSigns hsq)]
  simp [Fintype.card_pi, show ({1, -1} : Finset ℤ).card = 2 by decide]

/-- At squarefree level $N$, there are $2^{\omega(N)}$ sign patterns (`Nat.card`). -/
theorem natCard_atkinLehnerSignPattern {N : ℕ} (hsq : Squarefree N) :
    Nat.card (AtkinLehnerSignPattern N) = 2 ^ N.primeFactors.card := by
  let _ := fintypeAtkinLehnerSignPattern hsq
  rw [Nat.card_eq_fintype_card]; exact card_fintypeAtkinLehnerSignPattern hsq

/-- Simultaneous Atkin–Lehner sign-pattern subspace $S_k^\sigma(\Gamma_0(N))$ ($N$ squarefree). -/
noncomputable def cuspFormsSignPattern {N : ℕ} (hsq : Squarefree N)
    (σ : AtkinLehnerSignPattern N) (k : ℤ) :
    Submodule ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k) where
  carrier := {f | ∀ (p : ℕ), p.Prime → ∀ (hpN : p ∣ N),
    (isExactDivisor_of_dvd_of_squarefree hsq hpN).normalizedAtkinLehnerOperatorCusp k f =
      (σ p : ℂ) • f}
  add_mem' hf hg p hp hpN := by rw [map_add, hf p hp hpN, hg p hp hpN, smul_add]
  zero_mem' _ _ _ := by simp
  smul_mem' _ {_} hf p hp hpN := by rw [map_smul, hf p hp hpN, smul_comm]

@[simp, grind =]
theorem mem_cuspFormsSignPattern_iff {N : ℕ} (hsq : Squarefree N)
    (σ : AtkinLehnerSignPattern N) {k : ℤ} {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k} :
    f ∈ cuspFormsSignPattern hsq σ k ↔
      ∀ (p : ℕ), p.Prime → ∀ (hpN : p ∣ N),
        (isExactDivisor_of_dvd_of_squarefree hsq hpN).normalizedAtkinLehnerOperatorCusp k f =
          (σ p : ℂ) • f := Iff.rfl

/-- Characterization of `cuspFormsSignPattern` across all exact divisors $d \parallel N$. -/
theorem mem_cuspFormsSignPattern_iff_forall_exactDivisor {N : ℕ} (hsq : Squarefree N)
    (σ : AtkinLehnerSignPattern N) {k : ℤ} {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k} :
    f ∈ cuspFormsSignPattern hsq σ k ↔
      ∀ (d : ℕ) (hd : d ∥ N), hd.normalizedAtkinLehnerOperatorCusp k f = (σ d : ℂ) • f := by
  refine ⟨fun hf d hd ↦ ?_, fun hf p _ hpN ↦ hf p (isExactDivisor_of_dvd_of_squarefree hsq hpN)⟩
  have hprod : ∀ (s : Finset ℕ) (hs : s ⊆ N.primeFactors),
      (isExactDivisor_of_dvd_of_squarefree hsq
        ((Finset.prod_dvd_prod_of_subset s N.primeFactors (fun q ↦ q) hs).trans
          (Nat.prod_primeFactors_of_squarefree hsq).dvd)).normalizedAtkinLehnerOperatorCusp k f =
        (∏ p ∈ s, (σ p : ℂ)) • f := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert p s hps ih =>
      intro hs
      have hpN_mem : p ∈ N.primeFactors := hs (Finset.mem_insert_self p s)
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hpN_mem
      have hs' : s ⊆ N.primeFactors := (Finset.subset_insert p s).trans hs
      have hcop : Nat.Coprime p (∏ q ∈ s, q) := Nat.coprime_prod_right_iff.mpr fun q hq ↦
        hp.coprime_iff_not_dvd.mpr fun hdvd ↦
          hps (((Nat.prime_dvd_prime_iff_eq hp
            (Nat.prime_of_mem_primeFactors (hs' hq))).mp hdvd) ▸ hq)
      have hp_ex : p ∥ N := isExactDivisor_of_dvd_of_squarefree hsq
        (Nat.dvd_of_mem_primeFactors hpN_mem)
      have hds_ex : (∏ q ∈ s, q) ∥ N := isExactDivisor_of_dvd_of_squarefree hsq
        ((Finset.prod_dvd_prod_of_subset s N.primeFactors (fun q ↦ q) hs').trans
          (Nat.prod_primeFactors_of_squarefree hsq).dvd)
      have hins_dvd : (∏ q ∈ insert p s, q) ∣ N :=
        (Finset.prod_dvd_prod_of_subset (insert p s) N.primeFactors (fun q ↦ q) hs).trans
          (Nat.prod_primeFactors_of_squarefree hsq).dvd
      rw [TauCeti.Nat.IsExactDivisor.normalizedAtkinLehnerOperatorCusp_congr
          (isExactDivisor_of_dvd_of_squarefree hsq hins_dvd) (hp_ex.mul hds_ex hcop)
          (Finset.prod_insert hps : (∏ q ∈ insert p s, q) = p * ∏ q ∈ s, q) k f,
        ← hp_ex.normalizedAtkinLehnerOperatorCusp_normalizedAtkinLehnerOperatorCusp_of_coprime
          hds_ex hcop,
        hf p hp (Nat.dvd_of_mem_primeFactors hpN_mem), map_smul, ih hs', smul_smul,
        Finset.prod_insert hps]
  have hd_eq : (∏ p ∈ d.primeFactors, p) = d :=
    Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd hd.dvd)
  have hd_prod_ex : (∏ p ∈ d.primeFactors, p) ∥ N := isExactDivisor_of_dvd_of_squarefree hsq
    ((Finset.prod_dvd_prod_of_subset d.primeFactors N.primeFactors (fun q ↦ q)
      hd.primeFactors_subset).trans (Nat.prod_primeFactors_of_squarefree hsq).dvd)
  rw [← TauCeti.Nat.IsExactDivisor.normalizedAtkinLehnerOperatorCusp_congr hd_prod_ex hd hd_eq k f,
    hprod d.primeFactors hd.primeFactors_subset, σ.map_eq_prod_primeFactors hsq hd.dvd,
    Int.cast_prod]

/-- The simultaneous sign-pattern newspace $S_k^{\mathrm{new}, \sigma}(\Gamma_0(N)) =
S_k^{\mathrm{new}}(\Gamma_0(N)) \cap S_k^\sigma(\Gamma_0(N))$ ($N$ squarefree). -/
noncomputable def cuspFormsNewSignPattern {N : ℕ} (hsq : Squarefree N)
    (σ : AtkinLehnerSignPattern N) (k : ℤ) :
    Submodule ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :=
  cuspFormsNewGamma0 N k ⊓ cuspFormsSignPattern hsq σ k

/-- Defining equation for `ModularForm.cuspFormsNewSignPattern`. -/
theorem cuspFormsNewSignPattern_def {N : ℕ} (hsq : Squarefree N)
    (σ : AtkinLehnerSignPattern N) (k : ℤ) :
    cuspFormsNewSignPattern hsq σ k = cuspFormsNewGamma0 N k ⊓ cuspFormsSignPattern hsq σ k := by
  rfl

@[simp, grind =]
theorem mem_cuspFormsNewSignPattern_iff {N : ℕ} (hsq : Squarefree N)
    (σ : AtkinLehnerSignPattern N) {k : ℤ} {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k} :
    f ∈ cuspFormsNewSignPattern hsq σ k ↔
      f ∈ cuspFormsNewGamma0 N k ∧ f ∈ cuspFormsSignPattern hsq σ k := Iff.rfl

/-- Independence of the simultaneous sign-pattern subspaces $S_k^\sigma(\Gamma_0(N))$. -/
theorem iSupIndep_cuspFormsSignPattern {N : ℕ} (hsq : Squarefree N) (k : ℤ) :
    iSupIndep fun σ : AtkinLehnerSignPattern N ↦ cuspFormsSignPattern hsq σ k := by
  let Wp : N.primeFactors → Module.End ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k) := fun p ↦
    (isExactDivisor_of_dvd_of_squarefree hsq
      (Nat.dvd_of_mem_primeFactors p.property)).normalizedAtkinLehnerOperatorCusp k
  have hχ_inj : Function.Injective (fun (σ : AtkinLehnerSignPattern N) (p : N.primeFactors) ↦
      (σ p.val : ℂ)) := fun _ _ h ↦ AtkinLehnerSignPattern.ext_prime hsq fun p hp hpN ↦
    Int.cast_injective (congrFun h ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpN, hsq.ne_zero⟩⟩)
  exact ((TauCeti.iSupIndep_iInf_eigenspace Wp).comp hχ_inj).mono fun σ _ hf ↦
    (Submodule.mem_iInf _).mpr fun p ↦ Module.End.mem_eigenspace_iff.mpr <|
      hf p.val (Nat.prime_of_mem_primeFactors p.property) (Nat.dvd_of_mem_primeFactors p.property)

/-- Independence of $S_k^{\mathrm{new}, \sigma}(\Gamma_0(N))$. -/
theorem iSupIndep_cuspFormsNewSignPattern {N : ℕ} (hsq : Squarefree N) (k : ℤ) :
    iSupIndep fun σ : AtkinLehnerSignPattern N ↦ cuspFormsNewSignPattern hsq σ k :=
  (iSupIndep_cuspFormsSignPattern hsq k).mono fun _ ↦ inf_le_right

private noncomputable def signPatternProj {N : ℕ} (hsq : Squarefree N)
    (σ : AtkinLehnerSignPattern N) (k : ℤ) :
    Module.End ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :=
  ((2 : ℂ) ^ N.primeFactors.card)⁻¹ • ∑ d ∈ N.divisors.attach, (σ d.val : ℂ) •
    (isExactDivisor_of_dvd_of_squarefree hsq
      (Nat.dvd_of_mem_divisors d.property)).normalizedAtkinLehnerOperatorCusp k

private lemma isProj_signPatternProj {N : ℕ} (hsq : Squarefree N)
    (σ : AtkinLehnerSignPattern N) (k : ℤ) :
    LinearMap.IsProj (cuspFormsSignPattern hsq σ k) (signPatternProj hsq σ k) where
  map_mem f p _ hpN := by
    let he : p ∥ N := isExactDivisor_of_dvd_of_squarefree hsq hpN
    rw [signPatternProj, LinearMap.smul_apply, map_smul, smul_comm]; congr 1
    have hcomp := open TauCeti.Nat.IsExactDivisor in
      @normalizedAtkinLehnerOperatorCusp_normalizedAtkinLehnerOperatorCusp
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, hcomp,
      Finset.smul_sum, smul_smul]
    let symmFun : N.divisors → N.divisors := fun d ↦
      ⟨p * d.val / Nat.gcd p d.val ^ 2, Nat.mem_divisors.mpr
        ⟨(he.mul_div_gcd_sq (isExactDivisor_of_dvd_of_squarefree hsq
          (Nat.dvd_of_mem_divisors d.property))).dvd, hsq.ne_zero⟩⟩
    have hinv : Function.Involutive symmFun := fun d ↦ by
      let E : TauCeti.Nat.ExactDivisor N := ⟨p, he⟩
      let D : TauCeti.Nat.ExactDivisor N :=
        ⟨d.val, isExactDivisor_of_dvd_of_squarefree hsq (Nat.dvd_of_mem_divisors d.property)⟩
      have hmul : E * (E * D) = D := by
        rw [← mul_assoc, show E * E = 1 from inv_mul_cancel E, one_mul]
      exact Subtype.ext (congrArg TauCeti.Nat.ExactDivisor.val hmul)
    change ∑ d ∈ Finset.univ, _ = ∑ d ∈ Finset.univ, _
    refine Fintype.sum_equiv (Function.Involutive.toPerm symmFun hinv) _ _ fun d ↦ ?_
    have hd_dvd : d.val ∣ N := Nat.dvd_of_mem_divisors d.property
    have hσ_eq : (σ p : ℂ) * (σ (symmFun d).val : ℂ) = (σ d.val : ℂ) := by
      have h1 : σ p * σ (p * d.val / Nat.gcd p d.val ^ 2) = σ d.val := by
        rw [← σ.mul_eq_mul_div_gcd_sq hsq he.dvd hd_dvd, ← mul_assoc,
          σ.mul_self_of_dvd hsq he.dvd, one_mul]
      exact_mod_cast h1
    have hop_eq := TauCeti.Nat.IsExactDivisor.normalizedAtkinLehnerOperatorCusp_congr
      (he.mul_div_gcd_sq (isExactDivisor_of_dvd_of_squarefree hsq hd_dvd))
      (isExactDivisor_of_dvd_of_squarefree hsq
        (Nat.dvd_of_mem_divisors (Function.Involutive.toPerm symmFun hinv d).property))
      rfl k f
    change _ = ((σ p : ℂ) * (σ (symmFun d).val : ℂ)) • _
    rw [hσ_eq, hop_eq]
  map_id f hf := by
    have hall := (mem_cuspFormsSignPattern_iff_forall_exactDivisor hsq σ).mp hf
    rw [signPatternProj, LinearMap.smul_apply, LinearMap.sum_apply]
    have hterm : ∀ d ∈ N.divisors.attach,
        ((σ d.val : ℂ) • (isExactDivisor_of_dvd_of_squarefree hsq
          (Nat.dvd_of_mem_divisors d.property)).normalizedAtkinLehnerOperatorCusp k) f = f :=
            fun d _ ↦ by
      rw [LinearMap.smul_apply, hall d.val _, smul_smul, ← Int.cast_mul,
        σ.mul_self_of_dvd hsq (Nat.dvd_of_mem_divisors d.property), Int.cast_one, one_smul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_attach,
      card_divisors_eq_two_pow_of_squarefree hsq, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow,
      Nat.cast_ofNat, inv_smul_smul₀ (pow_ne_zero _ two_ne_zero)]

private lemma sum_signPattern_eq_if_one {N d : ℕ} (hsq : Squarefree N) (hd : d ∣ N) :
    (@Finset.univ (AtkinLehnerSignPattern N) (fintypeAtkinLehnerSignPattern hsq)).sum
      (fun σ ↦ (σ d : ℂ)) = if d = 1 then (2 : ℂ) ^ N.primeFactors.card else 0 := by
  classical
  let _ := fintypeAtkinLehnerSignPattern hsq
  rcases eq_or_ne d 1 with rfl | hd1
  · simp [card_fintypeAtkinLehnerSignPattern hsq]
  rw [ite_eq_right hd1]; obtain ⟨p₀, hp₀, hp₀d⟩ := Nat.exists_prime_and_dvd hd1
  have hp₀N : p₀ ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp₀, hp₀d.trans hd, hsq.ne_zero⟩
  let negFun : ({1, -1} : Finset ℤ) → ({1, -1} : Finset ℤ) := fun x ↦ ⟨-x.val, by
    rcases Finset.mem_insert.mp x.property with h | h
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by omega))
    · exact Finset.mem_insert.mpr (Or.inl (by have := Finset.mem_singleton.mp h; omega))⟩
  have hneg_inv : Function.Involutive negFun := fun x ↦ Subtype.ext (neg_neg x.val)
  let midPerm := Equiv.piCongrRight fun p : N.primeFactors ↦
    if p = ⟨p₀, hp₀N⟩ then Function.Involutive.toPerm negFun hneg_inv else Equiv.refl _
  let flip : AtkinLehnerSignPattern N ≃ AtkinLehnerSignPattern N :=
    (AtkinLehnerSignPattern.equivPrimeSigns hsq).trans
      (midPerm.trans (AtkinLehnerSignPattern.equivPrimeSigns hsq).symm)
  have hflip_val : ∀ σ : AtkinLehnerSignPattern N, (flip σ d : ℂ) = -(σ d : ℂ) := fun σ ↦ by
    have hp₀d_mem : p₀ ∈ d.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp₀, hp₀d, ne_zero_of_dvd_ne_zero hsq.ne_zero hd⟩
    rw [(flip σ).map_eq_prod_primeFactors hsq hd, σ.map_eq_prod_primeFactors hsq hd,
      Int.cast_prod, Int.cast_prod, ← Finset.prod_erase_mul _ _ hp₀d_mem,
      ← Finset.prod_erase_mul _ _ hp₀d_mem]
    have herase : ∏ p ∈ d.primeFactors.erase p₀, (flip σ p : ℂ) =
        ∏ p ∈ d.primeFactors.erase p₀, (σ p : ℂ) := Finset.prod_congr rfl fun p hp ↦ by
      have hpN_mem : p ∈ N.primeFactors :=
        Nat.primeFactors_mono hd hsq.ne_zero (Finset.mem_of_mem_erase hp)
      have hval := AtkinLehnerSignPattern.ofPrimeSigns_apply_prime hsq
        (midPerm (AtkinLehnerSignPattern.equivPrimeSigns hsq σ)) ⟨p, hpN_mem⟩
      simp only [flip, Equiv.trans_apply, AtkinLehnerSignPattern.equivPrimeSigns_symm_apply]
      rw [hval]; simp [midPerm, Subtype.ext_iff, Finset.ne_of_mem_erase hp]
    have hp₀_val : (flip σ p₀ : ℂ) = -(σ p₀ : ℂ) := by
      have hval := AtkinLehnerSignPattern.ofPrimeSigns_apply_prime hsq
        (midPerm (AtkinLehnerSignPattern.equivPrimeSigns hsq σ)) ⟨p₀, hp₀N⟩
      simp only [flip, Equiv.trans_apply, AtkinLehnerSignPattern.equivPrimeSigns_symm_apply]
      rw [hval]; simp [midPerm, negFun]
    rw [herase, hp₀_val, mul_neg]
  have hsum_neg : (∑ σ : AtkinLehnerSignPattern N, (σ d : ℂ)) =
      -(∑ σ : AtkinLehnerSignPattern N, (σ d : ℂ)) := by
    conv_lhs => rw [← Fintype.sum_equiv flip _ _ fun σ ↦ (hflip_val σ).symm]
    rw [Finset.sum_neg_distrib]
  linear_combination (1 / 2 : ℂ) * hsum_neg

private lemma sum_signPatternProj_apply {N : ℕ} (hsq : Squarefree N) (k : ℤ)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :
    (@Finset.univ (AtkinLehnerSignPattern N) (fintypeAtkinLehnerSignPattern hsq)).sum
      (fun σ ↦ signPatternProj hsq σ k f) = f := by
  let _ := fintypeAtkinLehnerSignPattern hsq
  simp only [signPatternProj, LinearMap.smul_apply, LinearMap.sum_apply, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ d ∈ N.divisors.attach,
      (∑ x : AtkinLehnerSignPattern N,
        (x d.val : ℂ) • (isExactDivisor_of_dvd_of_squarefree hsq
          (Nat.dvd_of_mem_divisors d.property)).normalizedAtkinLehnerOperatorCusp k f) =
        if d.val = 1 then ((2 : ℂ) ^ N.primeFactors.card) • f else 0 := fun d _ ↦ by
    rw [← Finset.sum_smul, sum_signPattern_eq_if_one hsq (Nat.dvd_of_mem_divisors d.property)]
    split_ifs with hd1
    · rw [TauCeti.Nat.IsExactDivisor.normalizedAtkinLehnerOperatorCusp_congr
        (isExactDivisor_of_dvd_of_squarefree hsq (Nat.dvd_of_mem_divisors d.property))
        TauCeti.Nat.isExactDivisor_one hd1 k f,
        TauCeti.Nat.IsExactDivisor.normalizedAtkinLehnerOperatorCusp_one]
    · simp
  rw [Finset.sum_congr rfl hinner,
    Finset.sum_eq_single ⟨1, Nat.mem_divisors.mpr ⟨one_dvd N, hsq.ne_zero⟩⟩
      (fun _ _ hd ↦ ite_eq_right fun h ↦ hd (Subtype.ext h))
      (fun h ↦ absurd (Finset.mem_attach _ _) h),
    ite_eq_left rfl, inv_smul_smul₀ (pow_ne_zero _ two_ne_zero)]

/-- At squarefree level $N$, $S_k(\Gamma_0(N)) = \bigoplus_\sigma S_k^\sigma(\Gamma_0(N))$. -/
theorem iSup_cuspFormsSignPattern_eq_top {N : ℕ} (hsq : Squarefree N) (k : ℤ) :
    ⨆ σ : AtkinLehnerSignPattern N, cuspFormsSignPattern hsq σ k = ⊤ := by
  let _ := fintypeAtkinLehnerSignPattern hsq
  refine eq_top_iff.mpr fun f _ ↦ ?_; rw [← sum_signPatternProj_apply hsq k f]
  exact Submodule.sum_mem _ fun σ _ ↦
    Submodule.mem_iSup_of_mem σ ((isProj_signPatternProj hsq σ k).map_mem f)

/-- At squarefree level $N$, $S_k^{\mathrm{new}}(\Gamma_0(N)) =
\bigoplus_\sigma S_k^{\mathrm{new}, \sigma}(\Gamma_0(N))$. -/
theorem iSup_cuspFormsNewSignPattern_eq {N : ℕ} (hsq : Squarefree N) (k : ℤ) :
    ⨆ σ : AtkinLehnerSignPattern N, cuspFormsNewSignPattern hsq σ k = cuspFormsNewGamma0 N k := by
  let _ := fintypeAtkinLehnerSignPattern hsq
  refine le_antisymm (iSup_le fun _ ↦ inf_le_left) fun f hf ↦ ?_
  rw [← sum_signPatternProj_apply hsq k f]
  refine Submodule.sum_mem _ fun σ _ ↦ Submodule.mem_iSup_of_mem σ ⟨?_,
    (isProj_signPatternProj hsq σ k).map_mem f⟩
  rw [signPatternProj, LinearMap.smul_apply, LinearMap.sum_apply]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun _ _ ↦
    Submodule.smul_mem _ _ (normalizedAtkinLehnerOperatorCusp_mem_cuspFormsNewGamma0 _ hf))

/-- **Sign-pattern trace-dimension formula on $S_k(\Gamma_0(N))$** ($N$ squarefree). -/
theorem finrank_cuspFormsSignPattern_eq_sum_trace {N : ℕ} (hsq : Squarefree N)
    (σ : AtkinLehnerSignPattern N) (k : ℤ) :
    (Module.finrank ℂ (cuspFormsSignPattern hsq σ k) : ℂ) =
      ((2 : ℂ) ^ N.primeFactors.card)⁻¹ *
        ∑ d ∈ N.divisors.attach,
          (σ d.val : ℂ) *
            LinearMap.trace ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k)
              ((isExactDivisor_of_dvd_of_squarefree hsq
                  (Nat.dvd_of_mem_divisors d.property)).normalizedAtkinLehnerOperatorCusp k) := by
  have : NeZero N := ⟨hsq.ne_zero⟩
  rw [← (isProj_signPatternProj hsq σ k).trace, signPatternProj, map_smul, smul_eq_mul, map_sum]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul]

/-- **Sign-pattern trace-dimension formula on $S_k^{\mathrm{new}}(\Gamma_0(N))$** ($N$
squarefree). -/
theorem finrank_cuspFormsNewSignPattern_eq_sum_trace {N : ℕ} (hsq : Squarefree N)
    (σ : AtkinLehnerSignPattern N) (k : ℤ) :
    (Module.finrank ℂ (cuspFormsNewSignPattern hsq σ k) : ℂ) =
      ((2 : ℂ) ^ N.primeFactors.card)⁻¹ *
        ∑ d ∈ N.divisors.attach,
          (σ d.val : ℂ) *
            LinearMap.trace ℂ (cuspFormsNewGamma0 N k)
              (normalizedAtkinLehnerNewEnd
                (isExactDivisor_of_dvd_of_squarefree hsq (Nat.dvd_of_mem_divisors d.property)) k)
                  := by
  have : NeZero N := ⟨hsq.ne_zero⟩
  let W := cuspFormsNewGamma0 N k
  let pSub : Submodule ℂ W := (cuspFormsSignPattern hsq σ k).comap W.subtype
  let Pnew : Module.End ℂ W := ((2 : ℂ) ^ N.primeFactors.card)⁻¹ • ∑ d ∈ N.divisors.attach,
    (σ d.val : ℂ) • normalizedAtkinLehnerNewEnd
      (isExactDivisor_of_dvd_of_squarefree hsq (Nat.dvd_of_mem_divisors d.property)) k
  have hcoe_Pnew : ∀ x : W, (Pnew x : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) =
      signPatternProj hsq σ k x.val := fun x ↦ by
    change W.subtype (Pnew x) = signPatternProj hsq σ k x.val
    simp only [Pnew, signPatternProj, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    rfl
  have hproj : LinearMap.IsProj pSub Pnew :=
    { map_mem := fun x ↦ by
        rw [Submodule.mem_comap, Submodule.subtype_apply, hcoe_Pnew]
        exact (isProj_signPatternProj hsq σ k).map_mem x.val
      map_id := fun x hx ↦ Subtype.ext <| by
        rw [hcoe_Pnew]; exact (isProj_signPatternProj hsq σ k).map_id x.val hx }
  have heq : pSub = (cuspFormsNewSignPattern hsq σ k).comap W.subtype := by
    ext x; simp [pSub, cuspFormsNewSignPattern, W]
  have hfin_eq : Module.finrank ℂ (cuspFormsNewSignPattern hsq σ k) = Module.finrank ℂ pSub := by
    rw [heq]
    exact (LinearEquiv.finrank_eq
      (Submodule.comapSubtypeEquivOfLe (inf_le_left : cuspFormsNewSignPattern hsq σ k ≤ W))).symm
  rw [hfin_eq, ← hproj.trace, map_smul, smul_eq_mul, map_sum]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul]

end SignPatterns

end ModularForm
