module

public import PaperLib.Analysis.AnalyticOMinimality.PowerField.CutExtend

/-!
# Valuation Decomposition and `ℤ`-Independent Power-Tuple Extensions

Establishes:
1. Unit-valuation reduction into `[1/2, 2]` and power closure/preservation from a rational
   valuation relation (`powFun_mem_and_map_of_isPosUnitVal_div`).
2. Extraction of a unary `B`-definable function from `dcl(B ∪ {b})` and finite `ℤ`-independent
   spanning bases for any finite set of exponents in `K`.
3. Unique elementary extension along any `ℤ`-independent tuple of powers of a new valuation
   element together with valuation span (`exists_unique_elemEmb_intIndep_tuple`).
-/

@[expose] public section

namespace Real

open FirstOrder FirstOrder.Language Set Filter

/-! ### 1. Abbreviations and Elementary Substructure Algebraic Helpers -/

/-- Elementary substructure of a `powerFunctionFamily K`-model `N` with respect to its
`restrictedPowerFamily K`-reduct `resStructureOfPow K N`. -/
abbrev ResSub (K : Subfield ℝ) (N : Type*) [Field N] [LinearOrder N]
    [(realExpansion (powerFunctionFamily K)).Structure N] : Type _ :=
  @FirstOrder.Language.ElementarySubstructure
    (FirstOrder.Language.realExpansion (restrictedPowerFamily K)) N (resStructureOfPow K N)

/-- `L_res`-elementary embedding from a `ResSub K N` into the `L_res`-reduct of `M'`. -/
abbrev ResEmb (K : Subfield ℝ) {N : Type*} (M' : Type*) [Field N] [LinearOrder N]
    [(realExpansion (powerFunctionFamily K)).Structure N]
    [Field M'] [LinearOrder M'] [(realExpansion (powerFunctionFamily K)).Structure M']
    (B : ResSub K N) : Type _ :=
  @FirstOrder.Language.ElementaryEmbedding
    (FirstOrder.Language.realExpansion (restrictedPowerFamily K)) B M'
    (@FirstOrder.Language.ElementarySubstructure.inducedStructure _ _ (resStructureOfPow K N) B)
    (resStructureOfPow K M')

/-- Restrict an `L_res`-elementary embedding along an inclusion
`(B₁ : Set N) ⊆ (B₂ : Set N)`. -/
noncomputable def resEmbRestrict {K : Subfield ℝ} {N M' : Type*}
    [Field N] [LinearOrder N]
    [(realExpansion (powerFunctionFamily K)).Structure N]
    [Field M'] [LinearOrder M']
    [(realExpansion (powerFunctionFamily K)).Structure M']
    {B₁ B₂ : ResSub K N} (hsub : (B₁ : Set N) ⊆ (B₂ : Set N))
    (g : ResEmb K M' B₂) : ResEmb K M' B₁ :=
  let _ := resStructureOfPow K N
  let _ := resStructureOfPow K M'
  { toFun := fun a ↦ g ⟨a.val, hsub a.property⟩
    map_formula' := fun {m} φ xs ↦ by
      have h1 :=
        elemEmb_substructure_map_formula B₂ g φ (fun i ↦ ⟨(xs i).val, hsub (xs i).property⟩)
      exact h1.trans (B₁.subtype.map_formula φ xs) }

@[simp] lemma resEmbRestrict_apply {K : Subfield ℝ} {N M' : Type*}
    [Field N] [LinearOrder N]
    [(realExpansion (powerFunctionFamily K)).Structure N]
    [Field M'] [LinearOrder M']
    [(realExpansion (powerFunctionFamily K)).Structure M']
    {B₁ B₂ : ResSub K N} (hsub : (B₁ : Set N) ⊆ (B₂ : Set N))
    (g : ResEmb K M' B₂) (a : B₁) :
    resEmbRestrict hsub g a = g ⟨a.val, hsub a.property⟩ := rfl

section AlgHelpers

variable {F : FunctionFamily} {N M' : Type*}
  [Field N] [LinearOrder N] [IsStrictOrderedRing N]
  [(realExpansion F).Structure N] [CompatibleRealExpansion F N]
  [hN : N ⊨ realExpansionTheory F]
  [Field M'] [LinearOrder M'] [IsStrictOrderedRing M']
  [(realExpansion F).Structure M'] [CompatibleRealExpansion F M']
  [hM' : M' ⊨ realExpansionTheory F]

omit hN in
lemma mul_mem_elementarySubstructure (B : (realExpansion F).ElementarySubstructure N)
    {a b : N} (ha : a ∈ (B : Set N)) (hb : b ∈ (B : Set N)) : a * b ∈ (B : Set N) := by
  have hmul := B.toSubstructure.fun_mem RealExpansionFunc.mulSym ![a, b] fun i ↦ by
    fin_cases i
    · exact ha
    · exact hb
  rwa [CompatibleRealExpansion.funMap_mul] at hmul

lemma pow_mem_elementarySubstructure (B : (realExpansion F).ElementarySubstructure N)
    {a : N} (ha : a ∈ (B : Set N)) (k : ℕ) : a ^ k ∈ (B : Set N) := by
  induction k with
  | zero =>
    simpa only [pow_zero, map_one] using realEmbed_mem_elementarySubstructure B 1
  | succ k ih =>
    rw [pow_succ]
    exact mul_mem_elementarySubstructure B ih ha

lemma inv_mem_elementarySubstructure (B : (realExpansion F).ElementarySubstructure N)
    {a : N} (ha : a ∈ (B : Set N)) (ha0 : a ≠ 0) : a⁻¹ ∈ (B : Set N) := by
  rw [← B.dcl_eq, mem_dcl_iff, Set.Definable₁]
  have hconst_a := (realExpansion F).definableFun_const (Fin 1) ha
  have hconst_1 := (realExpansion F).definableFun_const (Fin 1)
    (by simpa only [map_one] using realEmbed_mem_elementarySubstructure (F := F) B 1)
  have hmul := (definableFun_mul_B B).comp (g := fun v : Fin 1 → N ↦ ![a, v 0]) fun i ↦ by
    fin_cases i
    · exact hconst_a
    · exact Set.DefinableFun.proj (realExpansion F)
  convert hmul.ofPred_eq hconst_1 using 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨fun heq ↦ by rw [heq, mul_inv_cancel₀ ha0],
    fun hprod ↦ eq_inv_of_mul_eq_one_right hprod⟩

lemma div_mem_elementarySubstructure (B : (realExpansion F).ElementarySubstructure N)
    {a b : N} (ha : a ∈ (B : Set N)) (hb : b ∈ (B : Set N)) (hb0 : b ≠ 0) :
    a / b ∈ (B : Set N) := by
  rw [div_eq_mul_inv]
  exact mul_mem_elementarySubstructure B ha (inv_mem_elementarySubstructure B hb hb0)

lemma zpow_mem_elementarySubstructure (B : (realExpansion F).ElementarySubstructure N)
    {a : N} (ha : a ∈ (B : Set N)) (ha0 : a ≠ 0) (m : ℤ) : a ^ m ∈ (B : Set N) := by
  cases m with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using pow_mem_elementarySubstructure B ha n
  | negSucc n =>
    rw [zpow_negSucc]
    exact inv_mem_elementarySubstructure B (pow_mem_elementarySubstructure B ha (n + 1))
      (pow_ne_zero _ ha0)

lemma finProd_mem_elementarySubstructure (B : (realExpansion F).ElementarySubstructure N)
    {p : ℕ} (f : Fin p → N) (hf : ∀ i, f i ∈ (B : Set N)) :
    (∏ i : Fin p, f i) ∈ (B : Set N) := by
  induction p with
  | zero =>
    simpa only [Finset.univ_eq_empty, Finset.prod_empty, map_one] using
      realEmbed_mem_elementarySubstructure B 1
  | succ p ih =>
    rw [Fin.prod_univ_castSucc]
    exact mul_mem_elementarySubstructure B (ih (fun i ↦ f i.castSucc) (fun i ↦ hf i.castSucc))
      (hf (Fin.last p))

lemma elemEmb_substructure_map_zpow (B : (realExpansion F).ElementarySubstructure N)
    (g : B ↪ₑ[realExpansion F] M') (a : B) (ha0 : (a : N) ≠ 0) (m : ℤ)
    (hm : (a : N) ^ m ∈ (B : Set N)) :
    g ⟨(a : N) ^ m, hm⟩ = (g a) ^ m := by
  cases m with
  | ofNat n =>
    have hpow_mem : (a : N) ^ n ∈ (B : Set N) := pow_mem_elementarySubstructure B a.property n
    have hsub : (⟨(a : N) ^ Int.ofNat n, hm⟩ : B) = ⟨(a : N) ^ n, hpow_mem⟩ := by
      apply Subtype.ext; simp only [Int.ofNat_eq_natCast, zpow_natCast]
    rw [hsub, elemEmb_substructure_map_pow]
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
  | negSucc n =>
    have hpow_mem := pow_mem_elementarySubstructure B a.property (n + 1)
    have hinv_mem := inv_mem_elementarySubstructure B hpow_mem (pow_ne_zero _ ha0)
    have hsub : (⟨(a : N) ^ Int.negSucc n, hm⟩ : B) =
        ⟨((a : N) ^ (n + 1))⁻¹, hinv_mem⟩ := by
      apply Subtype.ext; exact zpow_negSucc (a : N) n
    rw [hsub,
      elemEmb_substructure_map_inv B g ⟨(a : N) ^ (n + 1), hpow_mem⟩ (pow_ne_zero _ ha0),
      elemEmb_substructure_map_pow, zpow_negSucc]

lemma elemEmb_substructure_map_finProd (B : (realExpansion F).ElementarySubstructure N)
    (g : B ↪ₑ[realExpansion F] M') {p : ℕ} (f : Fin p → B)
    (hprod : (∏ i : Fin p, (f i : N)) ∈ (B : Set N)) :
    g ⟨∏ i : Fin p, (f i : N), hprod⟩ = ∏ i : Fin p, g (f i) := by
  induction p with
  | zero =>
    have hsub : (⟨∏ i : Fin 0, (f i : N), hprod⟩ : B) =
        ⟨realEmbed F N 1, realEmbed_mem_elementarySubstructure B 1⟩ := by
      apply Subtype.ext
      simp only [Finset.univ_eq_empty, Finset.prod_empty, map_one]
    rw [hsub, elemEmb_substructure_map_realEmbed]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, map_one]
  | succ p ih =>
    have hinit : (∏ i : Fin p, (f i.castSucc : N)) ∈ (B : Set N) :=
      finProd_mem_elementarySubstructure B (fun i ↦ (f i.castSucc : N))
        (fun i ↦ (f i.castSucc).property)
    have hmul_mem : (∏ i : Fin p, (f i.castSucc : N)) * (f (Fin.last p) : N) ∈ (B : Set N) :=
      mul_mem_elementarySubstructure B hinit (f (Fin.last p)).property
    have hsub : (⟨∏ i : Fin (p + 1), (f i : N), hprod⟩ : B) =
        ⟨(∏ i : Fin p, (f i.castSucc : N)) * (f (Fin.last p) : N), hmul_mem⟩ := by
      apply Subtype.ext; exact Fin.prod_univ_castSucc (fun i ↦ (f i : N))
    rw [hsub, elemEmb_substructure_map_mul B g ⟨_, hinit⟩ (f (Fin.last p)) hmul_mem,
      ih (fun i ↦ f i.castSucc) hinit, Fin.prod_univ_castSucc]

end AlgHelpers

/-! ### 2. Unit-Valuation Reduction into `[1/2, 2]` and Power Closure/Preservation -/

section UnitPowerDecomp

/-- Every positive unit-valuation element can be rescaled by `2 ^ z` (`z : ℤ`) into `[1/2, 2]`. -/
lemma exists_zpow_two_mul_mem_Icc_of_isPosUnitVal {F : FunctionFamily} {N : Type*}
    [Field N] [LinearOrder N] [IsStrictOrderedRing N]
    [(realExpansion F).Structure N] [CompatibleRealExpansion F N]
    [N ⊨ realExpansionTheory F] {x : N} (hx : isPosUnitVal x) :
    ∃ z : ℤ, (1 / 2 : N) ≤ x / realEmbed F N ((2 : ℝ) ^ z) ∧
      x / realEmbed F N ((2 : ℝ) ^ z) ≤ 2 := by
  let s : ℝ := stdPart F x
  have hs : 0 < s := stdPart_pos_of_isPosUnitVal hx
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let z : ℤ := ⌊Real.log s / Real.log 2⌋
  have hz_le : (z : ℝ) * Real.log 2 ≤ Real.log s := by
    have h1 : (z : ℝ) ≤ Real.log s / Real.log 2 := Int.floor_le _
    exact (le_div_iff₀ hlog2).mp h1
  have hz_lt : Real.log s < ((z : ℝ) + 1) * Real.log 2 := by
    have h1 : Real.log s / Real.log 2 < (z : ℝ) + 1 := Int.lt_floor_add_one _
    exact (div_lt_iff₀ hlog2).mp h1
  have hexp_z : Real.exp ((z : ℝ) * Real.log 2) = (2 : ℝ) ^ z := by
    rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_intCast]
  have hexp_z1 : Real.exp (((z : ℝ) + 1) * Real.log 2) = (2 : ℝ) ^ z * 2 := by
    rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      show (z : ℝ) + 1 = ((z + 1 : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast,
      zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have h2z_pos : (0 : ℝ) < (2 : ℝ) ^ z := zpow_pos (by norm_num) z
  have hle_s : (2 : ℝ) ^ z ≤ s := by
    rw [← hexp_z, ← Real.exp_log hs]
    exact Real.exp_le_exp.mpr hz_le
  have hs_lt : s < (2 : ℝ) ^ z * 2 := by
    rw [← hexp_z1, ← Real.exp_log hs]
    exact Real.exp_lt_exp.mpr hz_lt
  have hdiv_ge1 : (1 : ℝ) ≤ s / (2 : ℝ) ^ z := (one_le_div h2z_pos).mpr hle_s
  have hdiv_lt2 : s / (2 : ℝ) ^ z < 2 := (div_lt_iff₀ h2z_pos).mpr (by linarith)
  let y : N := x / realEmbed F N ((2 : ℝ) ^ z)
  have hy_unit : isPosUnitVal y := hx.div (isPosUnitVal_realEmbed h2z_pos)
  have hstd_y : stdPart F y = s / (2 : ℝ) ^ z := by
    dsimp only [y, s]
    rw [stdPart_div hx (isPosUnitVal_realEmbed h2z_pos), stdPart_realEmbed]
  refine ⟨z, ?_, ?_⟩
  · have hhalf : realEmbed F N (1 / 2 : ℝ) ≤ y :=
      realEmbed_le_of_lt_stdPart hy_unit.isFiniteVal (by rw [hstd_y]; linarith)
    simpa only [map_div₀, map_one, map_ofNat] using hhalf
  · have htwo : y < realEmbed F N (2 : ℝ) :=
      lt_realEmbed_of_stdPart_lt hy_unit.isFiniteVal (by rw [hstd_y]; exact hdiv_lt2)
    have htwo' : y < (2 : N) := by simpa only [map_ofNat] using htwo
    exact htwo'.le

/-- If `y > 0` in `B' ≼_{L_res} N` satisfies `isPosUnitVal (y ^ k / c)` (`k > 0`) for some
`c ∈ B'` (`c > 0`) where `B'` is closed under `powFun K` and `g' : B' ↪ₑ[L_res] M'` preserves
`powFun K`, then `powFun K r y ∈ B'` and `g'` preserves `powFun K r y` for every `r : K`. -/
theorem powFun_mem_and_map_of_isPosUnitVal_div {K : Subfield ℝ} {N M' : Type*}
    [Field N] [LinearOrder N] [IsStrictOrderedRing N]
    [(realExpansion (powerFunctionFamily K)).Structure N]
    [CompatibleRealExpansion (powerFunctionFamily K) N]
    [N ⊨ realExpansionTheory (powerFunctionFamily K)]
    [Field M'] [LinearOrder M'] [IsStrictOrderedRing M']
    [(realExpansion (powerFunctionFamily K)).Structure M']
    [CompatibleRealExpansion (powerFunctionFamily K) M']
    [M' ⊨ realExpansionTheory (powerFunctionFamily K)]
    (B' : ResSub K N) (g' : ResEmb K M' B')
    {y c : N} (hyB : y ∈ (B' : Set N)) (hy : 0 < y)
    (hcB : c ∈ (B' : Set N)) (hc : 0 < c)
    {k : ℕ} (hk : 0 < k) (hunit : isPosUnitVal (y ^ k / c))
    (hc_pow : ∀ s : K, powFun K s c ∈ (B' : Set N))
    (hgc_pow : ∀ s : K, g' ⟨powFun K s c, hc_pow s⟩ = powFun K s (g' ⟨c, hcB⟩))
    (r : K) :
    ∃ hmem : powFun K r y ∈ (B' : Set N),
      g' ⟨powFun K r y, hmem⟩ = powFun K r (g' ⟨y, hyB⟩) := by
  let _ := resStructureOfPow K N
  let _ := resStructureOfPow K M'
  have _ : CompatibleRealExpansion (restrictedPowerFamily K) N :=
    compatibleRealExpansion_resStructureOfPow
  have _ : CompatibleRealExpansion (restrictedPowerFamily K) M' :=
    compatibleRealExpansion_resStructureOfPow
  have _ : N ⊨ realExpansionTheory (restrictedPowerFamily K) :=
    models_restrictedPowerFamily_of_models_powerFunctionFamily
  have _ : M' ⊨ realExpansionTheory (restrictedPowerFamily K) :=
    models_restrictedPowerFamily_of_models_powerFunctionFamily
  obtain ⟨z, hu_lo, hu_hi⟩ :=
    exists_zpow_two_mul_mem_Icc_of_isPosUnitVal (F := powerFunctionFamily K) hunit
  let t2z : ℝ := (2 : ℝ) ^ z
  have ht2z_pos : (0 : ℝ) < t2z := zpow_pos (by norm_num) z
  let u : N := (y ^ k / c) / realEmbed (powerFunctionFamily K) N t2z
  have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu_lo
  have ht2z_N : realEmbed (powerFunctionFamily K) N t2z =
      realEmbed (restrictedPowerFamily K) N t2z := (realEmbed_resStructureOfPow t2z).symm
  have ht2z_M' : realEmbed (powerFunctionFamily K) M' t2z =
      realEmbed (restrictedPowerFamily K) M' t2z := (realEmbed_resStructureOfPow t2z).symm
  have ht2z_N_pos : (0 : N) < realEmbed (powerFunctionFamily K) N t2z :=
    realEmbed_pos_iff.mpr ht2z_pos
  have ht2z_M'_pos : (0 : M') < realEmbed (powerFunctionFamily K) M' t2z :=
    realEmbed_pos_iff.mpr ht2z_pos
  have hyk_mem : y ^ k ∈ (B' : Set N) := pow_mem_elementarySubstructure B' hyB k
  have hykc_mem : y ^ k / c ∈ (B' : Set N) := div_mem_elementarySubstructure B' hyk_mem hcB hc.ne'
  have ht2z_mem : realEmbed (powerFunctionFamily K) N t2z ∈ (B' : Set N) := by
    rw [ht2z_N]; exact realEmbed_mem_elementarySubstructure B' t2z
  have hu_mem : u ∈ (B' : Set N) :=
    div_mem_elementarySubstructure B' hykc_mem ht2z_mem ht2z_N_pos.ne'
  let s : K := r / (k : K)
  have hkK : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hks : (k : K) * s = r := mul_div_cancel₀ r hkK
  have hres_u_mem : resPowFun K s u ∈ (B' : Set N) := by
    have hfun := B'.toSubstructure.fun_mem (resPowFunSym K s) ![u] fun i ↦ by
      fin_cases i; exact hu_mem
    exact hfun
  have hres_u_eq : resPowFun K s u = powFun K s u := by
    have hu_lo' : (1 / 2 : N) ≤ u := hu_lo
    have hu_hi' : u ≤ 2 := hu_hi
    rw [resPowFun_resStructureOfPow]
    simp only [hu_lo', hu_hi', and_self, ↓reduceIte]
  have hconst_mem : realEmbed (powerFunctionFamily K) N (t2z ^ (s : ℝ)) ∈ (B' : Set N) := by
    rw [← realEmbed_resStructureOfPow]
    exact realEmbed_mem_elementarySubstructure B' (t2z ^ (s : ℝ))
  have hpow_decomp : powFun K r y =
      realEmbed (powerFunctionFamily K) N (t2z ^ (s : ℝ)) * powFun K s c * resPowFun K s u := by
    have hyk_eq : y ^ k = realEmbed (powerFunctionFamily K) N t2z * c * u := by
      dsimp only [u]
      field_simp [hc.ne', ht2z_N_pos.ne']
    have h1 : powFun K s (y ^ k) = powFun K r y := by
      rw [powFun_pow_arg s hy k, ← powFun_natCast_exp (K := K) k (powFun_pos_of_pos s hy),
        ← powFun_mul_exp s (k : K) hy, mul_comm, hks]
    rw [← h1, hyk_eq,
      powFun_mul_arg s (mul_pos ht2z_N_pos hc) hu_pos,
      powFun_mul_arg s ht2z_N_pos hc,
      powFun_realEmbed s ht2z_pos, hres_u_eq]
  have hmem : powFun K r y ∈ (B' : Set N) := by
    rw [hpow_decomp]
    exact mul_mem_elementarySubstructure B'
      (mul_mem_elementarySubstructure B' hconst_mem (hc_pow s)) hres_u_mem
  refine ⟨hmem, ?_⟩
  let y' : M' := g' ⟨y, hyB⟩
  let c' : M' := g' ⟨c, hcB⟩
  let u' : M' := g' ⟨u, hu_mem⟩
  have h0_mem : (0 : N) ∈ (B' : Set N) := by
    simpa only [map_zero] using realEmbed_mem_elementarySubstructure B' (0 : ℝ)
  have hg0 : g' ⟨0, h0_mem⟩ = 0 := by
    have hsub : (⟨0, h0_mem⟩ : B') =
        ⟨realEmbed (restrictedPowerFamily K) N 0,
          realEmbed_mem_elementarySubstructure B' 0⟩ := by
      apply Subtype.ext; simp only [map_zero]
    rw [hsub, elemEmb_substructure_map_realEmbed, map_zero]
  have hy' : 0 < y' := by
    rw [← hg0]; exact (elemEmb_substructure_map_lt B' g' ⟨0, h0_mem⟩ ⟨y, hyB⟩).mpr hy
  have hc' : 0 < c' := by
    rw [← hg0]; exact (elemEmb_substructure_map_lt B' g' ⟨0, h0_mem⟩ ⟨c, hcB⟩).mpr hc
  have hu'_lo : (1 / 2 : M') ≤ u' := by
    have h1 := (elemEmb_substructure_map_le B' g'
      ⟨realEmbed (restrictedPowerFamily K) N (1 / 2 : ℝ),
        realEmbed_mem_elementarySubstructure B' (1 / 2 : ℝ)⟩
      ⟨u, hu_mem⟩).mpr (by simpa only [map_div₀, map_one, map_ofNat] using hu_lo)
    rw [elemEmb_substructure_map_realEmbed] at h1
    simpa only [map_div₀, map_one, map_ofNat] using h1
  have hu'_hi : u' ≤ 2 := by
    have h1 := (elemEmb_substructure_map_le B' g'
      ⟨u, hu_mem⟩
      ⟨realEmbed (restrictedPowerFamily K) N (2 : ℝ),
        realEmbed_mem_elementarySubstructure B' (2 : ℝ)⟩).mpr
      (by simpa only [map_ofNat] using hu_hi)
    rw [elemEmb_substructure_map_realEmbed] at h1
    simpa only [map_ofNat] using h1
  have hu'_pos : 0 < u' := lt_of_lt_of_le (by norm_num) hu'_lo
  have hgt2z : g' ⟨realEmbed (powerFunctionFamily K) N t2z, ht2z_mem⟩ =
      realEmbed (powerFunctionFamily K) M' t2z := by
    have hsub : (⟨realEmbed (powerFunctionFamily K) N t2z, ht2z_mem⟩ : B') =
        ⟨realEmbed (restrictedPowerFamily K) N t2z,
          realEmbed_mem_elementarySubstructure B' t2z⟩ := Subtype.ext ht2z_N
    rw [hsub, elemEmb_substructure_map_realEmbed, ht2z_M']
  have hu'_eq : u' = (y' ^ k / c') / realEmbed (powerFunctionFamily K) M' t2z := by
    dsimp only [u', u]
    rw [elemEmb_substructure_map_div B' g' ⟨y ^ k / c, hykc_mem⟩
        ⟨_, ht2z_mem⟩ ht2z_N_pos.ne',
      elemEmb_substructure_map_div B' g' ⟨y ^ k, hyk_mem⟩ ⟨c, hcB⟩ hc.ne',
      elemEmb_substructure_map_pow B' g' ⟨y, hyB⟩ k hyk_mem, hgt2z]
  have hpow_decomp' : powFun K r y' =
      realEmbed (powerFunctionFamily K) M' (t2z ^ (s : ℝ)) *
        powFun K s c' * resPowFun K s u' := by
    have hyk'_eq : y' ^ k = realEmbed (powerFunctionFamily K) M' t2z * c' * u' := by
      rw [hu'_eq]; field_simp [hc'.ne', ht2z_M'_pos.ne']
    have h1 : powFun K s (y' ^ k) = powFun K r y' := by
      rw [powFun_pow_arg s hy' k, ← powFun_natCast_exp (K := K) k (powFun_pos_of_pos s hy'),
        ← powFun_mul_exp s (k : K) hy', mul_comm, hks]
    rw [← h1, hyk'_eq,
      powFun_mul_arg s (mul_pos ht2z_M'_pos hc') hu'_pos,
      powFun_mul_arg s ht2z_M'_pos hc',
      powFun_realEmbed s ht2z_pos, resPowFun_resStructureOfPow]
    simp only [hu'_lo, hu'_hi, and_self, ↓reduceIte]
  have hg_const : g' ⟨realEmbed (powerFunctionFamily K) N (t2z ^ (s : ℝ)), hconst_mem⟩ =
      realEmbed (powerFunctionFamily K) M' (t2z ^ (s : ℝ)) := by
    have hsub : (⟨realEmbed (powerFunctionFamily K) N (t2z ^ (s : ℝ)), hconst_mem⟩ : B') =
        ⟨realEmbed (restrictedPowerFamily K) N (t2z ^ (s : ℝ)),
          realEmbed_mem_elementarySubstructure B' (t2z ^ (s : ℝ))⟩ :=
      Subtype.ext (realEmbed_resStructureOfPow _).symm
    rw [hsub, elemEmb_substructure_map_realEmbed, ← realEmbed_resStructureOfPow]
  have hg_res : g' ⟨resPowFun K s u, hres_u_mem⟩ = resPowFun K s u' := by
    let uB : B' := ⟨u, hu_mem⟩
    have hmap := g'.map_fun (resPowFunSym K s) ![uB]
    have hsub : (Structure.funMap (resPowFunSym K s) ![uB] : B') =
        ⟨resPowFun K s u, hres_u_mem⟩ := by
      apply Subtype.ext
      change Structure.funMap (L := realExpansion (restrictedPowerFamily K)) (M := N)
        (resPowFunSym K s) (fun i ↦ (![uB] i).val) = resPowFun K s u
      have harg : (fun i : Fin 1 ↦ (![uB] i).val) = ![u] := by
        funext i; fin_cases i; rfl
      rw [harg]; rfl
    have harg' : g' ∘ ![uB] = ![u'] := by funext i; fin_cases i; rfl
    rw [hsub, harg'] at hmap
    exact hmap
  have hprod1_mem :
      realEmbed (powerFunctionFamily K) N (t2z ^ (s : ℝ)) * powFun K s c ∈ (B' : Set N) :=
    mul_mem_elementarySubstructure B' hconst_mem (hc_pow s)
  have hprod2_mem :
      realEmbed (powerFunctionFamily K) N (t2z ^ (s : ℝ)) * powFun K s c * resPowFun K s u ∈
        (B' : Set N) :=
    mul_mem_elementarySubstructure B' hprod1_mem hres_u_mem
  have hsub_main : (⟨powFun K r y, hmem⟩ : B') = ⟨_, hprod2_mem⟩ := Subtype.ext hpow_decomp
  rw [hsub_main,
    elemEmb_substructure_map_mul B' g' ⟨_, hprod1_mem⟩ ⟨_, hres_u_mem⟩ hprod2_mem,
    elemEmb_substructure_map_mul B' g' ⟨_, hconst_mem⟩ ⟨_, hc_pow s⟩ hprod1_mem,
    hg_const, hgc_pow s, hg_res, hpow_decomp']

end UnitPowerDecomp

/-! ### 3. Unary Definable Function Extraction and `ℤ`-Independent Spanning Bases -/

section DclFunAndBasis

/-- Every `x ∈ dcl N (B ∪ {b})` is the value `f b` of a `B`-definable unary function `f`. -/
lemma exists_definableFun_of_mem_dcl_insert {F : FunctionFamily} {N : Type*}
    [Field N] [LinearOrder N] [IsStrictOrderedRing N]
    [(realExpansion F).Structure N] [CompatibleRealExpansion F N]
    [N ⊨ realExpansionTheory F]
    (B : (realExpansion F).ElementarySubstructure N) {b x : N}
    (hx : x ∈ (realExpansion F).dcl N ((B : Set N) ∪ {b})) :
    ∃ f : N → N,
      (B : Set N).DefinableFun (realExpansion F) (fun v : Fin 1 → N ↦ f (v 0)) ∧ f b = x := by
  classical
  obtain ⟨m, c, φ, hφ⟩ := exists_defining_formula_of_mem_dcl_insert B hx
  let R : Set (Fin 2 → N) :=
    {w | φ.Realize (Fin.snoc (Fin.snoc (fun i ↦ (c i : N)) (w 0)) (w 1))}
  have hR : (B : Set N).Definable (realExpansion F) R := by
    refine Set.definable_iff_exists_formula_sum.mpr ?_
    let relab : Fin (m + 2) → (B : Set N) ⊕ Fin 2 :=
      Fin.snoc (Fin.snoc (fun i ↦ Sum.inl (c i)) (Sum.inr 0)) (Sum.inr 1)
    refine ⟨φ.relabel relab, Set.ext fun w ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, Formula.realize_relabel, R]
    refine iff_of_eq (congrArg φ.Realize (funext fun i ↦ ?_))
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · simp [relab]
    · refine Fin.lastCases ?_ (fun l ↦ ?_) i' <;> simp [relab]
  let U₀ : Set N := {u | ∃! z : N, ![u, z] ∈ R}
  have hU₀ : (B : Set N).Definable₁ (realExpansion F) U₀ := by
    have hex : (B : Set N).Definable₁ (realExpansion F) {u : N | ∃ z : N, ![u, z] ∈ R} := by
      rw [Set.Definable₁]
      have hpair : (B : Set N).Definable (realExpansion F)
          {w : Fin 1 ⊕ Fin 1 → N | ![w (Sum.inl 0), w (Sum.inr 0)] ∈ R} :=
        hR.preimage_map fun i ↦ by
          fin_cases i <;> exact Set.DefinableFun.proj (realExpansion F)
      convert hpair.exists_of_finite using 1
      ext v; simp only [Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
      exact ⟨fun ⟨z, hz⟩ ↦ ⟨![z], hz⟩, fun ⟨u, hu⟩ ↦ ⟨u 0, hu⟩⟩
    have huniq : (B : Set N).Definable₁ (realExpansion F)
        {u : N | ∀ y₁ y₂ : N, ![u, y₁] ∈ R → ![u, y₂] ∈ R → y₁ = y₂} := by
      rw [Set.Definable₁]
      have h1 : (B : Set N).Definable (realExpansion F)
          {w : Fin 1 ⊕ Fin 2 → N | ![w (Sum.inl 0), w (Sum.inr 0)] ∈ R} :=
        hR.preimage_map fun i ↦ by
          fin_cases i <;> exact Set.DefinableFun.proj (realExpansion F)
      have h2 : (B : Set N).Definable (realExpansion F)
          {w : Fin 1 ⊕ Fin 2 → N | ![w (Sum.inl 0), w (Sum.inr 1)] ∈ R} :=
        hR.preimage_map fun i ↦ by
          fin_cases i <;> exact Set.DefinableFun.proj (realExpansion F)
      have heq : (B : Set N).Definable (realExpansion F)
          {w : Fin 1 ⊕ Fin 2 → N | w (Sum.inr 0) = w (Sum.inr 1)} :=
        (Set.DefinableFun.proj (realExpansion F)).ofPred_eq
          (Set.DefinableFun.proj (realExpansion F))
      convert ((h1.inter h2).compl.union heq).forall_of_finite using 1
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff,
        Sum.elim_inl, Sum.elim_inr]
      refine ⟨fun h u ↦ ?_, fun h y₁ y₂ hy₁ hy₂ ↦
        (h ![y₁, y₂]).resolve_left (not_not.mpr ⟨hy₁, hy₂⟩)⟩
      by_cases hu : ![v 0, u 0] ∈ R ∧ ![v 0, u 1] ∈ R
      · exact Or.inr (h (u 0) (u 1) hu.1 hu.2)
      · exact Or.inl hu
    rw [Set.Definable₁]
    convert hex.inter huniq using 1
    ext v
    simp only [U₀, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, huniq'⟩
      exact ⟨⟨z, hz⟩, fun y₁ y₂ h1 h2 ↦ (huniq' y₁ h1).trans (huniq' y₂ h2).symm⟩
    · rintro ⟨⟨z, hz⟩, huniq'⟩
      exact ⟨z, hz, fun y hy ↦ huniq' y z hy hz⟩
  let f : N → N :=
    fun u ↦ if hu : ∃! z : N, ![u, z] ∈ R then Classical.choose hu.exists else 0
  have hfb : f b = x := by
    have hbU : ∃! z : N, ![b, z] ∈ R := ⟨x, (hφ x).mpr rfl, fun y hy ↦ (hφ y).mp hy⟩
    dsimp only [f]
    rw [dite_eq_left_of_eq_true (eq_true hbU)]
    exact (hφ _).mp (Classical.choose_spec hbU.exists)
  refine ⟨f, ?_, hfb⟩
  rw [← definable₂_graph_iff_definableFun, Set.Definable₂]
  have h0B : (0 : N) ∈ (B : Set N) := by
    simpa only [map_zero] using realEmbed_mem_elementarySubstructure (F := F) B 0
  have hU0_2 : (B : Set N).Definable (realExpansion F) {w : Fin 2 → N | w 0 ∈ U₀} :=
    hU₀.preimage_map (F := fun w : Fin 2 → N ↦ ![w 0]) fun j ↦ by
      fin_cases j; exact Set.DefinableFun.proj (realExpansion F) (i := (0 : Fin 2))
  have hw10 : (B : Set N).Definable (realExpansion F) {w : Fin 2 → N | w 1 = 0} :=
    (Set.DefinableFun.proj (realExpansion F) (i := (1 : Fin 2))).ofPred_eq
      ((realExpansion F).definableFun_const (Fin 2) h0B)
  convert (hU0_2.inter hR).union (hU0_2.compl.inter hw10) using 1
  ext w
  simp only [Function.graph, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff,
    Set.mem_compl_iff]
  have hw_eq : ![w 0, w 1] = w := by
    funext j; fin_cases j <;> rfl
  by_cases hw0 : w 0 ∈ U₀
  · simp only [hw0, not_true_eq_false, false_and, or_false, true_and]
    have hw0' : ∃! z : N, ![w 0, z] ∈ R := hw0
    have hspec : ![w 0, f (w 0)] ∈ R := by
      dsimp only [f]
      rw [dite_eq_left_of_eq_true (eq_true hw0')]
      exact Classical.choose_spec hw0'.exists
    refine ⟨fun heq ↦ ?_, fun hwR ↦ ?_⟩
    · rw [← hw_eq, ← heq]; exact hspec
    · exact (hw0'.unique (by rwa [hw_eq]) hspec).symm
  · simp only [hw0, not_false_eq_true, true_and, false_and, false_or]
    have hw0' : ¬ ∃! z : N, ![w 0, z] ∈ R := hw0
    have hf0 : f (w 0) = 0 := dite_eq_right_of_eq_false (eq_false hw0')
    rw [hf0, eq_comm]

/-- `ℤ`-linear independence of a finite tuple `s : Fin p → K` in a subfield `K ≤ ℝ`. -/
def IntIndep {K : Subfield ℝ} {p : ℕ} (s : Fin p → K) : Prop :=
  ∀ c : Fin p → ℤ, (∑ i : Fin p, (c i : K) * s i) = 0 → ∀ i, c i = 0

@[simp] lemma intIndep_elim0 {K : Subfield ℝ} : IntIndep (K := K) Fin.elim0 :=
  fun _ _ i ↦ i.elim0

lemma intIndep_init {K : Subfield ℝ} {p : ℕ} {s : Fin (p + 1) → K} (hs : IntIndep s) :
    IntIndep (Fin.init s) := by
  intro c hsum i
  let c' : Fin (p + 1) → ℤ := Fin.snoc c 0
  have hsum' : (∑ j : Fin (p + 1), (c' j : K) * s j) = 0 := by
    rw [Fin.sum_univ_castSucc]
    have hinit : (∑ j : Fin p, (c' j.castSucc : K) * s j.castSucc) = 0 := by
      simpa only [c', Fin.snoc_castSucc, Fin.init] using hsum
    rw [hinit]
    simp [c']
  have h0 := hs c' hsum' i.castSucc
  simpa only [c', Fin.snoc_castSucc] using h0

/-- Every finite set `T : Finset K` is rationally spanned by a `ℤ`-independent tuple
`s : Fin p → K` (with all entries in `T`). -/
theorem exists_intIndep_span_finset {K : Subfield ℝ} (T : Finset K) :
    ∃ (p : ℕ) (s : Fin p → K), IntIndep s ∧
      ∀ r ∈ T, ∃ (D : ℕ) (c : Fin p → ℤ), 0 < D ∧
        (D : K) * r = ∑ i : Fin p, (c i : K) * s i := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨0, Fin.elim0, intIndep_elim0, fun _ hr ↦ (Finset.notMem_empty _ hr).elim⟩
  | @insert r T hrT ih =>
    obtain ⟨p, s, hs, hspan⟩ := ih
    by_cases hdep : ∃ (D : ℕ) (c : Fin p → ℤ), 0 < D ∧
        (D : K) * r = ∑ i : Fin p, (c i : K) * s i
    · refine ⟨p, s, hs, fun t ht ↦ ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | htT
      · exact hdep
      · exact hspan t htT
    · refine ⟨p + 1, Fin.snoc s r, ?_, ?_⟩
      · intro c hsum
        rw [Fin.sum_univ_castSucc] at hsum
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at hsum
        by_cases hlast : c (Fin.last p) = 0
        · rw [hlast, Int.cast_zero, zero_mul, add_zero] at hsum
          have hinit := hs (fun i ↦ c i.castSucc) hsum
          intro j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · exact hlast
          · exact hinit i
        · exfalso
          apply hdep
          rcases lt_or_gt_of_ne hlast with hneg | hpos
          · refine ⟨(-c (Fin.last p)).toNat, fun i ↦ c i.castSucc, by omega, ?_⟩
            have hcast : (((-c (Fin.last p)).toNat : ℕ) : K) = -(c (Fin.last p) : K) := by
              rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
              push_cast; ring
            rw [hcast]
            have h1 := eq_neg_of_add_eq_zero_right hsum
            calc -(c (Fin.last p) : K) * r
                = -((c (Fin.last p) : K) * r) := by ring
              _ = -(-(∑ i : Fin p, (c i.castSucc : K) * s i)) := by rw [h1]
              _ = ∑ i : Fin p, (c i.castSucc : K) * s i := neg_neg _
          · refine ⟨(c (Fin.last p)).toNat, fun i ↦ -c i.castSucc, by omega, ?_⟩
            have hcast : (((c (Fin.last p)).toNat : ℕ) : K) = (c (Fin.last p) : K) := by
              rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
            rw [hcast]
            have hsum' :
                (c (Fin.last p) : K) * r + ∑ i : Fin p, (c i.castSucc : K) * s i = 0 := by
              rw [add_comm]; exact hsum
            calc (c (Fin.last p) : K) * r
                = -(∑ i : Fin p, (c i.castSucc : K) * s i) :=
                  eq_neg_of_add_eq_zero_left hsum'
              _ = ∑ i : Fin p, ((-c i.castSucc : ℤ) : K) * s i := by
                  rw [← Finset.sum_neg_distrib]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  push_cast; ring
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | htT
        · refine ⟨1, Fin.snoc 0 1, Nat.one_pos, ?_⟩
          rw [Fin.sum_univ_castSucc]
          simp
        · obtain ⟨D, c, hD, hDt⟩ := hspan t htT
          refine ⟨D, Fin.snoc c 0, hD, ?_⟩
          rw [Fin.sum_univ_castSucc, hDt]
          simp

end DclFunAndBasis

/-! ### 4. Valuation Comparison and `ℤ`-Independent Tuple Elementary Extension -/

section TupleExtension

/-- A positive element not of unit valuation is either smaller than every `m⁻¹` or larger than
every `m` (`m : ℕ`, `0 < m`). -/
lemma lt_inv_or_lt_of_not_isPosUnitVal {N : Type*} [Field N] [LinearOrder N]
    [IsStrictOrderedRing N] {x : N} (hx : ¬ isPosUnitVal x) :
    (∀ m : ℕ, 0 < m → x < (m : N)⁻¹) ∨ (∀ m : ℕ, 0 < m → (m : N) < x) := by
  have hall : ∀ m : ℕ, 0 < m → x < (m : N)⁻¹ ∨ (m : N) < x := fun m hm ↦ by
    by_contra hnot
    push Not at hnot
    exact hx ⟨m, hm, hnot.1, hnot.2⟩
  rcases hall 1 Nat.one_pos with hlt1 | hgt1
  · left
    intro m hm
    rcases hall m hm with hltm | hgtm
    · exact hltm
    · exfalso
      have hm1 : (1 : N) ≤ (m : N) := by exact_mod_cast hm
      rw [Nat.cast_one, inv_one] at hlt1
      linarith
  · right
    intro m hm
    rcases hall m hm with hltm | hgtm
    · exfalso
      have hm_pos : (0 : N) < (m : N) := Nat.cast_pos.mpr hm
      have hm1 : (1 : N) ≤ (m : N) := by exact_mod_cast hm
      have hinv_le1 : (m : N)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
      rw [Nat.cast_one] at hgt1
      linarith
    · exact hgtm

/-- Power-sum identity `powFun K (∑ i, c_i * s_i) b = ∏ i, (powFun K (s_i) b) ^ (c_i)`. -/
lemma powFun_sum_int_mul {K : Subfield ℝ} {P : Type*}
    [Field P] [LinearOrder P] [IsStrictOrderedRing P]
    [(realExpansion (powerFunctionFamily K)).Structure P]
    [CompatibleRealExpansion (powerFunctionFamily K) P]
    [P ⊨ realExpansionTheory (powerFunctionFamily K)]
    {p : ℕ} (c : Fin p → ℤ) (s : Fin p → K) {b : P} (hb : 0 < b) :
    powFun K (∑ i : Fin p, (c i : K) * s i) b = ∏ i : Fin p, (powFun K (s i) b) ^ (c i) := by
  induction p with
  | zero =>
    simp [powFun_zero_exp hb]
  | succ p ih =>
    rw [Fin.sum_univ_castSucc, powFun_add_exp _ _ hb, ih (fun i ↦ c i.castSucc)
      (fun i ↦ s i.castSucc), Fin.prod_univ_castSucc]
    congr 1
    rw [mul_comm, powFun_mul_exp _ _ hb, powFun_intCast_exp _ (powFun_pos_of_pos _ hb)]

/-- Generic inequality transfer in any `L_pow`-model `P`: given a unit-valuation bound
`n⁻¹ ≤ y ^ k / (a * b ^ w) ≤ n`, an extreme bound on `b / a ^ λ⁻¹` for
`λ = k * r - w ≠ 0` forces a strict comparison between `powFun K r b` and `y`. -/
lemma cmp_powFun_of_unit_bound {K : Subfield ℝ} {P : Type*}
    [Field P] [LinearOrder P] [IsStrictOrderedRing P]
    [(realExpansion (powerFunctionFamily K)).Structure P]
    [CompatibleRealExpansion (powerFunctionFamily K) P]
    [P ⊨ realExpansionTheory (powerFunctionFamily K)]
    {y a b : P} (hy : 0 < y) (ha : 0 < a) (hb : 0 < b)
    {k n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {r w : K} (hlam : (k : K) * r - w ≠ 0)
    (hlo : (n : P)⁻¹ ≤ y ^ k / (a * powFun K w b))
    (hhi : y ^ k / (a * powFun K w b) ≤ (n : P))
    (hm_big : (n : ℝ) < (m : ℝ) ^ |(((k : K) * r - w : K) : ℝ)|) :
    let lam : K := (k : K) * r - w
    let a_star : P := powFun K lam⁻¹ a
    ((0 < (lam : ℝ) ∧ b < (m : P)⁻¹ * a_star) → powFun K r b < y) ∧
    ((0 < (lam : ℝ) ∧ (m : P) * a_star < b) → y < powFun K r b) ∧
    (((lam : ℝ) < 0 ∧ b < (m : P)⁻¹ * a_star) → y < powFun K r b) ∧
    (((lam : ℝ) < 0 ∧ (m : P) * a_star < b) → powFun K r b < y) := by
  intro lam a_star
  have ha_star : 0 < a_star := powFun_pos_of_pos lam⁻¹ ha
  have hnP : (0 : P) < (n : P) := Nat.cast_pos.mpr hn
  have hmP : (0 : P) < (m : P) := Nat.cast_pos.mpr hm
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hbw_pos : 0 < powFun K w b := powFun_pos_of_pos w hb
  have habw_pos : 0 < a * powFun K w b := mul_pos ha hbw_pos
  have hlam_id : powFun K lam (b / a_star) = powFun K lam b / a := by
    rw [powFun_div_arg lam hb ha_star]
    dsimp only [a_star]
    rw [← powFun_mul_exp lam⁻¹ lam ha, inv_mul_cancel₀ hlam, powFun_one_exp ha]
  have hkr_id : powFun K lam b * powFun K w b = (powFun K r b) ^ k := by
    rw [← powFun_add_exp lam w hb]
    have hexp : lam + w = (k : K) * r := sub_add_cancel _ _
    rw [hexp, mul_comm, powFun_mul_exp _ _ hb, powFun_natCast_exp k (powFun_pos_of_pos r hb)]
  have hpow_lt_iff : ∀ {u v : P}, 0 < u → 0 < v → (u ^ k < v ^ k → u < v) := by
    intro u v hu hv hlt
    by_contra hge
    push Not at hge
    have hle : v ^ k ≤ u ^ k := pow_le_pow_left₀ hv.le hge k
    linarith
  have hm_pow_pos : ∀ {e : K}, (0 : ℝ) < (e : ℝ) → (n : ℝ) < (m : ℝ) ^ (e : ℝ) →
      (n : P) < powFun K e (m : P) := fun {e} _ he ↦ by
    have hlt : realEmbed (powerFunctionFamily K) P (n : ℝ) <
        realEmbed (powerFunctionFamily K) P ((m : ℝ) ^ (e : ℝ)) := realEmbed_lt_iff.mpr he
    rw [map_natCast, ← powFun_realEmbed e hmR, map_natCast] at hlt
    exact hlt
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hpos, hb_lt⟩
    have hdiv_lt : b / a_star < (m : P)⁻¹ := (div_lt_iff₀ ha_star).mpr hb_lt
    have h1 : powFun K lam (b / a_star) < powFun K lam (m : P)⁻¹ :=
      powFun_strictMono_of_pos hpos (div_pos hb ha_star) hdiv_lt
    rw [hlam_id, powFun_inv_arg lam hmP] at h1
    have h2 : (n : P) < powFun K lam (m : P) :=
      hm_pow_pos hpos (by dsimp only [lam] at hpos ⊢; rwa [abs_of_pos hpos] at hm_big)
    have h3 : (powFun K lam (m : P))⁻¹ < (n : P)⁻¹ :=
      inv_strictAnti₀ hnP h2
    have h4 : powFun K lam b / a < y ^ k / (a * powFun K w b) := lt_of_lt_of_le (h1.trans h3) hlo
    have h5 : powFun K lam b * powFun K w b < y ^ k := by
      have hmul := (lt_div_iff₀ habw_pos).mp h4
      have hcancel : (powFun K lam b / a) * (a * powFun K w b) = powFun K lam b * powFun K w b := by
        field_simp [ha.ne']
      rwa [hcancel] at hmul
    rw [hkr_id] at h5
    exact hpow_lt_iff (powFun_pos_of_pos r hb) hy h5
  · rintro ⟨hpos, hb_gt⟩
    have hdiv_gt : (m : P) < b / a_star := (lt_div_iff₀ ha_star).mpr hb_gt
    have h1 : powFun K lam (m : P) < powFun K lam (b / a_star) :=
      powFun_strictMono_of_pos hpos hmP hdiv_gt
    rw [hlam_id] at h1
    have h2 : (n : P) < powFun K lam (m : P) :=
      hm_pow_pos hpos (by dsimp only [lam] at hpos ⊢; rwa [abs_of_pos hpos] at hm_big)
    have h4 : y ^ k / (a * powFun K w b) < powFun K lam b / a := lt_of_le_of_lt hhi (h2.trans h1)
    have h5 : y ^ k < powFun K lam b * powFun K w b := by
      have hmul := (div_lt_iff₀ habw_pos).mp h4
      have hcancel : (powFun K lam b / a) * (a * powFun K w b) = powFun K lam b * powFun K w b := by
        field_simp [ha.ne']
      rwa [hcancel] at hmul
    rw [hkr_id] at h5
    exact hpow_lt_iff hy (powFun_pos_of_pos r hb) h5
  · rintro ⟨hneg, hb_lt⟩
    have hdiv_lt : b / a_star < (m : P)⁻¹ := (div_lt_iff₀ ha_star).mpr hb_lt
    have h1 : powFun K lam (m : P)⁻¹ < powFun K lam (b / a_star) :=
      powFun_strictAnti_of_neg hneg (div_pos hb ha_star) hdiv_lt
    rw [hlam_id, powFun_inv_arg lam hmP, ← powFun_neg_exp lam hmP] at h1
    have hneg_pos : (0 : ℝ) < ((-lam : K) : ℝ) := by
      change (0 : ℝ) < -(lam : ℝ); linarith
    have h2 : (n : P) < powFun K (-lam) (m : P) :=
      hm_pow_pos hneg_pos (by
        have habs : |(lam : ℝ)| = ((-lam : K) : ℝ) := by
          change |(lam : ℝ)| = -(lam : ℝ); exact abs_of_neg hneg
        rwa [habs] at hm_big)
    have h4 : y ^ k / (a * powFun K w b) < powFun K lam b / a := lt_of_le_of_lt hhi (h2.trans h1)
    have h5 : y ^ k < powFun K lam b * powFun K w b := by
      have hmul := (div_lt_iff₀ habw_pos).mp h4
      have hcancel : (powFun K lam b / a) * (a * powFun K w b) = powFun K lam b * powFun K w b := by
        field_simp [ha.ne']
      rwa [hcancel] at hmul
    rw [hkr_id] at h5
    exact hpow_lt_iff hy (powFun_pos_of_pos r hb) h5
  · rintro ⟨hneg, hb_gt⟩
    have hdiv_gt : (m : P) < b / a_star := (lt_div_iff₀ ha_star).mpr hb_gt
    have h1 : powFun K lam (b / a_star) < powFun K lam (m : P) :=
      powFun_strictAnti_of_neg hneg hmP hdiv_gt
    rw [hlam_id] at h1
    have hneg_pos : (0 : ℝ) < ((-lam : K) : ℝ) := by
      change (0 : ℝ) < -(lam : ℝ); linarith
    have h2 : (n : P) < powFun K (-lam) (m : P) :=
      hm_pow_pos hneg_pos (by
        have habs : |(lam : ℝ)| = ((-lam : K) : ℝ) := by
          change |(lam : ℝ)| = -(lam : ℝ); exact abs_of_neg hneg
        rwa [habs] at hm_big)
    have h3 : powFun K lam (m : P) < (n : P)⁻¹ := by
      have hinv := inv_strictAnti₀ hnP h2
      rwa [powFun_neg_exp lam hmP, inv_inv] at hinv
    have h4 : powFun K lam b / a < y ^ k / (a * powFun K w b) := lt_of_lt_of_le (h1.trans h3) hlo
    have h5 : powFun K lam b * powFun K w b < y ^ k := by
      have hmul := (lt_div_iff₀ habw_pos).mp h4
      have hcancel : (powFun K lam b / a) * (a * powFun K w b) = powFun K lam b * powFun K w b := by
        field_simp [ha.ne']
      rwa [hcancel] at hmul
    rw [hkr_id] at h5
    exact hpow_lt_iff (powFun_pos_of_pos r hb) hy h5

private lemma dcl_union_dcl_eq {α : Type*} (c : ClosureOperator (Set α)) (S T : Set α) :
    c (c S ∪ T) = c (S ∪ T) :=
  le_antisymm
    ((c.monotone (Set.union_subset (c.monotone Set.subset_union_left)
      (Set.subset_union_right.trans (c.le_closure _)))).trans (c.idempotent _).subset)
    (c.monotone (Set.union_subset_union_left T (c.le_closure S)))

/-- **Inductive `ℤ`-Independent Power-Tuple Extension**: given `B ≼_{L_res} N` closed under
`powFun K`, `g₀ : B ↪ₑ[L_res] M'` preserving `powFun K`, `b₁ > 0` with new valuation over
`B`, and `b₁' : M'` realizing the same order cut over `B` via `g₀`, for every `ℤ`-independent
tuple `s : Fin p → K` there is a unique `L_res`-elementary extension `gs` of `g₀` to
`Bs := dcl(B ∪ {b₁ ^ (s i) | i : Fin p})` sending `b₁ ^ (s i) ↦ (b₁') ^ (s i)`, and every
positive element of `Bs` has a positive power rationally equivalent in valuation to some
`a * b₁ ^ (∑ c_i s_i)` with `a ∈ B`. -/
theorem exists_unique_elemEmb_intIndep_tuple {K : Subfield ℝ} {N M' : Type*}
    [Field N] [LinearOrder N] [IsStrictOrderedRing N]
    [(realExpansion (powerFunctionFamily K)).Structure N]
    [CompatibleRealExpansion (powerFunctionFamily K) N]
    [N ⊨ realExpansionTheory (powerFunctionFamily K)]
    [Field M'] [LinearOrder M'] [IsStrictOrderedRing M']
    [(realExpansion (powerFunctionFamily K)).Structure M']
    [CompatibleRealExpansion (powerFunctionFamily K) M']
    [M' ⊨ realExpansionTheory (powerFunctionFamily K)]
    (B : ResSub K N) (hB_pow : ∀ r : K, ∀ a ∈ (B : Set N), powFun K r a ∈ (B : Set N))
    (g₀ : ResEmb K M' B)
    (hg₀_pow : ∀ (r : K) (a : B),
      g₀ ⟨powFun K r a.val, hB_pow r a.val a.property⟩ = powFun K r (g₀ a))
    {b₁ : N} (hb₁ : 0 < b₁)
    (hval : ∀ a ∈ (B : Set N), 0 < a → ¬ isPosUnitVal (b₁ / a))
    {b₁' : M'}
    (hcut : @SameCut (restrictedPowerFamily K) N M' _ (resStructureOfPow K N) _
      (resStructureOfPow K M') B g₀ b₁ b₁')
    {p : ℕ} (s : Fin p → K) (hs : IntIndep s) :
    let _ := resStructureOfPow K N
    have _ : CompatibleRealExpansion (restrictedPowerFamily K) N :=
      compatibleRealExpansion_resStructureOfPow
    have _ : N ⊨ realExpansionTheory (restrictedPowerFamily K) :=
      models_restrictedPowerFamily_of_models_powerFunctionFamily
    have _ : (realExpansion (restrictedPowerFamily K)).IsOMinimal N :=
      isOMinimal_resStructureOfPow K N
    let Bs : ResSub K N :=
      dclElementarySubstructure (F := restrictedPowerFamily K) (N := N)
        ((B : Set N) ∪ Set.range (fun i : Fin p ↦ powFun K (s i) b₁))
    (∃! gs : ResEmb K M' Bs,
      (∀ a : B, gs ⟨a.val, by
        change a.val ∈ (Bs : Set N); rw [coe_dclElementarySubstructure]
        exact ((realExpansion (restrictedPowerFamily K)).dcl N).le_closure _ (Or.inl a.property)⟩ =
          g₀ a) ∧
      (∀ i : Fin p, gs ⟨powFun K (s i) b₁, by
        change powFun K (s i) b₁ ∈ (Bs : Set N); rw [coe_dclElementarySubstructure]
        exact ((realExpansion (restrictedPowerFamily K)).dcl N).le_closure _
          (Or.inr ⟨i, rfl⟩)⟩ = powFun K (s i) b₁')) ∧
    (∀ y ∈ (Bs : Set N), 0 < y →
      ∃ a ∈ (B : Set N), 0 < a ∧ ∃ (k : ℕ) (c : Fin p → ℤ), 0 < k ∧
        isPosUnitVal (y ^ k / (a * powFun K (∑ i : Fin p, (c i : K) * s i) b₁))) := by
  let _ := resStructureOfPow K N
  let _ := resStructureOfPow K M'
  have _ : CompatibleRealExpansion (restrictedPowerFamily K) N :=
    compatibleRealExpansion_resStructureOfPow
  have _ : CompatibleRealExpansion (restrictedPowerFamily K) M' :=
    compatibleRealExpansion_resStructureOfPow
  have _ : N ⊨ realExpansionTheory (restrictedPowerFamily K) :=
    models_restrictedPowerFamily_of_models_powerFunctionFamily
  have _ : M' ⊨ realExpansionTheory (restrictedPowerFamily K) :=
    models_restrictedPowerFamily_of_models_powerFunctionFamily
  have _ : (realExpansion (restrictedPowerFamily K)).IsOMinimal N :=
    isOMinimal_resStructureOfPow K N
  have h0B : (0 : N) ∈ (B : Set N) := by
    simpa only [map_zero] using realEmbed_mem_elementarySubstructure B (0 : ℝ)
  have hg₀0 : g₀ ⟨0, h0B⟩ = 0 := by
    have hsub : (⟨0, h0B⟩ : B) =
        ⟨realEmbed (restrictedPowerFamily K) N 0,
          realEmbed_mem_elementarySubstructure B 0⟩ := by
      apply Subtype.ext; simp only [map_zero]
    rw [hsub, elemEmb_substructure_map_realEmbed, map_zero]
  have hb₁' : 0 < b₁' := by
    rw [← hg₀0]; exact (hcut ⟨0, h0B⟩).1.mpr hb₁
  induction p with
  | zero =>
    intro _ _ _ _ Bs
    have hBs_sub_B : (Bs : Set N) ⊆ (B : Set N) := fun x hx ↦ by
      rw [coe_dclElementarySubstructure, Set.range_eq_empty, Set.union_empty, B.dcl_eq] at hx
      exact hx
    refine ⟨?_, ?_⟩
    · refine ⟨resEmbRestrict hBs_sub_B g₀,
        ⟨fun a ↦ rfl, fun i ↦ i.elim0⟩, fun h ⟨hhB, _⟩ ↦ ?_⟩
      ext x
      exact hhB ⟨x.val, hBs_sub_B x.property⟩
    · intro y hy hy_pos
      refine ⟨y, hBs_sub_B hy, hy_pos, 1, Fin.elim0, Nat.one_pos, ?_⟩
      simp only [pow_one, Finset.univ_eq_empty, Finset.sum_empty, powFun_zero_exp hb₁, mul_one,
        div_self hy_pos.ne']
      exact isPosUnitVal_one
  | succ p ih =>
    intro _ _ _ _ Bs
    let s_init : Fin p → K := Fin.init s
    let r : K := s (Fin.last p)
    have hs_init : IntIndep s_init := intIndep_init hs
    obtain ⟨⟨g_init, ⟨hg_init_B, hg_init_s⟩, hg_init_uniq⟩, hspan_init⟩ :=
      ih s_init hs_init
    let B_init : ResSub K N :=
      dclElementarySubstructure (F := restrictedPowerFamily K) (N := N)
        ((B : Set N) ∪ Set.range (fun i : Fin p ↦ powFun K (s_init i) b₁))
    let B_step : ResSub K N :=
      dclElementarySubstructure (F := restrictedPowerFamily K) (N := N)
        ((B_init : Set N) ∪ {powFun K r b₁})
    have hB_set_eq : (B_step : Set N) = (Bs : Set N) := by
      dsimp only [B_step, B_init, Bs]
      rw [coe_dclElementarySubstructure, coe_dclElementarySubstructure,
        coe_dclElementarySubstructure, dcl_union_dcl_eq]
      have hset : ((B : Set N) ∪ Set.range (fun i : Fin p ↦ powFun K (s_init i) b₁)) ∪
            {powFun K r b₁} =
          (B : Set N) ∪ Set.range (fun i : Fin (p + 1) ↦ powFun K (s i) b₁) := by
        ext z
        simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff]
        constructor
        · rintro ((hzB | ⟨i, rfl⟩) | rfl)
          · exact Or.inl hzB
          · exact Or.inr ⟨i.castSucc, rfl⟩
          · exact Or.inr ⟨Fin.last p, rfl⟩
        · rintro (hzB | ⟨j, rfl⟩)
          · exact Or.inl (Or.inl hzB)
          · refine Fin.lastCases ?_ (fun i ↦ ?_) j
            · exact Or.inr rfl
            · exact Or.inl (Or.inr ⟨i, rfl⟩)
      rw [hset]
    have hsub_B_init : (B : Set N) ⊆ (B_init : Set N) := fun a ha ↦ by
      rw [coe_dclElementarySubstructure]
      exact ((realExpansion (restrictedPowerFamily K)).dcl N).le_closure _ (Or.inl ha)
    have hsub_s_init : ∀ i : Fin p, powFun K (s_init i) b₁ ∈ (B_init : Set N) := fun i ↦ by
      rw [coe_dclElementarySubstructure]
      exact ((realExpansion (restrictedPowerFamily K)).dcl N).le_closure _ (Or.inr ⟨i, rfl⟩)
    -- Helper: `lam = k * r - ∑ c_i s_i ≠ 0` whenever `k > 0`
    have hlam_ne : ∀ (k : ℕ) (c : Fin p → ℤ), 0 < k →
        (k : K) * r - ∑ i : Fin p, (c i : K) * s_init i ≠ 0 := fun k c hk heq ↦ by
      let c' : Fin (p + 1) → ℤ := Fin.snoc (fun i ↦ -c i) (k : ℤ)
      have hsum0 : (∑ j : Fin (p + 1), (c' j : K) * s j) = 0 := by
        rw [Fin.sum_univ_castSucc]
        have h1 : (∑ i : Fin p, (c' i.castSucc : K) * s i.castSucc) =
            -(∑ i : Fin p, (c i : K) * s_init i) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [c', Fin.snoc_castSucc, s_init, Fin.init]
          push_cast; ring
        rw [h1]
        have h2 : (c' (Fin.last p) : K) * s (Fin.last p) = (k : K) * r := by
          simp [c', r]
        rw [h2, ← sub_eq_neg_add]
        exact heq
      have hlast0 := hs c' hsum0 (Fin.last p)
      simp only [c', Fin.snoc_last] at hlast0
      omega
    -- Step (a): `powFun K r b₁` has valuation outside `B_init`
    have hval_r : ∀ y ∈ (B_init : Set N), 0 < y → ¬ isPosUnitVal (powFun K r b₁ / y) := by
      intro y hyB hy_pos hyu
      obtain ⟨a, haB, ha_pos, k, c, hk, hvy⟩ := hspan_init y hyB hy_pos
      let w : K := ∑ i : Fin p, (c i : K) * s_init i
      let lam : K := (k : K) * r - w
      have hlam : lam ≠ 0 := hlam_ne k c hk
      have hprod_u : isPosUnitVal ((powFun K r b₁ / y) ^ k * (y ^ k / (a * powFun K w b₁))) :=
        (hyu.pow k).mul hvy
      have hprod_eq :
          (powFun K r b₁ / y) ^ k * (y ^ k / (a * powFun K w b₁)) = powFun K lam b₁ / a := by
        have h1 : (powFun K r b₁) ^ k = powFun K ((k : K) * r) b₁ := by
          rw [← powFun_natCast_exp (K := K) k (powFun_pos_of_pos r hb₁),
            ← powFun_mul_exp r (k : K) hb₁, mul_comm]
        have h2 : powFun K ((k : K) * r) b₁ / powFun K w b₁ = powFun K lam b₁ :=
          (powFun_sub_exp ((k : K) * r) w hb₁).symm
        rw [div_pow, h1, ← h2]
        have hyk_ne : y ^ k ≠ 0 := (pow_pos hy_pos k).ne'
        have hbw_ne : powFun K w b₁ ≠ 0 := (powFun_pos_of_pos w hb₁).ne'
        field_simp [hyk_ne, ha_pos.ne', hbw_ne]
      rw [hprod_eq] at hprod_u
      have hpow_u := powFun_isPosUnitVal lam⁻¹ hprod_u
      have hpow_eq : powFun K lam⁻¹ (powFun K lam b₁ / a) = b₁ / powFun K lam⁻¹ a := by
        rw [powFun_div_arg lam⁻¹ (powFun_pos_of_pos lam hb₁) ha_pos,
          ← powFun_mul_exp lam lam⁻¹ hb₁, mul_inv_cancel₀ hlam, powFun_one_exp hb₁]
      rw [hpow_eq] at hpow_u
      exact hval (powFun K lam⁻¹ a) (hB_pow lam⁻¹ a haB)
        (powFun_pos_of_pos lam⁻¹ ha_pos) hpow_u
    -- Step (b): `g_init` preserves `powFun K w b₁` for every `ℤ`-combination `w` of `s_init`
    have hbw_map : ∀ (c : Fin p → ℤ),
        ∃ hmem : powFun K (∑ i : Fin p, (c i : K) * s_init i) b₁ ∈ (B_init : Set N),
          g_init ⟨powFun K (∑ i : Fin p, (c i : K) * s_init i) b₁, hmem⟩ =
            powFun K (∑ i : Fin p, (c i : K) * s_init i) b₁' := by
      intro c
      have hpow_eqN := powFun_sum_int_mul c s_init hb₁
      have hpow_eqM' := powFun_sum_int_mul c s_init hb₁'
      have hterm_mem : ∀ i : Fin p, (powFun K (s_init i) b₁) ^ (c i) ∈ (B_init : Set N) :=
        fun i ↦ zpow_mem_elementarySubstructure B_init (hsub_s_init i)
          (powFun_pos_of_pos (s_init i) hb₁).ne' (c i)
      have hprod_mem : (∏ i : Fin p, (powFun K (s_init i) b₁) ^ (c i)) ∈ (B_init : Set N) :=
        finProd_mem_elementarySubstructure B_init _ hterm_mem
      have hmem : powFun K (∑ i : Fin p, (c i : K) * s_init i) b₁ ∈ (B_init : Set N) := by
        rw [hpow_eqN]; exact hprod_mem
      refine ⟨hmem, ?_⟩
      have hsub : (⟨powFun K (∑ i : Fin p, (c i : K) * s_init i) b₁, hmem⟩ : B_init) =
          ⟨∏ i : Fin p, (powFun K (s_init i) b₁) ^ (c i), hprod_mem⟩ := Subtype.ext hpow_eqN
      rw [hsub, elemEmb_substructure_map_finProd B_init g_init
        (fun i ↦ ⟨(powFun K (s_init i) b₁) ^ (c i), hterm_mem i⟩) hprod_mem, hpow_eqM']
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [elemEmb_substructure_map_zpow B_init g_init
        ⟨powFun K (s_init i) b₁, hsub_s_init i⟩ (powFun_pos_of_pos (s_init i) hb₁).ne'
        (c i) (hterm_mem i), hg_init_s i]
    -- Step (c): `SameCut B_init g_init (powFun K r b₁) (powFun K r b₁')`
    have hcut_r : SameCut B_init g_init (powFun K r b₁) (powFun K r b₁') := by
      intro y
      have hrN_pos : 0 < powFun K r b₁ := powFun_pos_of_pos r hb₁
      have hrM'_pos : 0 < powFun K r b₁' := powFun_pos_of_pos r hb₁'
      have h0Bi : (0 : N) ∈ (B_init : Set N) := hsub_B_init h0B
      have hg_init0 : g_init ⟨0, h0Bi⟩ = 0 := by
        rw [hg_init_B ⟨0, h0B⟩, hg₀0]
      by_cases hy_pos : 0 < (y : N)
      · have hgy_pos : 0 < g_init y := by
          rw [← hg_init0]
          exact (elemEmb_substructure_map_lt B_init g_init ⟨0, h0Bi⟩ y).mpr hy_pos
        obtain ⟨a, haB, ha_pos, k, c, hk, hvy⟩ := hspan_init y.val y.property hy_pos
        let w : K := ∑ i : Fin p, (c i : K) * s_init i
        let lam : K := (k : K) * r - w
        have hlam : lam ≠ 0 := hlam_ne k c hk
        obtain ⟨n, hn, hlo, hhi⟩ := hvy
        obtain ⟨hbw_mem, hgbw⟩ := hbw_map c
        have hga_pos : 0 < g₀ ⟨a, haB⟩ := by
          rw [← hg₀0]
          exact (elemEmb_substructure_map_lt B g₀ ⟨0, h0B⟩ ⟨a, haB⟩).mpr ha_pos
        -- Transfer unit valuation bounds to `M'` via `g_init`
        have hyk_mem : y.val ^ k ∈ (B_init : Set N) :=
            pow_mem_elementarySubstructure B_init y.property k
        have habw_mem : a * powFun K w b₁ ∈ (B_init : Set N) :=
          mul_mem_elementarySubstructure B_init (hsub_B_init haB) hbw_mem
        have habw_pos : 0 < a * powFun K w b₁ := mul_pos ha_pos (powFun_pos_of_pos w hb₁)
        have hq_mem : y.val ^ k / (a * powFun K w b₁) ∈ (B_init : Set N) :=
          div_mem_elementarySubstructure B_init hyk_mem habw_mem habw_pos.ne'
        have hg_q : g_init ⟨y.val ^ k / (a * powFun K w b₁), hq_mem⟩ =
            (g_init y) ^ k / (g₀ ⟨a, haB⟩ * powFun K w b₁') := by
          rw [elemEmb_substructure_map_div B_init g_init
              ⟨_, hyk_mem⟩ ⟨_, habw_mem⟩ habw_pos.ne',
            elemEmb_substructure_map_pow B_init g_init y k hyk_mem,
            elemEmb_substructure_map_mul B_init g_init
              ⟨a, hsub_B_init haB⟩ ⟨_, hbw_mem⟩ habw_mem,
            hg_init_B ⟨a, haB⟩, hgbw]
        have hlo' : (n : M')⁻¹ ≤ (g_init y) ^ k / (g₀ ⟨a, haB⟩ * powFun K w b₁') := by
          have h1 := (elemEmb_substructure_map_le B_init g_init
            ⟨realEmbed (restrictedPowerFamily K) N ((n : ℝ)⁻¹),
              realEmbed_mem_elementarySubstructure B_init _⟩
            ⟨_, hq_mem⟩).mpr (by simpa only [map_inv₀, map_natCast] using hlo)
          rw [elemEmb_substructure_map_realEmbed, hg_q] at h1
          simpa only [map_inv₀, map_natCast] using h1
        have hhi' : (g_init y) ^ k / (g₀ ⟨a, haB⟩ * powFun K w b₁') ≤ (n : M') := by
          have h1 := (elemEmb_substructure_map_le B_init g_init
            ⟨_, hq_mem⟩
            ⟨realEmbed (restrictedPowerFamily K) N (n : ℝ),
              realEmbed_mem_elementarySubstructure B_init _⟩).mpr
            (by simpa only [map_natCast] using hhi)
          rw [elemEmb_substructure_map_realEmbed, hg_q] at h1
          simpa only [map_natCast] using h1
        -- Pick `m : ℕ`, `0 < m` with `(n : ℝ) < (m : ℝ) ^ |(lam : ℝ)|`
        have habs_pos : (0 : ℝ) < |(lam : ℝ)| := abs_pos.mpr (by exact_mod_cast hlam)
        let t0 : ℝ := ((n : ℝ) + 1) ^ (|(lam : ℝ)|⁻¹)
        let m : ℕ := ⌈t0⌉₊ + 1
        have hm : 0 < m := Nat.succ_pos _
        have ht0_lt_m : t0 < (m : ℝ) := by
          have hceil : t0 ≤ (⌈t0⌉₊ : ℝ) := Nat.le_ceil t0
          push_cast [m]; linarith
        have hm_big : (n : ℝ) < (m : ℝ) ^ |(lam : ℝ)| := by
          have ht0_nn : 0 ≤ t0 := Real.rpow_nonneg (by positivity) _
          have hpow_lt : t0 ^ |(lam : ℝ)| < (m : ℝ) ^ |(lam : ℝ)| :=
            Real.rpow_lt_rpow ht0_nn ht0_lt_m habs_pos
          have ht0_pow : t0 ^ |(lam : ℝ)| = (n : ℝ) + 1 := by
            dsimp only [t0]
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ habs_pos.ne', Real.rpow_one]
          linarith
        let a_star : N := powFun K lam⁻¹ a
        have ha_star_B : a_star ∈ (B : Set N) := hB_pow lam⁻¹ a haB
        have ha_star_pos : 0 < a_star := powFun_pos_of_pos lam⁻¹ ha_pos
        have hga_star : g₀ ⟨a_star, ha_star_B⟩ = powFun K lam⁻¹ (g₀ ⟨a, haB⟩) :=
          hg₀_pow lam⁻¹ ⟨a, haB⟩
        have hcmpN := cmp_powFun_of_unit_bound hy_pos ha_pos hb₁ hn hm hlam hlo hhi hm_big
        have hcmpM' :=
          cmp_powFun_of_unit_bound hgy_pos hga_pos hb₁' hn hm hlam hlo' hhi' hm_big
        have hnot_unit : ¬ isPosUnitVal (b₁ / a_star) := hval a_star ha_star_B ha_star_pos
        have hminv_mem : (m : N)⁻¹ * a_star ∈ (B : Set N) :=
          mul_mem_elementarySubstructure B
            (by simpa only [map_inv₀, map_natCast] using
              realEmbed_mem_elementarySubstructure B ((m : ℝ)⁻¹)) ha_star_B
        have hm_mem : (m : N) * a_star ∈ (B : Set N) :=
          mul_mem_elementarySubstructure B
            (by simpa only [map_natCast] using
              realEmbed_mem_elementarySubstructure B (m : ℝ)) ha_star_B
        have hg_minv : g₀ ⟨(m : N)⁻¹ * a_star, hminv_mem⟩ =
            (m : M')⁻¹ * powFun K lam⁻¹ (g₀ ⟨a, haB⟩) := by
          have hm1 : (m : N)⁻¹ ∈ (B : Set N) := by
            simpa only [map_inv₀, map_natCast] using
              realEmbed_mem_elementarySubstructure B ((m : ℝ)⁻¹)
          rw [elemEmb_substructure_map_mul B g₀ ⟨_, hm1⟩ ⟨a_star, ha_star_B⟩ hminv_mem,
            hga_star]
          congr 1
          have hsub : (⟨(m : N)⁻¹, hm1⟩ : B) =
              ⟨realEmbed (restrictedPowerFamily K) N ((m : ℝ)⁻¹),
                realEmbed_mem_elementarySubstructure B ((m : ℝ)⁻¹)⟩ := by
            apply Subtype.ext; simp only [map_inv₀, map_natCast]
          rw [hsub, elemEmb_substructure_map_realEmbed, map_inv₀, map_natCast]
        have hg_m : g₀ ⟨(m : N) * a_star, hm_mem⟩ =
            (m : M') * powFun K lam⁻¹ (g₀ ⟨a, haB⟩) := by
          have hm1 : (m : N) ∈ (B : Set N) := by
            simpa only [map_natCast] using realEmbed_mem_elementarySubstructure B (m : ℝ)
          rw [elemEmb_substructure_map_mul B g₀ ⟨_, hm1⟩ ⟨a_star, ha_star_B⟩ hm_mem,
            hga_star]
          congr 1
          have hsub : (⟨(m : N), hm1⟩ : B) =
              ⟨realEmbed (restrictedPowerFamily K) N (m : ℝ),
                realEmbed_mem_elementarySubstructure B (m : ℝ)⟩ := by
            apply Subtype.ext; simp only [map_natCast]
          rw [hsub, elemEmb_substructure_map_realEmbed, map_natCast]
        rcases lt_inv_or_lt_of_not_isPosUnitVal hnot_unit with hsmall | hlarge
        · have hbN : b₁ < (m : N)⁻¹ * a_star := (div_lt_iff₀ ha_star_pos).mp (hsmall m hm)
          have hbM' : b₁' < (m : M')⁻¹ * powFun K lam⁻¹ (g₀ ⟨a, haB⟩) := by
            rw [← hg_minv]; exact (hcut ⟨_, hminv_mem⟩).2.mpr hbN
          rcases lt_or_gt_of_ne (show (lam : ℝ) ≠ 0 by exact_mod_cast hlam) with hneg | hpos
          · have h1 := hcmpN.2.2.1 ⟨hneg, hbN⟩
            have h2 := hcmpM'.2.2.1 ⟨hneg, hbM'⟩
            exact ⟨⟨fun _ ↦ h1, fun _ ↦ h2⟩,
              ⟨fun hlt ↦ absurd (hlt.trans h2) (lt_irrefl _),
                fun hlt ↦ absurd (hlt.trans h1) (lt_irrefl _)⟩⟩
          · have h1 := hcmpN.1 ⟨hpos, hbN⟩
            have h2 := hcmpM'.1 ⟨hpos, hbM'⟩
            exact ⟨⟨fun hlt ↦ absurd (hlt.trans h2) (lt_irrefl _),
                fun hlt ↦ absurd (hlt.trans h1) (lt_irrefl _)⟩,
              ⟨fun _ ↦ h1, fun _ ↦ h2⟩⟩
        · have hbN : (m : N) * a_star < b₁ := (lt_div_iff₀ ha_star_pos).mp (hlarge m hm)
          have hbM' : (m : M') * powFun K lam⁻¹ (g₀ ⟨a, haB⟩) < b₁' := by
            rw [← hg_m]; exact (hcut ⟨_, hm_mem⟩).1.mpr hbN
          rcases lt_or_gt_of_ne (show (lam : ℝ) ≠ 0 by exact_mod_cast hlam) with hneg | hpos
          · have h1 := hcmpN.2.2.2 ⟨hneg, hbN⟩
            have h2 := hcmpM'.2.2.2 ⟨hneg, hbM'⟩
            exact ⟨⟨fun hlt ↦ absurd (hlt.trans h2) (lt_irrefl _),
                fun hlt ↦ absurd (hlt.trans h1) (lt_irrefl _)⟩,
              ⟨fun _ ↦ h1, fun _ ↦ h2⟩⟩
          · have h1 := hcmpN.2.1 ⟨hpos, hbN⟩
            have h2 := hcmpM'.2.1 ⟨hpos, hbM'⟩
            exact ⟨⟨fun _ ↦ h1, fun _ ↦ h2⟩,
              ⟨fun hlt ↦ absurd (hlt.trans h2) (lt_irrefl _),
                fun hlt ↦ absurd (hlt.trans h1) (lt_irrefl _)⟩⟩
      · push Not at hy_pos
        have hgy_le : g_init y ≤ 0 := by
          rw [← hg_init0]
          exact (elemEmb_substructure_map_le B_init g_init y ⟨0, h0Bi⟩).mpr hy_pos
        have h1 : (y : N) < powFun K r b₁ := lt_of_le_of_lt hy_pos hrN_pos
        have h2 : g_init y < powFun K r b₁' := lt_of_le_of_lt hgy_le hrM'_pos
        exact ⟨⟨fun _ ↦ h1, fun _ ↦ h2⟩,
          ⟨fun hlt ↦ absurd (hlt.trans h2) (lt_irrefl _),
            fun hlt ↦ absurd (hlt.trans h1) (lt_irrefl _)⟩⟩
    -- Step (d): Apply 1-point o-minimal cut extension + ValuationProp!
    obtain ⟨g_step, ⟨hg_step_init, hg_step_r⟩, hg_step_uniq⟩ :=
      exists_unique_elemEmb_dcl_insert_of_sameCut B_init g_init hcut_r
    have hBs_sub_step : (Bs : Set N) ⊆ (B_step : Set N) := hB_set_eq.symm.subset
    have hstep_sub_Bs : (B_step : Set N) ⊆ (Bs : Set N) := hB_set_eq.subset
    refine ⟨?_, ?_⟩
    · refine ⟨resEmbRestrict hBs_sub_step g_step, ⟨?_, ?_⟩, ?_⟩
      · intro a
        have h1 := hg_step_init ⟨a.val, hsub_B_init a.property⟩
        rw [hg_init_B a] at h1
        exact h1
      · intro j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · exact hg_step_r
        · have h1 := hg_step_init ⟨powFun K (s_init i) b₁, hsub_s_init i⟩
          rw [hg_init_s i] at h1
          exact h1
      · intro h ⟨hhB, hhs⟩
        have hstep_eq : resEmbRestrict hstep_sub_Bs h = g_step := by
          apply hg_step_uniq (resEmbRestrict hstep_sub_Bs h)
          refine ⟨?_, hhs (Fin.last p)⟩
          have hinit_sub : (B_init : Set N) ⊆ (Bs : Set N) := fun x hx ↦
            hstep_sub_Bs (by
              rw [coe_dclElementarySubstructure]
              exact ((realExpansion (restrictedPowerFamily K)).dcl N).le_closure _ (Or.inl hx))
          have h_eq : resEmbRestrict hinit_sub h = g_init :=
            hg_init_uniq (resEmbRestrict hinit_sub h) ⟨hhB, fun i ↦ hhs i.castSucc⟩
          intro a
          exact congrArg
            (fun f : B_init ↪ₑ[realExpansion (restrictedPowerFamily K)] M' ↦ f a) h_eq
        ext x
        exact congrArg
          (fun f : B_step ↪ₑ[realExpansion (restrictedPowerFamily K)] M' ↦
            f ⟨x.val, hBs_sub_step x.property⟩) hstep_eq
    · intro y hy hy_pos
      have hy_step : y ∈ (B_step : Set N) := hBs_sub_step hy
      rw [coe_dclElementarySubstructure] at hy_step
      obtain ⟨f, hf_def, hfb⟩ := exists_definableFun_of_mem_dcl_insert B_init hy_step
      obtain ⟨u, huB, hu_pos, m, k₁, hk₁, hunit1⟩ :=
        exists_rat_valuation_of_not_mem_valGroup B_init (powFun_pos_of_pos r hb₁) hval_r hf_def
          (hfb.symm ▸ hy_pos)
      rw [hfb] at hunit1
      obtain ⟨a, haB, ha_pos, k₂, c₂, hk₂, hunit2⟩ := hspan_init u huB hu_pos
      let w₂ : K := ∑ i : Fin p, (c₂ i : K) * s_init i
      let c_new : Fin (p + 1) → ℤ := Fin.snoc c₂ (m * (k₂ : ℤ))
      refine ⟨a, haB, ha_pos, k₁ * k₂, c_new, Nat.mul_pos hk₁ hk₂, ?_⟩
      have hprod := (hunit1.pow k₂).mul hunit2
      have hsum_eq :
          (∑ i : Fin (p + 1), (c_new i : K) * s i) =
            w₂ + ((m * (k₂ : ℤ) : ℤ) : K) * r := by
        rw [Fin.sum_univ_castSucc]
        simp [c_new, w₂, s_init, Fin.init, r]
      have hpow_m :
          ((powFun K r b₁) ^ m) ^ k₂ = powFun K (((m * (k₂ : ℤ) : ℤ) : K) * r) b₁ := by
        rw [← zpow_natCast, ← zpow_mul,
          ← powFun_intCast_exp (K := K) _ (powFun_pos_of_pos r hb₁),
          ← powFun_mul_exp r _ hb₁, mul_comm]
      have hprod_eq :
          (y ^ k₁ / (u * (powFun K r b₁) ^ m)) ^ k₂ * (u ^ k₂ / (a * powFun K w₂ b₁)) =
            y ^ (k₁ * k₂) /
              (a * powFun K (∑ i : Fin (p + 1), (c_new i : K) * s i) b₁) := by
        rw [hsum_eq, powFun_add_exp w₂ _ hb₁, ← hpow_m, div_pow, mul_pow, ← pow_mul]
        have hu_ne : u ^ k₂ ≠ 0 := (pow_pos hu_pos k₂).ne'
        have hm_ne : ((powFun K r b₁) ^ m) ^ k₂ ≠ 0 :=
          (pow_pos (zpow_pos (powFun_pos_of_pos r hb₁) m) k₂).ne'
        have hw₂_ne : powFun K w₂ b₁ ≠ 0 := (powFun_pos_of_pos w₂ hb₁).ne'
        field_simp [hu_ne, hm_ne, ha_pos.ne', hw₂_ne]
      rwa [← hprod_eq]

end TupleExtension

end Real
