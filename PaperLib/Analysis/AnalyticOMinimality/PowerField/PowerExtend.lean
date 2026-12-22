module

public import PaperLib.Analysis.AnalyticOMinimality.PowerField.PowerBasis

/-!
# Full Power-Closed Elementary Extension for Models of $\mathbb{R}^K$

Constructs power-closed `L_res`-elementary extensions for models of `powerFunctionFamily K`:
1. `powFun_mem_dcl_of_intIndep_span`: rational-span closure and preservation of `powFun K r b₁`.
2. `exists_pow_ext_valStep`: full power-closed extension along a new valuation element `b₁` via
   directed union of finite `ℤ`-independent tuples, yielding Global Valuation Span.
3. `exists_pow_ext_with_target`: power-closed extension realizing any given cut `(b, b')` using
   Pillay–Steinhorn Steinitz exchange (`hasSteinitzExchange_dcl`).
4. `exists_pow_ext_step` & `exists_pow_ext_tuple`: universe-polymorphic compactness-driven
   extensions absorbing any single element or finite tuple into a power-closed `L_res`-substructure.
-/

@[expose] public section

namespace Real

open FirstOrder FirstOrder.Language Set Filter

universe u w

/-! ### 1. Embedding Helpers and Rational-Span Power Preservation -/

section SpanAndHelpers

/-- Every `L_pow`-embedding preserves `powFun K r`. -/
lemma powEmb_map_powFun {K : Subfield ℝ} {P Q : Type*}
    [(realExpansion (powerFunctionFamily K)).Structure P]
    [(realExpansion (powerFunctionFamily K)).Structure Q]
    (f : P ↪[realExpansion (powerFunctionFamily K)] Q) (r : K) (x : P) :
    f (powFun K r x) = powFun K r (f x) := by
  have h := f.map_fun (powFunSym K r) ![x]
  have harg : (⇑f ∘ ![x]) = ![f x] := by
    funext i; fin_cases i; rfl
  change f (Structure.funMap (powFunSym K r) ![x]) = Structure.funMap (powFunSym K r) ![f x]
  rw [h, harg]

private lemma resModelFacts (K : Subfield ℝ) (P : Type*)
    [Field P] [LinearOrder P] [IsStrictOrderedRing P]
    [(realExpansion (powerFunctionFamily K)).Structure P]
    [CompatibleRealExpansion (powerFunctionFamily K) P]
    [P ⊨ realExpansionTheory (powerFunctionFamily K)] :
    let _ := resStructureOfPow K P
    CompatibleRealExpansion (restrictedPowerFamily K) P ∧
      P ⊨ realExpansionTheory (restrictedPowerFamily K) :=
  let _ := resStructureOfPow K P
  ⟨compatibleRealExpansion_resStructureOfPow,
    models_restrictedPowerFamily_of_models_powerFunctionFamily⟩

/-- If `(D : K) * r = ∑ i, (c i : K) * s i` with `D > 0` and `gs : ResEmb K M' Bs` maps each
`powFun K (s i) b₁ ↦ powFun K (s i) b₁'`, then `powFun K r b₁ ∈ Bs` and
`gs ⟨powFun K r b₁, _⟩ = powFun K r b₁'`. -/
lemma powFun_mem_dcl_of_intIndep_span {K : Subfield ℝ} {N M' : Type*}
    [Field N] [LinearOrder N] [IsStrictOrderedRing N]
    [(realExpansion (powerFunctionFamily K)).Structure N]
    [CompatibleRealExpansion (powerFunctionFamily K) N]
    [N ⊨ realExpansionTheory (powerFunctionFamily K)]
    [Field M'] [LinearOrder M'] [IsStrictOrderedRing M']
    [(realExpansion (powerFunctionFamily K)).Structure M']
    [CompatibleRealExpansion (powerFunctionFamily K) M']
    [M' ⊨ realExpansionTheory (powerFunctionFamily K)]
    (Bs : ResSub K N) (gs : ResEmb K M' Bs)
    {b₁ : N} (hb₁ : 0 < b₁) {b₁' : M'} (hb₁' : 0 < b₁')
    {p : ℕ} (s : Fin p → K)
    (hs_mem : ∀ i : Fin p, powFun K (s i) b₁ ∈ (Bs : Set N))
    (hgs : ∀ i : Fin p, gs ⟨powFun K (s i) b₁, hs_mem i⟩ = powFun K (s i) b₁')
    (r : K) {D : ℕ} (c : Fin p → ℤ) (hD : 0 < D)
    (hDr : (D : K) * r = ∑ i : Fin p, (c i : K) * s i) :
    ∃ hmem : powFun K r b₁ ∈ (Bs : Set N),
      gs ⟨powFun K r b₁, hmem⟩ = powFun K r b₁' := by
  let _ := resStructureOfPow K N
  let _ := resStructureOfPow K M'
  obtain ⟨_, _⟩ := resModelFacts K N
  obtain ⟨_, _⟩ := resModelFacts K M'
  have hterm_mem : ∀ i : Fin p, (powFun K (s i) b₁) ^ (c i) ∈ (Bs : Set N) := fun i ↦
    zpow_mem_elementarySubstructure Bs (hs_mem i) (powFun_pos_of_pos (s i) hb₁).ne' (c i)
  let P : N := ∏ i : Fin p, (powFun K (s i) b₁) ^ (c i)
  have hP_mem : P ∈ (Bs : Set N) := finProd_mem_elementarySubstructure Bs _ hterm_mem
  have hpow_eqN : (powFun K r b₁) ^ D = P := by
    rw [← powFun_natCast_exp (K := K) D (powFun_pos_of_pos r hb₁),
      ← powFun_mul_exp r (D : K) hb₁, mul_comm, hDr, powFun_sum_int_mul c s hb₁]
  have h0Bs : (0 : N) ∈ (Bs : Set N) := by
    simpa only [map_zero] using realEmbed_mem_elementarySubstructure Bs (0 : ℝ)
  have _ : (realExpansion (restrictedPowerFamily K)).OrderedStructure N :=
    orderedStructure_of_compatibleRealExpansion
  have hmem : powFun K r b₁ ∈ (Bs : Set N) := by
    rw [← Bs.dcl_eq, mem_dcl_iff, Set.Definable₁]
    have hpos_def :=
      ((realExpansion (restrictedPowerFamily K)).definableFun_const (Fin 1) h0Bs).definable_lt
        (Set.DefinableFun.proj (realExpansion (restrictedPowerFamily K)) (i := (0 : Fin 1)))
    have hpow_def :=
      (definableFun_pow_unary (g := id) Bs
          (Set.DefinableFun.proj (realExpansion (restrictedPowerFamily K))
            (i := (0 : Fin 1))) D).ofPred_eq
        ((realExpansion (restrictedPowerFamily K)).definableFun_const (Fin 1) hP_mem)
    convert hpos_def.inter hpow_def using 1
    ext v
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, id_eq]
    constructor
    · intro hv
      rw [hv]
      exact ⟨powFun_pos_of_pos r hb₁, hpow_eqN⟩
    · rintro ⟨hv_pos, hv_pow⟩
      exact (pow_left_inj₀ hv_pos.le (powFun_pos_of_pos r hb₁).le hD.ne').mp
        (hv_pow.trans hpow_eqN.symm)
  refine ⟨hmem, ?_⟩
  have hgs0 : gs ⟨0, h0Bs⟩ = 0 := by
    have hsub : (⟨0, h0Bs⟩ : Bs) =
        ⟨realEmbed (restrictedPowerFamily K) N 0,
          realEmbed_mem_elementarySubstructure Bs 0⟩ := by
      apply Subtype.ext; simp only [map_zero]
    rw [hsub, elemEmb_substructure_map_realEmbed, map_zero]
  have hgy_pos : 0 < gs ⟨powFun K r b₁, hmem⟩ := by
    rw [← hgs0]
    exact (elemEmb_substructure_map_lt Bs gs ⟨0, h0Bs⟩ ⟨powFun K r b₁, hmem⟩).mpr
      (powFun_pos_of_pos r hb₁)
  have hpow_mem : (powFun K r b₁) ^ D ∈ (Bs : Set N) :=
    pow_mem_elementarySubstructure Bs hmem D
  have hpow_eqM' : (gs ⟨powFun K r b₁, hmem⟩) ^ D = (powFun K r b₁') ^ D := by
    rw [← elemEmb_substructure_map_pow Bs gs ⟨powFun K r b₁, hmem⟩ D hpow_mem]
    have hsub : (⟨(powFun K r b₁) ^ D, hpow_mem⟩ : Bs) = ⟨P, hP_mem⟩ :=
      Subtype.ext hpow_eqN
    rw [hsub, elemEmb_substructure_map_finProd Bs gs
      (fun i ↦ ⟨(powFun K (s i) b₁) ^ (c i), hterm_mem i⟩) hP_mem]
    have hprod_eq : (∏ i : Fin p, gs ⟨(powFun K (s i) b₁) ^ (c i), hterm_mem i⟩) =
        ∏ i : Fin p, (powFun K (s i) b₁') ^ (c i) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [elemEmb_substructure_map_zpow Bs gs ⟨powFun K (s i) b₁, hs_mem i⟩
        (powFun_pos_of_pos (s i) hb₁).ne' (c i) (hterm_mem i), hgs i]
    rw [hprod_eq, ← powFun_sum_int_mul c s hb₁', ← hDr, mul_comm,
      powFun_mul_exp r (D : K) hb₁', powFun_natCast_exp (K := K) D (powFun_pos_of_pos r hb₁')]
  exact (pow_left_inj₀ hgy_pos.le (powFun_pos_of_pos r hb₁').le hD.ne').mp hpow_eqM'

end SpanAndHelpers

/-! ### 2. Full Power-Closed Valuation Step -/

section ValStep

/-- **Full Power-Closed Valuation Extension**: given `b₁ > 0` whose valuation lies outside `B`
and `b₁' : M'` realizing the same order cut over `B` via `g₀`, the `L_res`-definable closure
`B_all = dcl(B ∪ {powFun K r b₁ | r ∈ K})` is closed under all powers `powFun K`, satisfies
Global Valuation Span over `B` and `b₁`, and carries an `L_res`-elementary embedding
`g_all : B_all ↪ₑ M'` extending `g₀`, mapping `powFun K r b₁ ↦ powFun K r b₁'`, and
preserving `powFun K` on all of `B_all`. -/
theorem exists_pow_ext_valStep {K : Subfield ℝ} {N M' : Type*}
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
      (resStructureOfPow K M') B g₀ b₁ b₁') :
    ∃ (B_all : ResSub K N) (hsub : (B : Set N) ⊆ (B_all : Set N))
      (hb₁_pow_mem : ∀ r : K, powFun K r b₁ ∈ (B_all : Set N))
      (hB_all_pow : ∀ r : K, ∀ y ∈ (B_all : Set N), powFun K r y ∈ (B_all : Set N))
      (g_all : ResEmb K M' B_all),
      (∀ a : B, g_all ⟨a.val, hsub a.property⟩ = g₀ a) ∧
      (∀ r : K, g_all ⟨powFun K r b₁, hb₁_pow_mem r⟩ = powFun K r b₁') ∧
      (∀ (r : K) (y : B_all),
        g_all ⟨powFun K r y.val, hB_all_pow r y.val y.property⟩ = powFun K r (g_all y)) ∧
      (∀ y ∈ (B_all : Set N), 0 < y →
        ∃ a ∈ (B : Set N), 0 < a ∧ ∃ (k : ℕ) (w : K), 0 < k ∧
          isPosUnitVal (y ^ k / (a * powFun K w b₁))) ∧
      ((B_all : Set N) =
        @Language.dcl (realExpansion (restrictedPowerFamily K)) N (resStructureOfPow K N)
          ((B : Set N) ∪ Set.range (fun r : K ↦ powFun K r b₁))) := by
  classical
  let _ := resStructureOfPow K N
  let _ := resStructureOfPow K M'
  obtain ⟨_, _⟩ := resModelFacts K N
  obtain ⟨_, _⟩ := resModelFacts K M'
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
  let B_all : ResSub K N :=
    dclElementarySubstructure (F := restrictedPowerFamily K) (N := N)
      ((B : Set N) ∪ Set.range (fun r : K ↦ powFun K r b₁))
  have hB_all_coe : (B_all : Set N) =
      (realExpansion (restrictedPowerFamily K)).dcl N
        ((B : Set N) ∪ Set.range (fun r : K ↦ powFun K r b₁)) :=
    coe_dclElementarySubstructure _
  have hsub_B : (B : Set N) ⊆ (B_all : Set N) := fun a ha ↦ by
    rw [hB_all_coe]
    exact ((realExpansion (restrictedPowerFamily K)).dcl N).le_closure _ (Or.inl ha)
  have hb₁_pow_mem : ∀ r : K, powFun K r b₁ ∈ (B_all : Set N) := fun r ↦ by
    rw [hB_all_coe]
    exact ((realExpansion (restrictedPowerFamily K)).dcl N).le_closure _ (Or.inr ⟨r, rfl⟩)
  -- Family of finite `ℤ`-independent substructures and their unique embeddings
  let BsOf : ∀ (p : ℕ), (Fin p → K) → ResSub K N := fun p s ↦
    dclElementarySubstructure (F := restrictedPowerFamily K) (N := N)
      ((B : Set N) ∪ Set.range (fun i : Fin p ↦ powFun K (s i) b₁))
  have htuple := fun (p : ℕ) (s : Fin p → K) (hs : IntIndep s) ↦
    exists_unique_elemEmb_intIndep_tuple B hB_pow g₀ hg₀_pow hb₁ hval hcut s hs
  let gsOf : ∀ (p : ℕ) (s : Fin p → K), IntIndep s → ResEmb K M' (BsOf p s) :=
    fun p s hs ↦ (htuple p s hs).1.choose
  have hgsOf_B : ∀ (p : ℕ) (s : Fin p → K) (hs : IntIndep s) (a : B),
      gsOf p s hs ⟨a.val, by
        change a.val ∈ (BsOf p s : Set N); rw [coe_dclElementarySubstructure]
        exact ((realExpansion (restrictedPowerFamily K)).dcl N).le_closure _ (Or.inl a.property)⟩ =
        g₀ a :=
    fun p s hs ↦ (htuple p s hs).1.choose_spec.1.1
  have hgsOf_s : ∀ (p : ℕ) (s : Fin p → K) (hs : IntIndep s) (i : Fin p),
      gsOf p s hs ⟨powFun K (s i) b₁, by
        change powFun K (s i) b₁ ∈ (BsOf p s : Set N); rw [coe_dclElementarySubstructure]
        exact ((realExpansion (restrictedPowerFamily K)).dcl N).le_closure _
          (Or.inr ⟨i, rfl⟩)⟩ = powFun K (s i) b₁' :=
    fun p s hs ↦ (htuple p s hs).1.choose_spec.1.2
  have hgsOf_uniq : ∀ (p : ℕ) (s : Fin p → K) (hs : IntIndep s) (h : ResEmb K M' (BsOf p s)),
      (∀ a : B, h ⟨a.val, by
        change a.val ∈ (BsOf p s : Set N); rw [coe_dclElementarySubstructure]
        exact ((realExpansion (restrictedPowerFamily K)).dcl N).le_closure _ (Or.inl a.property)⟩ =
        g₀ a) →
      (∀ i : Fin p, h ⟨powFun K (s i) b₁, by
        change powFun K (s i) b₁ ∈ (BsOf p s : Set N); rw [coe_dclElementarySubstructure]
        exact ((realExpansion (restrictedPowerFamily K)).dcl N).le_closure _
          (Or.inr ⟨i, rfl⟩)⟩ = powFun K (s i) b₁') →
      h = gsOf p s hs :=
    fun p s hs h hB hs' ↦ (htuple p s hs).1.choose_spec.2 h ⟨hB, hs'⟩
  have hgsOf_span : ∀ (p : ℕ) (s : Fin p → K) (hs : IntIndep s) (y : N),
      y ∈ (BsOf p s : Set N) → 0 < y →
      ∃ a ∈ (B : Set N), 0 < a ∧ ∃ (k : ℕ) (c : Fin p → ℤ), 0 < k ∧
        isPosUnitVal (y ^ k / (a * powFun K (∑ i : Fin p, (c i : K) * s i) b₁)) :=
    fun p s hs y hy hy_pos ↦ (htuple p s hs).2 y hy hy_pos
  -- Step 1: Coherence of `gsOf` on overlapping finite `ℤ`-independent tuples
  have hcohere : ∀ (p₁ : ℕ) (s₁ : Fin p₁ → K) (hs₁ : IntIndep s₁)
      (p₂ : ℕ) (s₂ : Fin p₂ → K) (hs₂ : IntIndep s₂) (x : N)
      (hx₁ : x ∈ (BsOf p₁ s₁ : Set N)) (hx₂ : x ∈ (BsOf p₂ s₂ : Set N)),
      gsOf p₁ s₁ hs₁ ⟨x, hx₁⟩ = gsOf p₂ s₂ hs₂ ⟨x, hx₂⟩ := by
    intro p₁ s₁ hs₁ p₂ s₂ hs₂ x hx₁ hx₂
    let T : Finset K := Finset.univ.image s₁ ∪ Finset.univ.image s₂
    obtain ⟨p₃, s₃, hs₃, hspan₃⟩ := exists_intIndep_span_finset T
    have hEmbed : ∀ (pk : ℕ) (sk : Fin pk → K) (hsk : IntIndep sk),
        (∀ i : Fin pk, sk i ∈ T) →
        ∃ hsub : (BsOf pk sk : Set N) ⊆ (BsOf p₃ s₃ : Set N),
          ∀ (z : N) (hz : z ∈ (BsOf pk sk : Set N)),
            gsOf pk sk hsk ⟨z, hz⟩ = gsOf p₃ s₃ hs₃ ⟨z, hsub hz⟩ := by
      intro pk sk hsk hskT
      have hs₃_mem : ∀ j : Fin p₃,
          powFun K (s₃ j) b₁ ∈ (BsOf p₃ s₃ : Set N) := fun j ↦ by
        rw [coe_dclElementarySubstructure]
        exact ((realExpansion (restrictedPowerFamily K)).dcl N).le_closure _ (Or.inr ⟨j, rfl⟩)
      have hsk_in : ∀ i : Fin pk,
          ∃ hmem : powFun K (sk i) b₁ ∈ (BsOf p₃ s₃ : Set N),
            gsOf p₃ s₃ hs₃ ⟨powFun K (sk i) b₁, hmem⟩ = powFun K (sk i) b₁' := by
        intro i
        obtain ⟨D, c, hD, hDr⟩ := hspan₃ (sk i) (hskT i)
        exact powFun_mem_dcl_of_intIndep_span (BsOf p₃ s₃) (gsOf p₃ s₃ hs₃)
          hb₁ hb₁' s₃ hs₃_mem (hgsOf_s p₃ s₃ hs₃) (sk i) c hD hDr
      have hsub : (BsOf pk sk : Set N) ⊆ (BsOf p₃ s₃ : Set N) := by
        rw [coe_dclElementarySubstructure, ← (BsOf p₃ s₃).dcl_eq]
        refine ((realExpansion (restrictedPowerFamily K)).dcl N).monotone ?_
        rintro z (hzB | ⟨i, rfl⟩)
        · rw [coe_dclElementarySubstructure]
          exact ((realExpansion (restrictedPowerFamily K)).dcl N).le_closure _ (Or.inl hzB)
        · exact (hsk_in i).1
      have heq : resEmbRestrict hsub (gsOf p₃ s₃ hs₃) = gsOf pk sk hsk :=
        hgsOf_uniq pk sk hsk (resEmbRestrict hsub (gsOf p₃ s₃ hs₃))
          (fun a ↦ hgsOf_B p₃ s₃ hs₃ a)
          (fun i ↦ (hsk_in i).2)
      refine ⟨hsub, fun z hz ↦ ?_⟩
      exact (congrArg
        (fun f : ResEmb K M' (BsOf pk sk) ↦ f ⟨z, hz⟩) heq).symm
    obtain ⟨hsub₁, heq₁⟩ := hEmbed p₁ s₁ hs₁ fun i ↦
      Finset.mem_union_left _ (Finset.mem_image_of_mem s₁ (Finset.mem_univ i))
    obtain ⟨hsub₂, heq₂⟩ := hEmbed p₂ s₂ hs₂ fun i ↦
      Finset.mem_union_right _ (Finset.mem_image_of_mem s₂ (Finset.mem_univ i))
    rw [heq₁ x hx₁, heq₂ x hx₂]
  -- Step 2: Finite covering of any `F : Finset B_all` by a single `BsOf p s`
  have hcover : ∀ (F : Finset B_all),
      ∃ (p : ℕ) (s : Fin p → K) (_ : IntIndep s),
        ∀ x ∈ F, x.val ∈ (BsOf p s : Set N) := by
    intro F
    have hx_fin : ∀ x : B_all, ∃ A₀ : Finset N,
        (A₀ : Set N) ⊆ (B : Set N) ∪ Set.range (fun r : K ↦ powFun K r b₁) ∧
        x.val ∈ (realExpansion (restrictedPowerFamily K)).dcl N (A₀ : Set N) := fun x ↦ by
      have hx : x.val ∈ (realExpansion (restrictedPowerFamily K)).dcl N
          ((B : Set N) ∪ Set.range (fun r : K ↦ powFun K r b₁)) := by
        rw [← hB_all_coe]; exact x.property
      exact mem_dcl_iff_exists_finset.mp hx
    choose A₀ hA₀_sub hx_dcl using hx_fin
    let expOf : N → Finset K := fun z ↦
      if h : ∃ r : K, powFun K r b₁ = z then {h.choose} else ∅
    let T : Finset K := F.biUnion fun x ↦ (A₀ x).biUnion expOf
    obtain ⟨p, s, hs, hspan⟩ := exists_intIndep_span_finset T
    have hs_mem : ∀ j : Fin p, powFun K (s j) b₁ ∈ (BsOf p s : Set N) := fun j ↦ by
      rw [coe_dclElementarySubstructure]
      exact ((realExpansion (restrictedPowerFamily K)).dcl N).le_closure _ (Or.inr ⟨j, rfl⟩)
    refine ⟨p, s, hs, fun x hxF ↦ ?_⟩
    rw [← (BsOf p s).dcl_eq]
    refine ((realExpansion (restrictedPowerFamily K)).dcl N).monotone ?_ (hx_dcl x)
    intro z hz
    rcases hA₀_sub x hz with hzB | ⟨r, rfl⟩
    · rw [coe_dclElementarySubstructure]
      exact ((realExpansion (restrictedPowerFamily K)).dcl N).le_closure _ (Or.inl hzB)
    · have hex : ∃ r' : K, powFun K r' b₁ = powFun K r b₁ := ⟨r, rfl⟩
      have hr'_T : hex.choose ∈ T := by
        refine Finset.mem_biUnion.mpr
          ⟨x, hxF, Finset.mem_biUnion.mpr ⟨powFun K r b₁, hz, ?_⟩⟩
        simp only [expOf, hex, ↓reduceDIte, Finset.mem_singleton]
      obtain ⟨D, c, hD, hDr⟩ := hspan hex.choose hr'_T
      have hmem := (powFun_mem_dcl_of_intIndep_span (BsOf p s) (gsOf p s hs) hb₁ hb₁' s
        hs_mem (hgsOf_s p s hs) hex.choose c hD hDr).1
      rwa [hex.choose_spec] at hmem
  -- Step 3: Glue the directed family into `g_all : ResEmb K M' B_all`
  have hsingle : ∀ x : B_all,
      ∃ (p : ℕ) (s : Fin p → K) (_ : IntIndep s), x.val ∈ (BsOf p s : Set N) := fun x ↦ by
    obtain ⟨p, s, hs, hsub⟩ := hcover {x}
    exact ⟨p, s, hs, hsub x (Finset.mem_singleton_self x)⟩
  let g_all_fun : B_all → M' := fun x ↦
    let p := (hsingle x).choose
    let s := (hsingle x).choose_spec.choose
    let hs := (hsingle x).choose_spec.choose_spec.choose
    let hx := (hsingle x).choose_spec.choose_spec.choose_spec
    gsOf p s hs ⟨x.val, hx⟩
  have hg_all_eq : ∀ (p : ℕ) (s : Fin p → K) (hs : IntIndep s) (x : B_all)
      (hx : x.val ∈ (BsOf p s : Set N)), g_all_fun x = gsOf p s hs ⟨x.val, hx⟩ := by
    intro p s hs x hx
    exact hcohere (hsingle x).choose (hsingle x).choose_spec.choose
      (hsingle x).choose_spec.choose_spec.choose p s hs x.val
      (hsingle x).choose_spec.choose_spec.choose_spec hx
  let g_all : ResEmb K M' B_all :=
    { toFun := g_all_fun
      map_formula' := fun {m} φ xs ↦ by
        obtain ⟨p, s, hs, hF⟩ := hcover (Finset.univ.image xs)
        have hxi : ∀ i : Fin m, (xs i).val ∈ (BsOf p s : Set N) := fun i ↦
          hF (xs i) (Finset.mem_image_of_mem xs (Finset.mem_univ i))
        have hcomp : g_all_fun ∘ xs =
            (gsOf p s hs) ∘ (fun i : Fin m ↦ (⟨(xs i).val, hxi i⟩ : BsOf p s)) := by
          funext i
          exact hg_all_eq p s hs (xs i) (hxi i)
        rw [hcomp]
        have h1 := elemEmb_substructure_map_formula (BsOf p s) (gsOf p s hs) φ
          (fun i ↦ ⟨(xs i).val, hxi i⟩)
        exact h1.trans (B_all.subtype.map_formula φ xs) }
  -- Step 4: Verify extension on `B`, evaluation on `powFun K r b₁`, and Global Valuation Span
  have hg_all_B : ∀ a : B, g_all ⟨a.val, hsub_B a.property⟩ = g₀ a := by
    intro a
    have h0_indep : IntIndep (Fin.elim0 : Fin 0 → K) := fun _ _ i ↦ i.elim0
    have ha0 : a.val ∈ (BsOf 0 Fin.elim0 : Set N) := by
      rw [coe_dclElementarySubstructure]
      exact ((realExpansion (restrictedPowerFamily K)).dcl N).le_closure _ (Or.inl a.property)
    change g_all_fun ⟨a.val, hsub_B a.property⟩ = g₀ a
    rw [hg_all_eq 0 Fin.elim0 h0_indep ⟨a.val, hsub_B a.property⟩ ha0]
    exact hgsOf_B 0 Fin.elim0 h0_indep a
  have hg_all_b1 : ∀ r : K, g_all ⟨powFun K r b₁, hb₁_pow_mem r⟩ = powFun K r b₁' := by
    intro r
    obtain ⟨p, s, hs, hspan⟩ := exists_intIndep_span_finset ({r} : Finset K)
    obtain ⟨D, c, hD, hDr⟩ := hspan r (Finset.mem_singleton_self r)
    have hs_mem : ∀ j : Fin p, powFun K (s j) b₁ ∈ (BsOf p s : Set N) := fun j ↦ by
      rw [coe_dclElementarySubstructure]
      exact ((realExpansion (restrictedPowerFamily K)).dcl N).le_closure _ (Or.inr ⟨j, rfl⟩)
    obtain ⟨hmem, hmap⟩ := powFun_mem_dcl_of_intIndep_span (BsOf p s) (gsOf p s hs)
      hb₁ hb₁' s hs_mem (hgsOf_s p s hs) r c hD hDr
    change g_all_fun ⟨powFun K r b₁, hb₁_pow_mem r⟩ = powFun K r b₁'
    rw [hg_all_eq p s hs ⟨powFun K r b₁, hb₁_pow_mem r⟩ hmem, hmap]
  have hval_span : ∀ y ∈ (B_all : Set N), 0 < y →
      ∃ a ∈ (B : Set N), 0 < a ∧ ∃ (k : ℕ) (w : K), 0 < k ∧
        isPosUnitVal (y ^ k / (a * powFun K w b₁)) := by
    intro y hy hy_pos
    obtain ⟨p, s, hs, hy_s⟩ := hsingle ⟨y, hy⟩
    obtain ⟨a, haB, ha_pos, k, c, hk, hunit⟩ := hgsOf_span p s hs y hy_s hy_pos
    exact ⟨a, haB, ha_pos, k, ∑ i : Fin p, (c i : K) * s i, hk, hunit⟩
  -- Step 5: Power closure and preservation on all of `B_all`
  have h0_all : (0 : N) ∈ (B_all : Set N) := hsub_B h0B
  have hg_all0 : g_all ⟨0, h0_all⟩ = 0 := by
    rw [hg_all_B ⟨0, h0B⟩, hg₀0]
  have hpow_all : ∀ (r : K) (y : B_all),
      ∃ hmem : powFun K r y.val ∈ (B_all : Set N),
        g_all ⟨powFun K r y.val, hmem⟩ = powFun K r (g_all y) := by
    intro r y
    by_cases hy_pos : 0 < y.val
    · obtain ⟨a, haB, ha_pos, k, w, hk, hunit⟩ := hval_span y.val y.property hy_pos
      let c : N := a * powFun K w b₁
      have hc_mem : c ∈ (B_all : Set N) :=
        mul_mem_elementarySubstructure B_all (hsub_B haB) (hb₁_pow_mem w)
      have hc_pos : 0 < c := mul_pos ha_pos (powFun_pos_of_pos w hb₁)
      have hc_pow : ∀ s : K, powFun K s c ∈ (B_all : Set N) := fun s ↦ by
        have hmul_eq : powFun K s c = powFun K s a * powFun K (w * s) b₁ := by
          dsimp only [c]
          rw [powFun_mul_arg s ha_pos (powFun_pos_of_pos w hb₁),
            ← powFun_mul_exp w s hb₁]
        rw [hmul_eq]
        exact mul_mem_elementarySubstructure B_all (hsub_B (hB_pow s a haB))
          (hb₁_pow_mem (w * s))
      have hgc_pow : ∀ s : K,
          g_all ⟨powFun K s c, hc_pow s⟩ = powFun K s (g_all ⟨c, hc_mem⟩) := by
        intro s
        have hga_pos : 0 < g₀ ⟨a, haB⟩ := by
          rw [← hg₀0]
          exact (elemEmb_substructure_map_lt B g₀ ⟨0, h0B⟩ ⟨a, haB⟩).mpr ha_pos
        have hmul_eq : powFun K s c = powFun K s a * powFun K (w * s) b₁ := by
          dsimp only [c]
          rw [powFun_mul_arg s ha_pos (powFun_pos_of_pos w hb₁),
            ← powFun_mul_exp w s hb₁]
        have hprod_mem : powFun K s a * powFun K (w * s) b₁ ∈ (B_all : Set N) :=
          mul_mem_elementarySubstructure B_all (hsub_B (hB_pow s a haB)) (hb₁_pow_mem (w * s))
        have hsub1 : (⟨powFun K s c, hc_pow s⟩ : B_all) = ⟨_, hprod_mem⟩ :=
          Subtype.ext hmul_eq
        rw [hsub1, elemEmb_substructure_map_mul B_all g_all
            ⟨powFun K s a, hsub_B (hB_pow s a haB)⟩
            ⟨powFun K (w * s) b₁, hb₁_pow_mem (w * s)⟩ hprod_mem,
          hg_all_B ⟨powFun K s a, hB_pow s a haB⟩, hg₀_pow s ⟨a, haB⟩, hg_all_b1 (w * s)]
        have hgc_eq : g_all ⟨c, hc_mem⟩ = g₀ ⟨a, haB⟩ * powFun K w b₁' := by
          rw [elemEmb_substructure_map_mul B_all g_all
              ⟨a, hsub_B haB⟩ ⟨powFun K w b₁, hb₁_pow_mem w⟩ hc_mem,
            hg_all_B ⟨a, haB⟩, hg_all_b1 w]
        rw [hgc_eq, powFun_mul_arg s hga_pos (powFun_pos_of_pos w hb₁'),
          ← powFun_mul_exp w s hb₁']
      exact powFun_mem_and_map_of_isPosUnitVal_div B_all g_all y.property hy_pos hc_mem hc_pos hk
        hunit hc_pow hgc_pow r
    · push Not at hy_pos
      have hpow0 : powFun K r y.val = 0 := powFun_eq_zero_of_le_zero r hy_pos
      have hmem : powFun K r y.val ∈ (B_all : Set N) := by rw [hpow0]; exact h0_all
      refine ⟨hmem, ?_⟩
      have hgy_le : g_all y ≤ 0 := by
        rw [← hg_all0]
        exact (elemEmb_substructure_map_le B_all g_all y ⟨0, h0_all⟩).mpr hy_pos
      have hsub0 : (⟨powFun K r y.val, hmem⟩ : B_all) = ⟨0, h0_all⟩ := Subtype.ext hpow0
      rw [hsub0, hg_all0, powFun_eq_zero_of_le_zero r hgy_le]
  have hB_all_pow : ∀ r : K, ∀ y ∈ (B_all : Set N), powFun K r y ∈ (B_all : Set N) :=
    fun r y hy ↦ (hpow_all r ⟨y, hy⟩).1
  have hg_all_pow : ∀ (r : K) (y : B_all),
      g_all ⟨powFun K r y.val, hB_all_pow r y.val y.property⟩ = powFun K r (g_all y) :=
    fun r y ↦ (hpow_all r y).2
  exact ⟨B_all, hsub_B, hb₁_pow_mem, hB_all_pow, g_all, hg_all_B, hg_all_b1, hg_all_pow,
    hval_span, hB_all_coe⟩

end ValStep

/-! ### 3. Cut-Driven, Single-Element, and Finite-Tuple Power-Closed Extensions -/

section PowerExtSteps

/-- **Cut-Driven Power-Closed Extension**: given a power-closed `B ≼_{L_res} N`, a
power-preserving `g₀ : B ↪ₑ M'`, and points `b : N`, `b' : M'` realizing the same order cut
over `B`, there is a power-closed `B' ≽ B` containing `b` and a power-preserving
`g' : B' ↪ₑ M'` extending `g₀` with `g' b = b'`. -/
theorem exists_pow_ext_with_target {K : Subfield ℝ} {N M' : Type*}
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
    {b : N} {b' : M'}
    (hcut : @SameCut (restrictedPowerFamily K) N M' _ (resStructureOfPow K N) _
      (resStructureOfPow K M') B g₀ b b') :
    ∃ (B' : ResSub K N) (hsub : (B : Set N) ⊆ (B' : Set N)) (hb : b ∈ (B' : Set N))
      (hB'_pow : ∀ r : K, ∀ y ∈ (B' : Set N), powFun K r y ∈ (B' : Set N))
      (g' : ResEmb K M' B'),
      (∀ a : B, g' ⟨a.val, hsub a.property⟩ = g₀ a) ∧
      g' ⟨b, hb⟩ = b' ∧
      (∀ (r : K) (y : B'),
        g' ⟨powFun K r y.val, hB'_pow r y.val y.property⟩ = powFun K r (g' y)) := by
  classical
  let _ := resStructureOfPow K N
  let _ := resStructureOfPow K M'
  obtain ⟨_, _⟩ := resModelFacts K N
  obtain ⟨_, _⟩ := resModelFacts K M'
  have _ : (realExpansion (restrictedPowerFamily K)).IsOMinimal N :=
    isOMinimal_resStructureOfPow K N
  have _ : DenselyOrdered N := denselyOrdered_of_orderedField
  have _ : (realExpansion (restrictedPowerFamily K)).OrderedStructure N :=
    orderedStructure_of_compatibleRealExpansion
  let B_tmp : ResSub K N :=
    dclElementarySubstructure (F := restrictedPowerFamily K) (N := N) ((B : Set N) ∪ {b})
  obtain ⟨g_tmp, ⟨hg_tmp_B, hg_tmp_b⟩, _⟩ :=
    exists_unique_elemEmb_dcl_insert_of_sameCut B g₀ hcut
  have hsub_B_tmp : (B : Set N) ⊆ (B_tmp : Set N) := fun a ha ↦ by
    rw [coe_dclElementarySubstructure]
    exact ((realExpansion (restrictedPowerFamily K)).dcl N).le_closure _ (Or.inl ha)
  have hb_tmp : b ∈ (B_tmp : Set N) := by
    rw [coe_dclElementarySubstructure]
    exact ((realExpansion (restrictedPowerFamily K)).dcl N).le_closure _ (Or.inr rfl)
  have h0B : (0 : N) ∈ (B : Set N) := by
    simpa only [map_zero] using realEmbed_mem_elementarySubstructure B (0 : ℝ)
  have hg₀0 : g₀ ⟨0, h0B⟩ = 0 := by
    have hsub : (⟨0, h0B⟩ : B) =
        ⟨realEmbed (restrictedPowerFamily K) N 0,
          realEmbed_mem_elementarySubstructure B 0⟩ := by
      apply Subtype.ext; simp only [map_zero]
    rw [hsub, elemEmb_substructure_map_realEmbed, map_zero]
  have hg_tmp0 : g_tmp ⟨0, hsub_B_tmp h0B⟩ = 0 := by
    rw [hg_tmp_B ⟨0, h0B⟩, hg₀0]
  by_cases hnew : ∃ b₁ ∈ (B_tmp : Set N), 0 < b₁ ∧
      ∀ a ∈ (B : Set N), 0 < a → ¬ isPosUnitVal (b₁ / a)
  · obtain ⟨b₁, hb₁_tmp, hb₁_pos, hval⟩ := hnew
    have hb₁_notB : b₁ ∉ (B : Set N) := fun hmem ↦
      hval b₁ hmem hb₁_pos (by rw [div_self hb₁_pos.ne']; exact isPosUnitVal_one)
    -- Steinitz exchange gives `b ∈ dcl(B ∪ {b₁})`
    have hb_in_b1 :
        b ∈ (realExpansion (restrictedPowerFamily K)).dcl N ((B : Set N) ∪ {b₁}) := by
      have hexch := hasSteinitzExchange_dcl
        (L := realExpansion (restrictedPowerFamily K)) (M := N)
      rw [ClosureOperator.hasSteinitzExchange_iff] at hexch
      refine hexch (B : Set N) ⟨?_, ?_⟩
      · rwa [← coe_dclElementarySubstructure]
      · rw [B.dcl_eq]; exact hb₁_notB
    let b₁' : M' := g_tmp ⟨b₁, hb₁_tmp⟩
    have hb₁'_pos : 0 < b₁' := by
      rw [← hg_tmp0]
      exact (elemEmb_substructure_map_lt B_tmp g_tmp
        ⟨0, hsub_B_tmp h0B⟩ ⟨b₁, hb₁_tmp⟩).mpr hb₁_pos
    have hcut_b1 : SameCut B g₀ b₁ b₁' := by
      intro a
      constructor
      · rw [← hg_tmp_B a]
        exact elemEmb_substructure_map_lt B_tmp g_tmp
          ⟨a.val, hsub_B_tmp a.property⟩ ⟨b₁, hb₁_tmp⟩
      · rw [← hg_tmp_B a]
        exact elemEmb_substructure_map_lt B_tmp g_tmp
          ⟨b₁, hb₁_tmp⟩ ⟨a.val, hsub_B_tmp a.property⟩
    obtain ⟨B_all, hsub_all, hb₁_pow_mem, hB_all_pow, g_all, hg_all_B, hg_all_b1, hg_all_pow,
        _, hB_all_coe⟩ :=
      exists_pow_ext_valStep B hB_pow g₀ hg₀_pow hb₁_pos hval hcut_b1
    let B_b1 : ResSub K N :=
      dclElementarySubstructure (F := restrictedPowerFamily K) (N := N) ((B : Set N) ∪ {b₁})
    have hb_B_b1 : b ∈ (B_b1 : Set N) := by
      rw [coe_dclElementarySubstructure]; exact hb_in_b1
    have hsub_b1_all : (B_b1 : Set N) ⊆ (B_all : Set N) := by
      rw [coe_dclElementarySubstructure, hB_all_coe]
      refine ((realExpansion (restrictedPowerFamily K)).dcl N).monotone ?_
      rintro z (hzB | rfl)
      · exact Or.inl hzB
      · exact Or.inr ⟨1, powFun_one_exp hb₁_pos⟩
    have hsub_b1_tmp : (B_b1 : Set N) ⊆ (B_tmp : Set N) := by
      rw [coe_dclElementarySubstructure, ← B_tmp.dcl_eq]
      refine ((realExpansion (restrictedPowerFamily K)).dcl N).monotone ?_
      rintro z (hzB | rfl)
      · exact hsub_B_tmp hzB
      · exact hb₁_tmp
    have hb_all : b ∈ (B_all : Set N) := hsub_b1_all hb_B_b1
    -- Uniqueness on `B_b1` identifies `g_all ⟨b, _⟩ = g_tmp ⟨b, _⟩ = b'`
    obtain ⟨g_u, _, hg_u_uniq⟩ := exists_unique_elemEmb_dcl_insert_of_sameCut B g₀ hcut_b1
    have hb1_mem_b1 : b₁ ∈ (B_b1 : Set N) := by
      rw [coe_dclElementarySubstructure]
      exact ((realExpansion (restrictedPowerFamily K)).dcl N).le_closure _ (Or.inr rfl)
    have h_all_eq_u : resEmbRestrict hsub_b1_all g_all = g_u := by
      apply hg_u_uniq
      refine ⟨fun a ↦ hg_all_B a, ?_⟩
      change g_all ⟨b₁, hsub_b1_all hb1_mem_b1⟩ = b₁'
      have hsub1 : (⟨b₁, hsub_b1_all hb1_mem_b1⟩ : B_all) =
          ⟨powFun K 1 b₁, hb₁_pow_mem 1⟩ := Subtype.ext (powFun_one_exp hb₁_pos).symm
      rw [hsub1, hg_all_b1 1, powFun_one_exp hb₁'_pos]
    have h_tmp_eq_u : resEmbRestrict hsub_b1_tmp g_tmp = g_u := by
      apply hg_u_uniq
      exact ⟨fun a ↦ hg_tmp_B a, rfl⟩
    have hg_all_b : g_all ⟨b, hb_all⟩ = b' := by
      have heq := h_all_eq_u.trans h_tmp_eq_u.symm
      have hval_b := congrArg (fun f : ResEmb K M' B_b1 ↦ f ⟨b, hb_B_b1⟩) heq
      simpa only [resEmbRestrict_apply, hg_tmp_b] using hval_b
    exact ⟨B_all, hsub_all, hb_all, hB_all_pow, g_all, hg_all_B, hg_all_b, hg_all_pow⟩
  · -- Every positive element of `B_tmp` already has valuation in `B`
    push Not at hnew
    have hpow_tmp : ∀ (r : K) (y : B_tmp),
        ∃ hmem : powFun K r y.val ∈ (B_tmp : Set N),
          g_tmp ⟨powFun K r y.val, hmem⟩ = powFun K r (g_tmp y) := by
      intro r y
      by_cases hy_pos : 0 < y.val
      · obtain ⟨a, haB, ha_pos, hunit⟩ := hnew y.val y.property hy_pos
        have hunit1 : isPosUnitVal (y.val ^ 1 / a) := by simpa only [pow_one] using hunit
        have ha_pow : ∀ s : K, powFun K s a ∈ (B_tmp : Set N) := fun s ↦
          hsub_B_tmp (hB_pow s a haB)
        have hga_pow : ∀ s : K,
            g_tmp ⟨powFun K s a, ha_pow s⟩ =
              powFun K s (g_tmp ⟨a, hsub_B_tmp haB⟩) := fun s ↦ by
          rw [hg_tmp_B ⟨powFun K s a, hB_pow s a haB⟩, hg_tmp_B ⟨a, haB⟩]
          exact hg₀_pow s ⟨a, haB⟩
        exact powFun_mem_and_map_of_isPosUnitVal_div B_tmp g_tmp y.property hy_pos
          (hsub_B_tmp haB) ha_pos Nat.one_pos hunit1 ha_pow hga_pow r
      · push Not at hy_pos
        have hpow0 : powFun K r y.val = 0 := powFun_eq_zero_of_le_zero r hy_pos
        have hmem : powFun K r y.val ∈ (B_tmp : Set N) := by
          rw [hpow0]; exact hsub_B_tmp h0B
        refine ⟨hmem, ?_⟩
        have hgy_le : g_tmp y ≤ 0 := by
          rw [← hg_tmp0]
          exact (elemEmb_substructure_map_le B_tmp g_tmp y ⟨0, hsub_B_tmp h0B⟩).mpr hy_pos
        have hsub0 : (⟨powFun K r y.val, hmem⟩ : B_tmp) = ⟨0, hsub_B_tmp h0B⟩ :=
          Subtype.ext hpow0
        rw [hsub0, hg_tmp0, powFun_eq_zero_of_le_zero r hgy_le]
    have hB_tmp_pow : ∀ r : K, ∀ y ∈ (B_tmp : Set N), powFun K r y ∈ (B_tmp : Set N) :=
      fun r y hy ↦ (hpow_tmp r ⟨y, hy⟩).1
    have hg_tmp_pow : ∀ (r : K) (y : B_tmp),
        g_tmp ⟨powFun K r y.val, hB_tmp_pow r y.val y.property⟩ = powFun K r (g_tmp y) :=
      fun r y ↦ (hpow_tmp r y).2
    exact ⟨B_tmp, hsub_B_tmp, hb_tmp, hB_tmp_pow, g_tmp, hg_tmp_B, hg_tmp_b, hg_tmp_pow⟩

/-- **Single-Element Power-Closed Extension** (universe-polymorphic in `M' : Type w`): given a
power-closed `B ≼_{L_res} N`, a power-preserving `g₀ : B ↪ₑ M'`, and `b : N`, there exist an
`L_pow`-elementary extension `M'' ≻ M'` (in universe `w`), a power-closed `B' ≽ B` containing
`b`, and a power-preserving `g' : B' ↪ₑ M''` extending `j ∘ g₀`. -/
theorem exists_pow_ext_step {K : Subfield ℝ} {N : Type u} {M' : Type w}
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
    (b : N) :
    ∃ (M'' : Type w) (_ : Field M'') (_ : LinearOrder M'') (_ : IsStrictOrderedRing M'')
      (_ : (realExpansion (powerFunctionFamily K)).Structure M'')
      (_ : CompatibleRealExpansion (powerFunctionFamily K) M'')
      (_ : M'' ⊨ realExpansionTheory (powerFunctionFamily K))
      (j : M' ↪ₑ[realExpansion (powerFunctionFamily K)] M'')
      (B' : ResSub K N) (hsub : (B : Set N) ⊆ (B' : Set N)) (_ : b ∈ (B' : Set N))
      (hB'_pow : ∀ r : K, ∀ y ∈ (B' : Set N), powFun K r y ∈ (B' : Set N))
      (g' : ResEmb K M'' B'),
      (∀ a : B, g' ⟨a.val, hsub a.property⟩ = j (g₀ a)) ∧
      (∀ (r : K) (y : B'),
        g' ⟨powFun K r y.val, hB'_pow r y.val y.property⟩ = powFun K r (g' y)) := by
  by_cases hbB : b ∈ (B : Set N)
  · exact ⟨M', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, ElementaryEmbedding.refl (realExpansion (powerFunctionFamily K)) M',
      B, Subset.rfl, hbB, hB_pow, g₀, fun _ ↦ rfl, hg₀_pow⟩
  · let _ := resStructureOfPow K N
    let _ := resStructureOfPow K M'
    obtain ⟨_, _⟩ := resModelFacts K N
    obtain ⟨_, _⟩ := resModelFacts K M'
    let Lset : Set M' := {x : M' | ∃ a : B, a.val < b ∧ g₀ a = x}
    let Uset : Set M' := {x : M' | ∃ a : B, b < a.val ∧ g₀ a = x}
    have hLU : ∀ l ∈ Lset, ∀ u ∈ Uset, l < u := by
      rintro l ⟨a₁, ha₁, rfl⟩ u ⟨a₂, ha₂, rfl⟩
      exact (elemEmb_substructure_map_lt B g₀ a₁ a₂).mpr (ha₁.trans ha₂)
    obtain ⟨M'', _, _, _, _, _, _, j, b', hL, hU⟩ :=
      exists_elemExt_realizing_orderCut (F := powerFunctionFamily K) Lset Uset hLU
    let _ := resStructureOfPow K M''
    let j_res : @Language.ElementaryEmbedding (realExpansion (restrictedPowerFamily K)) M' M''
        (resStructureOfPow K M') (resStructureOfPow K M'') :=
      resElemEmbOfPowEmb j.toEmbedding
    let g₁ : ResEmb K M'' B :=
      @Language.ElementaryEmbedding.comp (realExpansion (restrictedPowerFamily K)) B M' M''
        (@ElementarySubstructure.inducedStructure _ _ (resStructureOfPow K N) B)
        (resStructureOfPow K M') (resStructureOfPow K M'') j_res g₀
    have hg₁_apply : ∀ a : B, g₁ a = j (g₀ a) := fun _ ↦ rfl
    have hg₁_pow : ∀ (r : K) (a : B),
        g₁ ⟨powFun K r a.val, hB_pow r a.val a.property⟩ = powFun K r (g₁ a) := fun r a ↦ by
      rw [hg₁_apply, hg₁_apply, hg₀_pow r a]
      exact powEmb_map_powFun j.toEmbedding r (g₀ a)
    have hcut : @SameCut (restrictedPowerFamily K) N M'' _ (resStructureOfPow K N) _
        (resStructureOfPow K M'') B g₁ b b' := by
      intro a
      have hne : a.val ≠ b := fun heq ↦ hbB (heq ▸ a.property)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt' : g₁ a < b' := hL (g₀ a) ⟨a, hlt, rfl⟩
        exact ⟨⟨fun _ ↦ hlt, fun _ ↦ hlt'⟩,
          ⟨fun h ↦ absurd (h.trans hlt') (lt_irrefl _),
            fun h ↦ absurd (h.trans hlt) (lt_irrefl _)⟩⟩
      · have hgt' : b' < g₁ a := hU (g₀ a) ⟨a, hgt, rfl⟩
        exact ⟨⟨fun h ↦ absurd (h.trans hgt') (lt_irrefl _),
            fun h ↦ absurd (h.trans hgt) (lt_irrefl _)⟩,
          ⟨fun _ ↦ hgt, fun _ ↦ hgt'⟩⟩
    obtain ⟨B', hsub, hb', hB'_pow, g', hg'_B, _, hg'_pow⟩ :=
      exists_pow_ext_with_target B hB_pow g₁ hg₁_pow hcut
    exact ⟨M'', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, j, B', hsub, hb', hB'_pow, g',
      fun a ↦ (hg'_B a).trans (hg₁_apply a), hg'_pow⟩

/-- **Finite-Tuple Power-Closed Extension** (universe-polymorphic in `M' : Type w`): iterates
`exists_pow_ext_step` to absorb any finite tuple `y : Fin m → N` into a power-closed
`L_res`-elementary substructure `B' ≽ B` embedding power-preservingly into an `L_pow`-elementary
extension `M'' ≻ M'` (in the same universe `w`). -/
theorem exists_pow_ext_tuple {K : Subfield ℝ} {N : Type u} {M' : Type w}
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
    {m : ℕ} (y : Fin m → N) :
    ∃ (M'' : Type w) (_ : Field M'') (_ : LinearOrder M'') (_ : IsStrictOrderedRing M'')
      (_ : (realExpansion (powerFunctionFamily K)).Structure M'')
      (_ : CompatibleRealExpansion (powerFunctionFamily K) M'')
      (_ : M'' ⊨ realExpansionTheory (powerFunctionFamily K))
      (j : M' ↪ₑ[realExpansion (powerFunctionFamily K)] M'')
      (B' : ResSub K N) (hsub : (B : Set N) ⊆ (B' : Set N))
      (_ : ∀ i : Fin m, y i ∈ (B' : Set N))
      (hB'_pow : ∀ r : K, ∀ z ∈ (B' : Set N), powFun K r z ∈ (B' : Set N))
      (g' : ResEmb K M'' B'),
      (∀ a : B, g' ⟨a.val, hsub a.property⟩ = j (g₀ a)) ∧
      (∀ (r : K) (z : B'),
        g' ⟨powFun K r z.val, hB'_pow r z.val z.property⟩ = powFun K r (g' z)) := by
  induction m with
  | zero =>
    exact ⟨M', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, ElementaryEmbedding.refl (realExpansion (powerFunctionFamily K)) M',
      B, Subset.rfl, fun i ↦ i.elim0, hB_pow, g₀, fun _ ↦ rfl, hg₀_pow⟩
  | succ m ih =>
    obtain ⟨M₁, _, _, _, _, _, _, j₁, B₁, hsub₁, hy₁, hB₁_pow, g₁, hg₁_B,
        hg₁_pow⟩ := ih (fun i ↦ y i.castSucc)
    obtain ⟨M₂, _, _, _, _, _, _, j₂, B₂, hsub₂, hylast, hB₂_pow, g₂, hg₂_B₁,
        hg₂_pow⟩ := exists_pow_ext_step B₁ hB₁_pow g₁ hg₁_pow (y (Fin.last m))
    refine ⟨M₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, j₂.comp j₁, B₂, hsub₁.trans hsub₂, ?_, hB₂_pow, g₂, ?_,
      hg₂_pow⟩
    · intro i
      refine Fin.lastCases hylast (fun k ↦ hsub₂ (hy₁ k)) i
    · intro a
      rw [hg₂_B₁ ⟨a.val, hsub₁ a.property⟩, hg₁_B a]
      rfl

end PowerExtSteps

end Real
