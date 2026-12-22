module

public import PaperLib.Analysis.AnalyticOMinimality.PowerField.PowerExtend

/-!
# Miller–Bianconi Pure Power-Field Theorem for $\mathbb{R}^K$

Completes the pure-proof under standard Lean axioms of `Real.miller_powerField_oMinimal`:
1. `realize_isExistential_of_pow_ext`: existential transfer along power-closed `L_res`-elementary
   embeddings via `exists_pow_ext_step`.
2. `isModelComplete_powerFunctionFamily` & `isExistentialDefinableIn_compl_powerFunctionFamily`:
   model completeness of `realExpansionTheory (powerFunctionFamily K)` and complement closure of
   existentially definable subsets of $\mathbb{R}^n$.
3. `realize_formula_of_pow_ext`: full `L_pow`-partial-elementarity of power-closed
   `L_res`-elementary embeddings.
4. `isOMinimal_powerFunctionFamily`: first-order o-minimality of
   `realExpansion (powerFunctionFamily K)` on `ℝ` via Stone-space complete-type separation
   (`Theory.exists_mem_iff_of_completeType_sep`).
5. `isPolynomiallyBounded_and_definableExponents_powerFunctionFamily`: polynomial boundedness and
   exact exponent field `definableExponents = ↑K` via an elementary extension `N ≻ ℝ` with
   `c > ℝ` and Global Valuation Span (`exists_pow_ext_valStep`).
6. `miller_powerField_oMinimal_proved`: exact theorem matching `Real.miller_powerField_oMinimal`.
-/

@[expose] public section

namespace Real

open FirstOrder FirstOrder.Language Set Filter

universe u w

/-! ### 1. Existential Transfer, Model Completeness, and Partial Elementarity -/

section ModelCompletenessProof

/-- **Existential Transfer Along Power-Closed `L_res`-Elementary Embeddings**:
if `B ≼_{L_res} N` is power-closed and `g₀ : B ↪ₑ[L_res] M'` preserves `powFun K`, every
existential `L_pow`-bounded formula realized in `N` at parameters in `B` transfers to `M'`
along `g₀`. -/
theorem realize_isExistential_of_pow_ext {K : Subfield ℝ} {N : Type u} {M' : Type w}
    [Field N] [LinearOrder N] [IsStrictOrderedRing N]
    [(realExpansion (powerFunctionFamily K)).Structure N]
    [CompatibleRealExpansion (powerFunctionFamily K) N]
    [N ⊨ realExpansionTheory (powerFunctionFamily K)]
    [Field M'] [LinearOrder M'] [IsStrictOrderedRing M']
    [(realExpansion (powerFunctionFamily K)).Structure M']
    [CompatibleRealExpansion (powerFunctionFamily K) M']
    [M' ⊨ realExpansionTheory (powerFunctionFamily K)]
    {k n : ℕ} {ψ : (realExpansion (powerFunctionFamily K)).BoundedFormula (Fin k) n}
    (hψ : ψ.IsExistential)
    (B : ResSub K N)
    (hB_pow : ∀ r : K, ∀ a ∈ (B : Set N), powFun K r a ∈ (B : Set N))
    (g₀ : ResEmb K M' B)
    (hg₀_pow : ∀ (r : K) (a : B),
      g₀ ⟨powFun K r a.val, hB_pow r a.val a.property⟩ = powFun K r (g₀ a))
    (v : Fin k → B) (xs : Fin n → B)
    (hN : ψ.Realize (fun i ↦ (v i : N)) (fun j ↦ (xs j : N))) :
    ψ.Realize (g₀ ∘ v) (g₀ ∘ xs) := by
  suffices hmain : ∀ {m : ℕ}
      {φ : (realExpansion (powerFunctionFamily K)).BoundedFormula (Fin k) m},
      φ.IsExistential →
      ∀ {P : Type w} [Field P] [LinearOrder P] [IsStrictOrderedRing P]
        [(realExpansion (powerFunctionFamily K)).Structure P]
        [CompatibleRealExpansion (powerFunctionFamily K) P]
        [P ⊨ realExpansionTheory (powerFunctionFamily K)]
        (B' : ResSub K N)
        (hB'_pow : ∀ r : K, ∀ a ∈ (B' : Set N), powFun K r a ∈ (B' : Set N))
        (g' : ResEmb K P B')
        (_ : ∀ (r : K) (a : B'),
          g' ⟨powFun K r a.val, hB'_pow r a.val a.property⟩ = powFun K r (g' a))
        (v' : Fin k → B') (xs' : Fin m → B'),
        φ.Realize (fun i ↦ (v' i : N)) (fun j ↦ (xs' j : N)) →
        φ.Realize (g' ∘ v') (g' ∘ xs') from
    hmain hψ B hB_pow g₀ hg₀_pow v xs hN
  intro m φ hφ
  induction hφ with
  | @of_isQF m φ hqf =>
    intro P _ _ _ _ _ _ B' hB'_pow g' hg'_pow v' xs' hN'
    let S := powSubstructureOfRes B' hB'_pow
    let h_pow : S ↪[realExpansion (powerFunctionFamily K)] P :=
      powEmbOfResEmb B' hB'_pow g' hg'_pow
    let vS : Fin k → S := fun i ↦ ⟨(v' i).val, (v' i).property⟩
    let xsS : Fin m → S := fun j ↦ ⟨(xs' j).val, (xs' j).property⟩
    have hS : φ.Realize vS xsS :=
      (hqf.realize_embedding S.subtype (v := vS) (xs := xsS)).mp hN'
    exact (hqf.realize_embedding h_pow (v := vS) (xs := xsS)).mpr hS
  | @ex m χ _ ih =>
    intro P _ _ _ _ _ _ B' hB'_pow g' hg'_pow v' xs' hN'
    obtain ⟨y, hy⟩ := BoundedFormula.realize_ex.mp hN'
    obtain ⟨M'', _, _, _, _, _, _, j, B'', hsub, hyB'', hB''_pow, g'', hg''_B, hg''_pow⟩ :=
      exists_pow_ext_step B' hB'_pow g' hg'_pow y
    let v'' : Fin k → B'' := fun i ↦ ⟨(v' i).val, hsub (v' i).property⟩
    let xs'' : Fin (m + 1) → B'' :=
      Fin.snoc (fun i : Fin m ↦ (⟨(xs' i).val, hsub (xs' i).property⟩ : B'')) ⟨y, hyB''⟩
    have hxs''_coe : (fun i : Fin (m + 1) ↦ (xs'' i : N)) =
        Fin.snoc (fun i : Fin m ↦ (xs' i : N)) y := by
      funext i
      refine Fin.lastCases ?_ (fun r ↦ ?_) i <;> simp [xs'']
    have hχ_M'' : χ.Realize (g'' ∘ v'') (g'' ∘ xs'') :=
      ih B'' hB''_pow g'' hg''_pow v'' xs'' (hxs''_coe.symm ▸ hy)
    have hv''_map : g'' ∘ v'' = j ∘ (g' ∘ v') := by
      funext i; exact hg''_B (v' i)
    have hxs''_map : g'' ∘ xs'' = Fin.snoc (j ∘ (g' ∘ xs')) (g'' ⟨y, hyB''⟩) := by
      funext i
      refine Fin.lastCases ?_ (fun r ↦ ?_) i
      · simp [xs'']
      · simp only [Function.comp_apply, xs'', Fin.snoc_castSucc]
        exact hg''_B (xs' r)
    rw [hv''_map, hxs''_map] at hχ_M''
    have hex_M'' : χ.ex.Realize (j ∘ (g' ∘ v')) (j ∘ (g' ∘ xs')) :=
      BoundedFormula.realize_ex.mpr ⟨g'' ⟨y, hyB''⟩, hχ_M''⟩
    exact (j.map_boundedFormula χ.ex (g' ∘ v') (g' ∘ xs')).mp hex_M''

/-- The range of `resElemEmbOfPowEmb f` as a `ResSub K Q`, using explicit `resStructureOfPow`
instances so that `P = ℝ` never collides with `instStructureRealExpansion`. -/
private noncomputable def resRangeOfPowEmb {K : Subfield ℝ} {P Q : Type*}
    [Field P] [LinearOrder P] [IsStrictOrderedRing P]
    [(realExpansion (powerFunctionFamily K)).Structure P]
    [CompatibleRealExpansion (powerFunctionFamily K) P]
    [P ⊨ realExpansionTheory (powerFunctionFamily K)]
    [Field Q] [LinearOrder Q] [IsStrictOrderedRing Q]
    [(realExpansion (powerFunctionFamily K)).Structure Q]
    [CompatibleRealExpansion (powerFunctionFamily K) Q]
    [Q ⊨ realExpansionTheory (powerFunctionFamily K)]
    (f : P ↪[realExpansion (powerFunctionFamily K)] Q) : ResSub K Q :=
  @Language.ElementaryEmbedding.range (realExpansion (restrictedPowerFamily K))
    P (resStructureOfPow K P) Q (resStructureOfPow K Q) (resElemEmbOfPowEmb f)

private lemma mem_resRangeOfPowEmb_iff {K : Subfield ℝ} {P Q : Type*}
    [Field P] [LinearOrder P] [IsStrictOrderedRing P]
    [(realExpansion (powerFunctionFamily K)).Structure P]
    [CompatibleRealExpansion (powerFunctionFamily K) P]
    [P ⊨ realExpansionTheory (powerFunctionFamily K)]
    [Field Q] [LinearOrder Q] [IsStrictOrderedRing Q]
    [(realExpansion (powerFunctionFamily K)).Structure Q]
    [CompatibleRealExpansion (powerFunctionFamily K) Q]
    [Q ⊨ realExpansionTheory (powerFunctionFamily K)]
    (f : P ↪[realExpansion (powerFunctionFamily K)] Q) {y : Q} :
    y ∈ (resRangeOfPowEmb f : Set Q) ↔ ∃ x : P, f x = y :=
  Iff.rfl

/-- The range `resRangeOfPowEmb f` is closed under `powFun K`. -/
private lemma powFun_mem_resRangeOfPowEmb {K : Subfield ℝ} {P Q : Type*}
    [Field P] [LinearOrder P] [IsStrictOrderedRing P]
    [(realExpansion (powerFunctionFamily K)).Structure P]
    [CompatibleRealExpansion (powerFunctionFamily K) P]
    [P ⊨ realExpansionTheory (powerFunctionFamily K)]
    [Field Q] [LinearOrder Q] [IsStrictOrderedRing Q]
    [(realExpansion (powerFunctionFamily K)).Structure Q]
    [CompatibleRealExpansion (powerFunctionFamily K) Q]
    [Q ⊨ realExpansionTheory (powerFunctionFamily K)]
    (f : P ↪[realExpansion (powerFunctionFamily K)] Q) :
    ∀ r : K, ∀ a ∈ (resRangeOfPowEmb f : Set Q),
      powFun K r a ∈ (resRangeOfPowEmb f : Set Q) := by
  intro r a ha
  obtain ⟨x, rfl⟩ := (mem_resRangeOfPowEmb_iff f).mp ha
  exact (mem_resRangeOfPowEmb_iff f).mpr ⟨powFun K r x, powEmb_map_powFun f r x⟩

/-- Inverse `L_res`-elementary embedding `resRangeOfPowEmb f ↪ₑ[L_res] P`. -/
private noncomputable def resEmbInvOfPowEmb {K : Subfield ℝ} {P Q : Type*}
    [Field P] [LinearOrder P] [IsStrictOrderedRing P]
    [(realExpansion (powerFunctionFamily K)).Structure P]
    [CompatibleRealExpansion (powerFunctionFamily K) P]
    [P ⊨ realExpansionTheory (powerFunctionFamily K)]
    [Field Q] [LinearOrder Q] [IsStrictOrderedRing Q]
    [(realExpansion (powerFunctionFamily K)).Structure Q]
    [CompatibleRealExpansion (powerFunctionFamily K) Q]
    [Q ⊨ realExpansionTheory (powerFunctionFamily K)]
    (f : P ↪[realExpansion (powerFunctionFamily K)] Q) :
    ResEmb K P (resRangeOfPowEmb f) := by
  let _ := resStructureOfPow K P
  let _ := resStructureOfPow K Q
  let f_res := resElemEmbOfPowEmb f
  refine
    { toFun := fun a ↦ ((mem_resRangeOfPowEmb_iff f).mp a.property).choose
      map_formula' := fun {m} φ xs ↦ ?_ }
  have hcomp : f_res ∘ (fun i : Fin m ↦ ((mem_resRangeOfPowEmb_iff f).mp (xs i).property).choose) =
      fun i : Fin m ↦ (xs i).val := by
    funext i; exact ((mem_resRangeOfPowEmb_iff f).mp (xs i).property).choose_spec
  have h1 := f_res.map_formula φ (fun i ↦ ((mem_resRangeOfPowEmb_iff f).mp (xs i).property).choose)
  rw [hcomp] at h1
  let B₀ : ResSub K Q := resRangeOfPowEmb f
  let hsub := @ElementarySubstructure.subtype (realExpansion (restrictedPowerFamily K)) Q
    (resStructureOfPow K Q) B₀
  exact h1.symm.trans (hsub.map_formula φ xs)

private lemma resEmbInvOfPowEmb_apply_image {K : Subfield ℝ} {P Q : Type*}
    [Field P] [LinearOrder P] [IsStrictOrderedRing P]
    [(realExpansion (powerFunctionFamily K)).Structure P]
    [CompatibleRealExpansion (powerFunctionFamily K) P]
    [P ⊨ realExpansionTheory (powerFunctionFamily K)]
    [Field Q] [LinearOrder Q] [IsStrictOrderedRing Q]
    [(realExpansion (powerFunctionFamily K)).Structure Q]
    [CompatibleRealExpansion (powerFunctionFamily K) Q]
    [Q ⊨ realExpansionTheory (powerFunctionFamily K)]
    (f : P ↪[realExpansion (powerFunctionFamily K)] Q) (x : P)
    (hx : f x ∈ (resRangeOfPowEmb f : Set Q)) :
    resEmbInvOfPowEmb f ⟨f x, hx⟩ = x := by
  apply f.injective
  exact ((mem_resRangeOfPowEmb_iff f).mp hx).choose_spec

private lemma resEmbInvOfPowEmb_map_powFun {K : Subfield ℝ} {P Q : Type*}
    [Field P] [LinearOrder P] [IsStrictOrderedRing P]
    [(realExpansion (powerFunctionFamily K)).Structure P]
    [CompatibleRealExpansion (powerFunctionFamily K) P]
    [P ⊨ realExpansionTheory (powerFunctionFamily K)]
    [Field Q] [LinearOrder Q] [IsStrictOrderedRing Q]
    [(realExpansion (powerFunctionFamily K)).Structure Q]
    [CompatibleRealExpansion (powerFunctionFamily K) Q]
    [Q ⊨ realExpansionTheory (powerFunctionFamily K)]
    (f : P ↪[realExpansion (powerFunctionFamily K)] Q) (r : K)
    (a : resRangeOfPowEmb f) :
    resEmbInvOfPowEmb f
      ⟨powFun K r a.val, powFun_mem_resRangeOfPowEmb f r a.val a.property⟩ =
      powFun K r (resEmbInvOfPowEmb f a) := by
  apply f.injective
  have h1 : f (resEmbInvOfPowEmb f
      ⟨powFun K r a.val, powFun_mem_resRangeOfPowEmb f r a.val a.property⟩) =
      powFun K r a.val :=
    ((mem_resRangeOfPowEmb_iff f).mp (powFun_mem_resRangeOfPowEmb f r a.val a.property)).choose_spec
  have h2 : f (resEmbInvOfPowEmb f a) = a.val :=
      ((mem_resRangeOfPowEmb_iff f).mp a.property).choose_spec
  rw [h1, powEmb_map_powFun f r, h2]

/-- **Model Completeness of `realExpansionTheory (powerFunctionFamily K)`**:
proved via Robinson's primitive existential-reflection test
(`Theory.isModelComplete_iff_reflect_exs_isQF`) and `realize_isExistential_of_pow_ext`. -/
theorem isModelComplete_powerFunctionFamily (K : Subfield ℝ) :
    (realExpansionTheory (powerFunctionFamily K)).IsModelComplete := by
  rw [Theory.isModelComplete_iff_reflect_exs_isQF]
  intro M N f k m θ hθ a hN
  let _ : Field M := fieldOfRealExpansion (powerFunctionFamily K) M
  let _ : LinearOrder M := linearOrderOfRealExpansion (powerFunctionFamily K) M
  have _ : IsStrictOrderedRing M := isStrictOrderedRing_of_realExpansion (powerFunctionFamily K) M
  have _ : CompatibleRealExpansion (powerFunctionFamily K) M :=
    compatibleRealExpansion_of_models (powerFunctionFamily K) M
  let _ : Field N := fieldOfRealExpansion (powerFunctionFamily K) N
  let _ : LinearOrder N := linearOrderOfRealExpansion (powerFunctionFamily K) N
  have _ : IsStrictOrderedRing N := isStrictOrderedRing_of_realExpansion (powerFunctionFamily K) N
  have _ : CompatibleRealExpansion (powerFunctionFamily K) N :=
    compatibleRealExpansion_of_models (powerFunctionFamily K) N
  let B₀ : ResSub K N := resRangeOfPowEmb f
  let g₀ : ResEmb K M B₀ := resEmbInvOfPowEmb f
  let v : Fin k → B₀ := fun i ↦ ⟨f (a i), (mem_resRangeOfPowEmb_iff f).mpr ⟨a i, rfl⟩⟩
  have hM_tr := realize_isExistential_of_pow_ext (N := N) (M' := M) hθ.isExistential.exs
    B₀ (powFun_mem_resRangeOfPowEmb f) g₀ (resEmbInvOfPowEmb_map_powFun f)
    v Fin.elim0 (by
      have h1 : (fun i ↦ (v i : N)) = f ∘ a := rfl
      have h2 : (fun j : Fin 0 ↦ ((Fin.elim0 j : B₀) : N)) = default := Subsingleton.elim _ _
      rw [h1, h2]; exact hN)
  have hv_map : g₀ ∘ v = a := by
    funext i
    exact resEmbInvOfPowEmb_apply_image f (a i) ((mem_resRangeOfPowEmb_iff f).mpr ⟨a i, rfl⟩)
  have hxs_map : g₀ ∘ (Fin.elim0 : Fin 0 → B₀) = default := Subsingleton.elim _ _
  rwa [hv_map, hxs_map] at hM_tr

/-- **Existential Complement Closure for $\mathbb{R}^K$**: existentially definable subsets of
$\mathbb{R}^n$ in `powerFunctionFamily K` are closed under complement. -/
theorem isExistentialDefinableIn_compl_powerFunctionFamily (K : Subfield ℝ)
    (n : ℕ) (S : Set (Fin n → ℝ)) (hS : IsExistentialDefinableIn (powerFunctionFamily K) S) :
    IsExistentialDefinableIn (powerFunctionFamily K) Sᶜ :=
  hasExistentialDefinableElimination_iff_compl_closed.mp
    ((hasExistentialDefinableElimination_iff_isModelComplete (powerFunctionFamily K)).mpr
      (isModelComplete_powerFunctionFamily K)) n S hS

/-- **Full `L_pow`-Partial Elementarity**: by model completeness of
`realExpansionTheory (powerFunctionFamily K)`, every power-preserving `L_res`-elementary embedding
`g₀ : B ↪ₑ[L_res] M'` from a power-closed `B ≼_{L_res} N` preserves and reflects ALL
`L_pow`-formulas. -/
theorem realize_formula_of_pow_ext {K : Subfield ℝ} {N : Type u} {M' : Type w}
    [Field N] [LinearOrder N] [IsStrictOrderedRing N]
    [(realExpansion (powerFunctionFamily K)).Structure N]
    [CompatibleRealExpansion (powerFunctionFamily K) N]
    [N ⊨ realExpansionTheory (powerFunctionFamily K)]
    [Field M'] [LinearOrder M'] [IsStrictOrderedRing M']
    [(realExpansion (powerFunctionFamily K)).Structure M']
    [CompatibleRealExpansion (powerFunctionFamily K) M']
    [M' ⊨ realExpansionTheory (powerFunctionFamily K)]
    (B : ResSub K N)
    (hB_pow : ∀ r : K, ∀ a ∈ (B : Set N), powFun K r a ∈ (B : Set N))
    (g₀ : ResEmb K M' B)
    (hg₀_pow : ∀ (r : K) (a : B),
      g₀ ⟨powFun K r a.val, hB_pow r a.val a.property⟩ = powFun K r (g₀ a))
    {k : ℕ} (φ : (realExpansion (powerFunctionFamily K)).Formula (Fin k)) (v : Fin k → B) :
    φ.Realize (fun i ↦ (v i : N)) ↔ φ.Realize (g₀ ∘ v) := by
  have hfwd : ∀ (χ : (realExpansion (powerFunctionFamily K)).Formula (Fin k)),
      χ.Realize (fun i ↦ (v i : N)) → χ.Realize (g₀ ∘ v) := by
    intro χ hχN
    obtain ⟨ψ, hψ_E, hiff⟩ := (isModelComplete_powerFunctionFamily K).exists_isExistential χ
    have hψN : ψ.Realize (fun i ↦ (v i : N)) (fun j : Fin 0 ↦ ((Fin.elim0 j : B) : N)) := by
      have h1 := (hiff.realize_bd_iff (M := N) (v := fun i ↦ (v i : N)) (xs := default)).mp hχN
      rwa [Subsingleton.elim (fun j : Fin 0 ↦ ((Fin.elim0 j : B) : N)) default]
    have hψM' := realize_isExistential_of_pow_ext hψ_E B hB_pow g₀ hg₀_pow v Fin.elim0 hψN
    rw [Subsingleton.elim (g₀ ∘ (Fin.elim0 : Fin 0 → B)) default] at hψM'
    exact (hiff.realize_bd_iff (M := M') (v := g₀ ∘ v) (xs := default)).mpr hψM'
  refine ⟨hfwd φ, fun hM' ↦ ?_⟩
  by_contra hnotN
  exact (hfwd (∼φ) hnotN) hM'

end ModelCompletenessProof

/-! ### 2. Canonical Real Embedding and First-Order O-Minimality on `ℝ` -/

section OMinimalityProof

/-- Canonical `L_pow`-embedding `ℝ ↪[L_pow] P` via `realEmbed (powerFunctionFamily K) P`. -/
noncomputable def realEmbedPowEmb (K : Subfield ℝ) (P : Type*)
    [Field P] [LinearOrder P] [IsStrictOrderedRing P]
    [(realExpansion (powerFunctionFamily K)).Structure P]
    [CompatibleRealExpansion (powerFunctionFamily K) P]
    [P ⊨ realExpansionTheory (powerFunctionFamily K)] :
    ℝ ↪[realExpansion (powerFunctionFamily K)] P where
  toFun := realEmbed (powerFunctionFamily K) P
  inj' := fun r s hrs ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (realEmbed_lt_iff.mpr hlt).ne hrs
    · exact (realEmbed_lt_iff.mpr hgt).ne' hrs
  map_fun' := fun {n} sym x ↦ by
    have hR : ℝ ⊨ realExpansionTheory (powerFunctionFamily K) := by
      rw [realExpansionTheory_def]; infer_instance
    cases sym with
    | constSym r =>
      change realEmbed (powerFunctionFamily K) P
          (Structure.funMap (L := realExpansion (powerFunctionFamily K)) (M := ℝ)
            (.constSym r) x) =
        Structure.funMap (L := realExpansion (powerFunctionFamily K)) (M := P)
          (.constSym r) (realEmbed (powerFunctionFamily K) P ∘ x)
      have h1 : Structure.funMap (L := realExpansion (powerFunctionFamily K)) (M := ℝ)
          (.constSym r) x = r := rfl
      rw [h1, realEmbed_apply]
      exact congrArg _ (Subsingleton.elim _ _)
    | addSym =>
      change realEmbed (powerFunctionFamily K) P (x 0 + x 1) =
        Structure.funMap (L := realExpansion (powerFunctionFamily K)) (M := P)
          .addSym (realEmbed (powerFunctionFamily K) P ∘ x)
      rw [CompatibleRealExpansion.funMap_add, map_add]; rfl
    | mulSym =>
      change realEmbed (powerFunctionFamily K) P (x 0 * x 1) =
        Structure.funMap (L := realExpansion (powerFunctionFamily K)) (M := P)
          .mulSym (realEmbed (powerFunctionFamily K) P ∘ x)
      rw [CompatibleRealExpansion.funMap_mul, map_mul]; rfl
    | familySym f hf =>
      rcases n with _ | _ | n
      · exact hf.elim
      · obtain ⟨r, hrK, rfl⟩ := hf
        have harg : (realEmbed (powerFunctionFamily K) P ∘ x) =
            ![realEmbed (powerFunctionFamily K) P (x 0)] := by
          funext i; fin_cases i; rfl
        change realEmbed (powerFunctionFamily K) P (powFun K ⟨r, hrK⟩ (x 0)) =
          Structure.funMap (L := realExpansion (powerFunctionFamily K)) (M := P)
            (powFunSym K ⟨r, hrK⟩) (realEmbed (powerFunctionFamily K) P ∘ x)
        rw [harg]
        change realEmbed (powerFunctionFamily K) P (powFun K ⟨r, hrK⟩ (x 0)) =
          powFun K ⟨r, hrK⟩ (realEmbed (powerFunctionFamily K) P (x 0))
        by_cases hx0 : 0 < x 0
        · simp only [powFun_real, hx0, ↓reduceIte, powFun_realEmbed ⟨r, hrK⟩ hx0]
        · push Not at hx0
          have hx0P : realEmbed (powerFunctionFamily K) P (x 0) ≤ 0 := by
            simpa only [map_zero] using
              (realEmbed_le_iff (F := powerFunctionFamily K) (N := P)).mpr hx0
          rw [powFun_eq_zero_of_le_zero ⟨r, hrK⟩ hx0, map_zero,
            powFun_eq_zero_of_le_zero ⟨r, hrK⟩ hx0P]
      · exact hf.elim
  map_rel' := fun {n} r x ↦ by
    cases r
    change Structure.RelMap (L := realExpansion (powerFunctionFamily K)) (M := P)
        RealExpansionRel.leSym (realEmbed (powerFunctionFamily K) P ∘ x) ↔ x 0 ≤ x 1
    rw [CompatibleRealExpansion.relMap_le]
    exact realEmbed_le_iff

/-- Positive Boolean combinations of 1-variable order comparisons against real constants. -/
private inductive OrderFormula (K : Subfield ℝ) :
    (realExpansion (powerFunctionFamily K)).Formula (Fin 1) → Prop
  | top : OrderFormula K ⊤
  | bot : OrderFormula K ⊥
  | lt_right (r : ℝ) :
      OrderFormula K (reLt (powerFunctionFamily K) (reConst (powerFunctionFamily K) r) (Term.var 0))
  | lt_left (r : ℝ) :
      OrderFormula K (reLt (powerFunctionFamily K) (Term.var 0) (reConst (powerFunctionFamily K) r))
  | eq_const (r : ℝ) :
      OrderFormula K (Term.equal (Term.var 0) (reConst (powerFunctionFamily K) r))
  | inf {φ ψ} : OrderFormula K φ → OrderFormula K ψ → OrderFormula K (φ ⊓ ψ)
  | sup {φ ψ} : OrderFormula K φ → OrderFormula K ψ → OrderFormula K (φ ⊔ ψ)

private lemma OrderFormula.isFiniteUnionOfPointsAndIntervals {K : Subfield ℝ}
    {ψ : (realExpansion (powerFunctionFamily K)).Formula (Fin 1)}
    (hψ : OrderFormula K ψ) :
    {t : ℝ | ψ.Realize ![t]}.IsFiniteUnionOfPointsAndIntervals := by
  have hR : ℝ ⊨ realExpansionTheory (powerFunctionFamily K) := by
    rw [realExpansionTheory_def]; infer_instance
  induction hψ with
  | top =>
    simpa [Formula.realize_top] using IsFiniteUnionOfPointsAndIntervals.univ (M := ℝ)
  | bot =>
    simpa [Formula.realize_bot] using IsFiniteUnionOfPointsAndIntervals.empty (M := ℝ)
  | lt_right r =>
    have hset : {t : ℝ | (reLt (powerFunctionFamily K)
        (reConst (powerFunctionFamily K) r) (Term.var 0)).Realize ![t]} = Set.Ioi r := by
      ext t
      rw [Set.mem_ofPred_eq, realize_reLt, realize_reConst, Term.realize_var]
      rfl
    rw [hset]
    exact IsFiniteUnionOfPointsAndIntervals.Ioi r
  | lt_left r =>
    have hset : {t : ℝ | (reLt (powerFunctionFamily K)
        (Term.var 0) (reConst (powerFunctionFamily K) r)).Realize ![t]} = Set.Iio r := by
      ext t
      rw [Set.mem_ofPred_eq, realize_reLt, realize_reConst, Term.realize_var]
      rfl
    rw [hset]
    exact IsFiniteUnionOfPointsAndIntervals.Iio r
  | eq_const r =>
    have hset : {t : ℝ | (Term.equal (Term.var 0)
        (reConst (powerFunctionFamily K) r)).Realize ![t]} = {r} := by
      ext t
      rw [Set.mem_ofPred_eq, Formula.realize_equal, realize_reConst, Term.realize_var]
      rfl
    rw [hset]
    exact IsFiniteUnionOfPointsAndIntervals.singleton r
  | @inf φ₁ φ₂ _ _ ih₁ ih₂ =>
    have hset : {t : ℝ | (φ₁ ⊓ φ₂).Realize ![t]} =
        {t : ℝ | φ₁.Realize ![t]} ∩ {t : ℝ | φ₂.Realize ![t]} := by
      ext t; simp [Formula.realize_inf]
    rw [hset]; exact ih₁.inter ih₂
  | @sup φ₁ φ₂ _ _ ih₁ ih₂ =>
    have hset : {t : ℝ | (φ₁ ⊔ φ₂).Realize ![t]} =
        {t : ℝ | φ₁.Realize ![t]} ∪ {t : ℝ | φ₂.Realize ![t]} := by
      ext t; simp [Formula.realize_sup]
    rw [hset]; exact ih₁.union ih₂

/-- **First-Order O-Minimality of $\mathbb{R}^K$ on `ℝ`**:
every 1-variable definable subset of `ℝ` in `realExpansion (powerFunctionFamily K)` is equivalent
modulo `realExpansionTheory (powerFunctionFamily K)` to an `OrderFormula K`, hence is a finite
union of points and open intervals. -/
theorem isOMinimal_powerFunctionFamily (K : Subfield ℝ) :
    (realExpansion (powerFunctionFamily K)).IsOMinimal ℝ := by
  have hR : ℝ ⊨ realExpansionTheory (powerFunctionFamily K) := by
    rw [realExpansionTheory_def]; infer_instance
  rw [isOMinimal_iff]
  intro s hs
  have hS_def : (Set.univ : Set ℝ).Definable (realExpansion (powerFunctionFamily K))
      {x : Fin 1 → ℝ | x 0 ∈ s} := hs
  obtain ⟨φ, hφ_eq⟩ := Set.empty_definable_iff.mp
    ((realExpansion_definable_iff_empty (Set.univ : Set ℝ)).mp hS_def)
  let L := realExpansion (powerFunctionFamily K)
  let T := realExpansionTheory (powerFunctionFamily K)
  let Δ : Set L[[Fin 1]].Sentence := Formula.equivSentence '' {ψ | OrderFormula K ψ}
  have htop : (⊤ : L[[Fin 1]].Sentence) ∈ Δ := ⟨⊤, OrderFormula.top, rfl⟩
  have hbot : (⊥ : L[[Fin 1]].Sentence) ∈ Δ := ⟨⊥, OrderFormula.bot, rfl⟩
  have hinf : ∀ a ∈ Δ, ∀ b ∈ Δ, a ⊓ b ∈ Δ := by
    rintro _ ⟨ψ₁, h₁, rfl⟩ _ ⟨ψ₂, h₂, rfl⟩
    exact ⟨ψ₁ ⊓ ψ₂, OrderFormula.inf h₁ h₂, rfl⟩
  have hsup : ∀ a ∈ Δ, ∀ b ∈ Δ, a ⊔ b ∈ Δ := by
    rintro _ ⟨ψ₁, h₁, rfl⟩ _ ⟨ψ₂, h₂, rfl⟩
    exact ⟨ψ₁ ⊔ ψ₂, OrderFormula.sup h₁ h₂, rfl⟩
  have hex : ∃ δ ∈ Δ, (L.lhomWithConstants (Fin 1)).onTheory T ⊨ᵇ
      (Formula.equivSentence φ).iff δ := by
    rw [Theory.exists_mem_iff_of_completeType_sep htop hbot hinf hsup]
    intro p q hpq hφp
    obtain ⟨M₁, a₁, rfl⟩ := Theory.exists_modelType_is_realized_in (T := T) p
    obtain ⟨M₂, a₂, rfl⟩ := Theory.exists_modelType_is_realized_in (T := T) q
    let _ : Field M₁ := fieldOfRealExpansion (powerFunctionFamily K) M₁
    let _ : LinearOrder M₁ := linearOrderOfRealExpansion (powerFunctionFamily K) M₁
    have _ : IsStrictOrderedRing M₁ :=
      isStrictOrderedRing_of_realExpansion (powerFunctionFamily K) M₁
    have _ : CompatibleRealExpansion (powerFunctionFamily K) M₁ :=
      compatibleRealExpansion_of_models (powerFunctionFamily K) M₁
    let _ : Field M₂ := fieldOfRealExpansion (powerFunctionFamily K) M₂
    let _ : LinearOrder M₂ := linearOrderOfRealExpansion (powerFunctionFamily K) M₂
    have _ : IsStrictOrderedRing M₂ :=
      isStrictOrderedRing_of_realExpansion (powerFunctionFamily K) M₂
    have _ : CompatibleRealExpansion (powerFunctionFamily K) M₂ :=
      compatibleRealExpansion_of_models (powerFunctionFamily K) M₂
    let f₁ := realEmbedPowEmb K M₁
    let f₂ := realEmbedPowEmb K M₂
    let B₀ : ResSub K M₁ := resRangeOfPowEmb f₁
    have hB₀_pow := powFun_mem_resRangeOfPowEmb f₁
    let g₀ : ResEmb K M₂ B₀ :=
      @Language.ElementaryEmbedding.comp (realExpansion (restrictedPowerFamily K)) B₀ ℝ M₂
        (@ElementarySubstructure.inducedStructure _ _ (resStructureOfPow K M₁) B₀)
        (resStructureOfPow K ℝ) (resStructureOfPow K M₂)
        (resElemEmbOfPowEmb f₂) (resEmbInvOfPowEmb f₁)
    have hg₀_pow : ∀ (r : K) (a : B₀),
        g₀ ⟨powFun K r a.val, hB₀_pow r a.val a.property⟩ = powFun K r (g₀ a) := fun r a ↦ by
      change f₂ (resEmbInvOfPowEmb f₁ ⟨powFun K r a.val, hB₀_pow r a.val a.property⟩) =
        powFun K r (f₂ (resEmbInvOfPowEmb f₁ a))
      rw [resEmbInvOfPowEmb_map_powFun f₁ r a]
      exact powEmb_map_powFun f₂ r _
    have htransfer : ∀ {ψ : L.Formula (Fin 1)}, OrderFormula K ψ →
        ψ.Realize a₁ → ψ.Realize a₂ := fun {ψ} hψ h1 ↦
      Theory.CompleteType.formula_mem_typeOf.mp
        (hpq (Formula.equivSentence ψ) ⟨ψ, hψ, rfl⟩
          (Theory.CompleteType.formula_mem_typeOf.mpr h1))
    have hcut : @SameCut (restrictedPowerFamily K) M₁ M₂ _ (resStructureOfPow K M₁) _
        (resStructureOfPow K M₂) B₀ g₀ (a₁ 0) (a₂ 0) := by
      intro x
      let r : ℝ := ((mem_resRangeOfPowEmb_iff f₁).mp x.property).choose
      have hx1 : realEmbed (powerFunctionFamily K) M₁ r = x.val :=
        ((mem_resRangeOfPowEmb_iff f₁).mp x.property).choose_spec
      have hgx : g₀ x = realEmbed (powerFunctionFamily K) M₂ r := rfl
      have hlt_r : realEmbed (powerFunctionFamily K) M₁ r < a₁ 0 →
          realEmbed (powerFunctionFamily K) M₂ r < a₂ 0 := fun h ↦ by
        have h' := htransfer (OrderFormula.lt_right r)
          (by simpa only [realize_reLt, realize_reConst, Term.realize_var] using h)
        simpa only [realize_reLt, realize_reConst, Term.realize_var] using h'
      have hlt_l : a₁ 0 < realEmbed (powerFunctionFamily K) M₁ r →
          a₂ 0 < realEmbed (powerFunctionFamily K) M₂ r := fun h ↦ by
        have h' := htransfer (OrderFormula.lt_left r)
          (by simpa only [realize_reLt, realize_reConst, Term.realize_var] using h)
        simpa only [realize_reLt, realize_reConst, Term.realize_var] using h'
      have heq_r : a₁ 0 = realEmbed (powerFunctionFamily K) M₁ r →
          a₂ 0 = realEmbed (powerFunctionFamily K) M₂ r := fun h ↦ by
        have h' := htransfer (OrderFormula.eq_const r)
          (by simpa only [Formula.realize_equal, realize_reConst, Term.realize_var] using h)
        simpa only [Formula.realize_equal, realize_reConst, Term.realize_var] using h'
      rw [← hx1, hgx]
      rcases lt_trichotomy (realEmbed (powerFunctionFamily K) M₁ r) (a₁ 0) with hlt | heq | hgt
      · have hlt' := hlt_r hlt
        exact ⟨⟨fun _ ↦ hlt, fun _ ↦ hlt'⟩,
          ⟨fun h ↦ absurd (h.trans hlt') (lt_irrefl _),
            fun h ↦ absurd (h.trans hlt) (lt_irrefl _)⟩⟩
      · have heq' := heq_r heq.symm
        exact ⟨⟨fun h ↦ absurd (heq' ▸ h) (lt_irrefl _),
            fun h ↦ absurd (heq ▸ h) (lt_irrefl _)⟩,
          ⟨fun h ↦ absurd (heq' ▸ h) (lt_irrefl _),
            fun h ↦ absurd (heq ▸ h) (lt_irrefl _)⟩⟩
      · have hgt' := hlt_l hgt
        exact ⟨⟨fun h ↦ absurd (h.trans hgt') (lt_irrefl _),
            fun h ↦ absurd (h.trans hgt) (lt_irrefl _)⟩,
          ⟨fun _ ↦ hgt, fun _ ↦ hgt'⟩⟩
    obtain ⟨B', _, ha₁_mem, hB'_pow, g', _, hg'_a₁, hg'_pow⟩ :=
      exists_pow_ext_with_target B₀ hB₀_pow g₀ hg₀_pow hcut
    have hφ_M₁ : φ.Realize a₁ := Theory.CompleteType.formula_mem_typeOf.mp hφp
    have htr := realize_formula_of_pow_ext B' hB'_pow g' hg'_pow φ ![⟨a₁ 0, ha₁_mem⟩]
    have hv1 : (fun i : Fin 1 ↦ ((![⟨a₁ 0, ha₁_mem⟩] i : B') : M₁)) = a₁ := by
      funext i; fin_cases i; rfl
    have hv2 : g' ∘ (![⟨a₁ 0, ha₁_mem⟩] : Fin 1 → B') = a₂ := by
      funext i; fin_cases i; exact hg'_a₁
    rw [hv1, hv2] at htr
    exact Theory.CompleteType.formula_mem_typeOf.mpr (htr.mp hφ_M₁)
  obtain ⟨_, ⟨ψ, hψ_ord, rfl⟩, hmod⟩ := hex
  have htypes := (Theory.onTheory_models_iff_typesWith_eq
    (Formula.equivSentence φ) (Formula.equivSentence ψ)).mp hmod
  let Rmod : T.ModelType.{0, 0, 0} := Theory.ModelType.of T ℝ
  have hs_eq : s = {t : ℝ | ψ.Realize ![t]} := by
    ext t
    have hmem_s : t ∈ s ↔ φ.Realize ![t] := by
      have h := Set.ext_iff.mp hφ_eq ![t]
      simpa only [Set.mem_ofPred_eq, Matrix.cons_val_zero] using h
    have htype_iff : Formula.equivSentence φ ∈ T.typeOf (M := Rmod) ![t] ↔
        Formula.equivSentence ψ ∈ T.typeOf (M := Rmod) ![t] :=
      Set.ext_iff.mp htypes (T.typeOf (M := Rmod) ![t])
    rw [Theory.CompleteType.formula_mem_typeOf, Theory.CompleteType.formula_mem_typeOf] at htype_iff
    exact hmem_s.trans htype_iff
  rw [hs_eq]
  exact hψ_ord.isFiniteUnionOfPointsAndIntervals

end OMinimalityProof

/-! ### 3. Polynomial Boundedness and Exact Exponent Field `K` -/

section PolynomialBoundednessAndExponents

/-- Natural-power term `t ^ n` in `realExpansion F`. -/
private def reNatPow (F : FunctionFamily) {k : ℕ}
    (t : (realExpansion F).Term (Fin k)) : ℕ → (realExpansion F).Term (Fin k)
  | 0 => reConst F 1
  | n + 1 => reMul F (reNatPow F t n) t

private lemma realize_reNatPow {F : FunctionFamily} {M : Type*}
    [Field M] [LinearOrder M] [IsStrictOrderedRing M]
    [(realExpansion F).Structure M] [CompatibleRealExpansion F M]
    [M ⊨ realExpansionTheory F] {k : ℕ} (v : Fin k → M)
    (t : (realExpansion F).Term (Fin k)) (n : ℕ) :
    (reNatPow F t n).realize v = (t.realize v) ^ n := by
  induction n with
  | zero => rw [reNatPow, realize_reConst, map_one, pow_zero]
  | succ n ih => simp [reNatPow, ih, pow_succ]

/-- Realizing `φ.relabel Fin.elim0` as a sentence agrees with `φ.Realize Fin.elim0`. -/
private lemma realize_relabel_elim0 {L : Language} {P : Type*} [L.Structure P]
    (φ : L.Formula (Fin 0)) :
    (P ⊨ φ.relabel Fin.elim0) ↔ φ.Realize (Fin.elim0 : Fin 0 → P) := by
  change Formula.Realize (M := P) (φ.relabel Fin.elim0) default ↔
    φ.Realize (Fin.elim0 : Fin 0 → P)
  rw [Formula.realize_relabel]
  exact iff_of_eq (congrArg φ.Realize (Subsingleton.elim _ _))

/-- Realizing `∀ x > M, ∀ y, φ(x, y) → ψ(x, y)` packaged as a `realExpansion F` sentence. -/
private lemma realize_forall_gt_rel {F : FunctionFamily} {P : Type}
    [Field P] [LinearOrder P] [IsStrictOrderedRing P]
    [(realExpansion F).Structure P] [CompatibleRealExpansion F P]
    [P ⊨ realExpansionTheory F]
    (M : ℝ) (φ ψ : (realExpansion F).Formula (Fin 2)) :
    (P ⊨ (reAllLast (reLt F (reConst F M) (Term.var 0) ⟹
      reAllLast (φ ⟹ ψ))).relabel Fin.elim0) ↔
      ∀ x : P, realEmbed F P M < x → ∀ y : P, φ.Realize ![x, y] → ψ.Realize ![x, y] := by
  rw [realize_relabel_elim0, realize_reAllLast]
  refine forall_congr' fun x ↦ ?_
  rw [Formula.realize_imp, realize_reLt, realize_reConst, Term.realize_var, realize_reAllLast]
  refine imp_congr Iff.rfl (forall_congr' fun y ↦ ?_)
  have hxy : Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → P) x) y = ![x, y] := by
    funext i; fin_cases i <;> rfl
  rw [Formula.realize_imp, hxy]

/-- An unbounded-above finite union of points and open intervals in `ℝ` contains an upper ray
`Set.Ioi M₀`. -/
private lemma exists_Ioi_subset_of_unbounded_above {S : Set ℝ}
    (hS : S.IsFiniteUnionOfPointsAndIntervals)
    (hunb : ∀ M : ℝ, ∃ t : ℝ, M < t ∧ t ∈ S) :
    ∃ M₀ : ℝ, Set.Ioi M₀ ⊆ S := by
  classical
  obtain ⟨P, ℐ, hP, hℐ, hℐ_open, hS_eq⟩ := hS
  by_contra hno
  simp only [not_exists, Set.not_subset] at hno
  have hI_bdd : ∀ I ∈ ℐ, ∃ b : ℝ, ∀ t ∈ I, t ≤ b := by
    intro I hI
    rcases hℐ_open I hI with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
    · exact ⟨0, fun _ h ↦ h.elim⟩
    · exfalso
      obtain ⟨t, _, ht⟩ := hno 0
      exact ht (hS_eq ▸ Or.inr (Set.mem_sUnion.mpr ⟨Set.univ, hI, trivial⟩))
    · exact ⟨b, fun t ht ↦ le_of_lt ht⟩
    · exfalso
      obtain ⟨t, ht_gt, ht⟩ := hno a
      exact ht (hS_eq ▸ Or.inr (Set.mem_sUnion.mpr ⟨Set.Ioi a, hI, ht_gt⟩))
    · exact ⟨b, fun t ht ↦ le_of_lt ht.2⟩
  choose bI hbI using hI_bdd
  let bP : ℝ := if h : hP.toFinset.Nonempty then hP.toFinset.max' h else 0
  let bℐ : ℝ := if h : hℐ.toFinset.Nonempty then
    (hℐ.toFinset.attach.image fun I ↦ bI I.val (hℐ.mem_toFinset.mp I.property)).max'
      (Finset.image_nonempty.mpr (Finset.attach_nonempty_iff.mpr h)) else 0
  let M : ℝ := max bP bℐ
  obtain ⟨t, htM, htS⟩ := hunb M
  rw [hS_eq] at htS
  rcases htS with htP | ⟨I, hI, htI⟩
  · have ht_fin : t ∈ hP.toFinset := hP.mem_toFinset.mpr htP
    have hne : hP.toFinset.Nonempty := ⟨t, ht_fin⟩
    have hle : t ≤ bP := by
      simp only [bP, hne, ↓reduceDIte]
      exact Finset.le_max' _ t ht_fin
    linarith [le_max_left bP bℐ]
  · have hI_fin : I ∈ hℐ.toFinset := hℐ.mem_toFinset.mpr hI
    have hne : hℐ.toFinset.Nonempty := ⟨I, hI_fin⟩
    have hle : bI I hI ≤ bℐ := by
      simp only [bℐ, hne, ↓reduceDIte]
      refine Finset.le_max' _ (bI I hI) ?_
      exact Finset.mem_image.mpr ⟨⟨I, hI_fin⟩, Finset.mem_attach _ _, rfl⟩
    linarith [hbI I hI t htI, le_max_right bP bℐ]

/-- **Polynomial Boundedness and Exact Exponent Field for $\mathbb{R}^K$**:
in the geometric o-minimal structure induced by `isOMinimal_powerFunctionFamily K`, every
eventually definable function is polynomially bounded and `definableExponents = ↑K`. -/
theorem isPolynomiallyBounded_and_definableExponents_powerFunctionFamily (K : Subfield ℝ)
    (hOmin : (realExpansion (powerFunctionFamily K)).IsOMinimal ℝ) :
    (toOMinimalStructureOfRealExpansion hOmin).IsPolynomiallyBounded ∧
    (toOMinimalStructureOfRealExpansion hOmin).definableExponents = ↑K := by
  have hR : ℝ ⊨ realExpansionTheory (powerFunctionFamily K) := by
    rw [realExpansionTheory_def]; infer_instance
  let F := powerFunctionFamily K
  let L := realExpansion F
  -- Step 1: Take `N ≻ ℝ` with `c > ℝ`
  obtain ⟨N, _, _, _, _, _, _, jR, c, hc_gt⟩ := exists_elemExt_gt_all (F := F) (M' := ℝ)
  have hjR_eq : ∀ r : ℝ, jR r = realEmbed F N r := fun r ↦ by
    have h := jR.toEmbedding.map_fun (RealExpansionFunc.constSym (F := F) r) finZeroElim
    change jR (Structure.funMap (L := L) (M := ℝ) (.constSym r) finZeroElim) =
      Structure.funMap (L := L) (M := N) (.constSym r) (jR ∘ finZeroElim) at h
    rw [realEmbed_apply]
    exact h.trans (congrArg _ (Subsingleton.elim _ _))
  have hreal_lt_c : ∀ r : ℝ, realEmbed F N r < c := fun r ↦ by
    rw [← hjR_eq r]; exact hc_gt r
  have hc_pos : 0 < c := by
    simpa only [map_zero] using hreal_lt_c 0
  -- Step 2: Build `B₀ = range (realEmbed F N)` and `B_c = dcl(B₀ ∪ {c^r | r ∈ K})`
  let _ := resStructureOfPow K N
  have _ : CompatibleRealExpansion (restrictedPowerFamily K) N :=
    compatibleRealExpansion_resStructureOfPow
  have _ : N ⊨ realExpansionTheory (restrictedPowerFamily K) :=
    models_restrictedPowerFamily_of_models_powerFunctionFamily
  let B₀ : ResSub K N := resRangeOfPowEmb jR.toEmbedding
  have hB₀_pow := powFun_mem_resRangeOfPowEmb jR.toEmbedding
  have hval_c : ∀ a ∈ (B₀ : Set N), 0 < a → ¬ isPosUnitVal (c / a) := by
    intro a ha ha_pos ⟨n, hn, _, hhi⟩
    obtain ⟨r, rfl⟩ := (mem_resRangeOfPowEmb_iff jR.toEmbedding).mp ha
    have ha_eq : jR.toEmbedding r = realEmbed F N r := hjR_eq r
    have hr_pos : 0 < r := realEmbed_pos_iff.mp (ha_eq ▸ ha_pos)
    have hc_le : c ≤ (n : N) * realEmbed F N r :=
      (div_le_iff₀ (realEmbed_pos_iff.mpr hr_pos)).mp (ha_eq ▸ hhi)
    have hnr : (n : N) * realEmbed F N r = realEmbed F N ((n : ℝ) * r) := by
      rw [map_mul, map_natCast]
    exact absurd (hc_le.trans_lt (hnr ▸ hreal_lt_c ((n : ℝ) * r))) (lt_irrefl _)
  have hcut_id : @SameCut (restrictedPowerFamily K) N N _ (resStructureOfPow K N) _
      (resStructureOfPow K N) B₀ B₀.subtype c c := fun _ ↦ ⟨Iff.rfl, Iff.rfl⟩
  obtain ⟨B_c, hsub_B₀_Bc, hc_pow_mem, hBc_pow, _, _, _, _, hBc_span, _⟩ :=
    exists_pow_ext_valStep (N := N) (M' := N) B₀ hB₀_pow B₀.subtype (fun _ _ ↦ rfl)
      hc_pos hval_c hcut_id
  have hc_Bc : c ∈ (B_c : Set N) := by
    simpa only [powFun_one_exp hc_pos] using hc_pow_mem 1
  -- Step 3: Every element uniquely `L_pow`-defined at `c` lies in `B_c`
  have hmem_Bc_of_unique : ∀ (φ : L.Formula (Fin 2)) (y₀ : N),
      φ.Realize ![c, y₀] →
      (∀ y : N, φ.Realize ![c, y] → y = y₀) → y₀ ∈ (B_c : Set N) := by
    intro φ y₀ hφ_y₀ huniq
    by_contra hy₀_not
    obtain ⟨M'', _, _, _, _, _, _, j, y', hL, hU, hy'_ne⟩ :=
      exists_elemExt_realizing_orderCut_ne (F := F)
        {z ∈ (B_c : Set N) | z < y₀} {z ∈ (B_c : Set N) | y₀ < z} y₀
        (fun _ h ↦ h.2) (fun _ h ↦ h.2)
    let _ := resStructureOfPow K M''
    let g₁ : ResEmb K M'' B_c :=
      @Language.ElementaryEmbedding.comp (realExpansion (restrictedPowerFamily K)) B_c N M''
        (@ElementarySubstructure.inducedStructure _ _ (resStructureOfPow K N) B_c)
        (resStructureOfPow K N) (resStructureOfPow K M'')
        (resElemEmbOfPowEmb j.toEmbedding) B_c.subtype
    have hg₁_pow : ∀ (r : K) (a : B_c),
        g₁ ⟨powFun K r a.val, hBc_pow r a.val a.property⟩ = powFun K r (g₁ a) := fun r a ↦
      powEmb_map_powFun j.toEmbedding r a.val
    have hcut_y : @SameCut (restrictedPowerFamily K) N M'' _ (resStructureOfPow K N) _
        (resStructureOfPow K M'') B_c g₁ y₀ y' := by
      intro a
      have hne : a.val ≠ y₀ := fun h ↦ hy₀_not (h ▸ a.property)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt' : g₁ a < y' := hL a.val ⟨a.property, hlt⟩
        exact ⟨⟨fun _ ↦ hlt, fun _ ↦ hlt'⟩,
          ⟨fun h ↦ absurd (h.trans hlt') (lt_irrefl _),
            fun h ↦ absurd (h.trans hlt) (lt_irrefl _)⟩⟩
      · have hgt' : y' < g₁ a := hU a.val ⟨a.property, hgt⟩
        exact ⟨⟨fun h ↦ absurd (h.trans hgt') (lt_irrefl _),
            fun h ↦ absurd (h.trans hgt) (lt_irrefl _)⟩,
          ⟨fun _ ↦ hgt, fun _ ↦ hgt'⟩⟩
    obtain ⟨B', hsub', hy₀_B', hB'_pow, g', hg'_Bc, hg'_y₀, hg'_pow⟩ :=
      exists_pow_ext_with_target B_c hBc_pow g₁ hg₁_pow hcut_y
    have hφ_M'' : φ.Realize ![j c, y'] := by
      have htr := realize_formula_of_pow_ext B' hB'_pow g' hg'_pow φ
        ![⟨c, hsub' hc_Bc⟩, ⟨y₀, hy₀_B'⟩]
      have hv1 : (fun i : Fin 2 ↦ ((![⟨c, hsub' hc_Bc⟩, ⟨y₀, hy₀_B'⟩] i : B') : N)) =
          ![c, y₀] := by
        funext i; fin_cases i <;> rfl
      have hv2 : g' ∘ (![⟨c, hsub' hc_Bc⟩, ⟨y₀, hy₀_B'⟩] : Fin 2 → B') =
          ![j c, y'] := by
        funext i
        fin_cases i
        · exact hg'_Bc ⟨c, hc_Bc⟩
        · exact hg'_y₀
      rw [hv1, hv2] at htr
      exact htr.mp hφ_y₀
    -- Transfer uniqueness `∀ y, φ(c, y) → y = y₀` along `j : N ↪ₑ M''`
    let uniqF : L.Formula (Fin 2) :=
      reAllLast (φ.relabel ![0, 2] ⟹ Term.equal (Term.var (2 : Fin 3)) (Term.var (1 : Fin 3)))
    have huniq_real : ∀ {P : Type} [L.Structure P] (u v : P),
        uniqF.Realize ![u, v] ↔ ∀ y : P, φ.Realize ![u, y] → y = v := fun u v ↦ by
      rw [realize_reAllLast]
      refine forall_congr' fun y ↦ ?_
      rw [Formula.realize_imp, Formula.realize_relabel, Formula.realize_equal,
        Term.realize_var, Term.realize_var]
      have harg : (Fin.snoc ![u, v] y ∘ (![0, 2] : Fin 2 → Fin 3)) = ![u, y] := by
        funext i; fin_cases i <;> rfl
      rw [harg]
      rfl
    have huniq_M'' : ∀ y : M'', φ.Realize ![j c, y] → y = j y₀ := by
      have h1 := (j.map_formula uniqF ![c, y₀]).mpr ((huniq_real c y₀).mpr huniq)
      have harg : (j ∘ ![c, y₀]) = ![j c, j y₀] := by funext i; fin_cases i <;> rfl
      rw [harg, huniq_real] at h1
      exact h1
    exact hy'_ne (huniq_M'' y' hφ_M'')
  -- Step 4: Extract defining formula & unique value `y₀ ∈ B_c` for eventually definable `f`
  have hev_extract : ∀ (f : ℝ → ℝ),
      (toOMinimalStructureOfRealExpansion hOmin).IsEventuallyDefinableFun f →
      ∃ (a : ℝ) (φ : L.Formula (Fin 2)) (y₀ : N),
        (∀ x y : ℝ, φ.Realize ![x, y] ↔ a < x ∧ y = f x) ∧
        y₀ ∈ (B_c : Set N) ∧
        φ.Realize ![c, y₀] ∧
        (∀ y : N, φ.Realize ![c, y] → y = y₀) := by
    intro f ⟨a, ha⟩
    have hdef : (Set.univ : Set ℝ).Definable L
        {z : Fin 2 → ℝ | a < z 0 ∧ z 1 = f (z 0)} := by
      have h := (mem_toOMinimalStructureOfRealExpansion_definableSets_iff (h := hOmin)).mp ha
      convert h using 1
      ext z; rfl
    obtain ⟨φ, hφ_eq⟩ := Set.empty_definable_iff.mp
      ((realExpansion_definable_iff_empty (Set.univ : Set ℝ)).mp hdef)
    have hφ_real : ∀ x y : ℝ, φ.Realize ![x, y] ↔ a < x ∧ y = f x := fun x y ↦ by
      have h := Set.ext_iff.mp hφ_eq ![x, y]
      simpa only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one] using h.symm
    -- Transfer `∀ x > a, ∃! y, φ(x, y)` from `ℝ` to `N`
    let exUniqSent : L.Sentence :=
      (reAllLast (reLt F (reConst F a) (Term.var 0) ⟹
        reExLast (φ ⊓ reAllLast
          (φ.relabel ![0, 2] ⟹
            Term.equal (Term.var (2 : Fin 3)) (Term.var (1 : Fin 3)))))).relabel Fin.elim0
    have hsent_real : ∀ {P : Type} [Field P] [LinearOrder P] [IsStrictOrderedRing P]
        [L.Structure P] [CompatibleRealExpansion F P] [P ⊨ realExpansionTheory F],
        (P ⊨ exUniqSent) ↔
          ∀ x : P, realEmbed F P a < x →
            ∃ y : P, φ.Realize ![x, y] ∧ ∀ y' : P, φ.Realize ![x, y'] → y' = y := by
      intro P _ _ _ _ _ _
      rw [realize_relabel_elim0, realize_reAllLast]
      refine forall_congr' fun x ↦ ?_
      rw [Formula.realize_imp, realize_reLt, realize_reConst, Term.realize_var]
      have hx0 : (Fin.snoc (Fin.elim0 : Fin 0 → P) x : Fin 1 → P) 0 = x := rfl
      rw [hx0]
      refine imp_congr_right fun _ ↦ ?_
      rw [realize_reExLast]
      refine exists_congr fun y ↦ ?_
      rw [Formula.realize_inf, realize_reAllLast]
      have hxy : Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → P) x) y = ![x, y] := by
        funext i; fin_cases i <;> rfl
      rw [hxy]
      refine and_congr_right fun _ ↦ forall_congr' fun y' ↦ ?_
      rw [Formula.realize_imp, Formula.realize_relabel, Formula.realize_equal,
        Term.realize_var, Term.realize_var]
      have hxy' : (Fin.snoc ![x, y] y' ∘ (![0, 2] : Fin 2 → Fin 3)) = ![x, y'] := by
        funext i; fin_cases i <;> rfl
      rw [hxy']
      rfl
    have hR_sent : ℝ ⊨ exUniqSent := hsent_real.mpr fun x hx ↦
      ⟨f x, (hφ_real x (f x)).mpr ⟨hx, rfl⟩, fun y' hy' ↦ ((hφ_real x y').mp hy').2⟩
    have hN_sent := (hsent_real (P := N)).mp (realize_sentence_of_real exUniqSent hR_sent)
    obtain ⟨y₀, hφ_y₀, huniq_y₀⟩ := hN_sent c (hreal_lt_c a)
    exact ⟨a, φ, y₀, hφ_real, hmem_Bc_of_unique φ y₀ hφ_y₀ huniq_y₀,
      hφ_y₀, huniq_y₀⟩
  -- Step 5: Prove `IsPolynomiallyBounded` and `definableExponents = ↑K`
  refine ⟨?_, ?_⟩
  · -- Polynomial boundedness
    intro f hf
    obtain ⟨a, φ, y₀, hφ_real, hy₀_Bc, hφ_y₀, huniq_y₀⟩ := hev_extract f hf
    have hex_N0 : ∃ N₀ : ℕ, |y₀| < c ^ N₀ := by
      by_cases hy0 : y₀ = 0
      · refine ⟨0, ?_⟩
        rw [hy0, abs_zero, pow_zero]; exact zero_lt_one
      · have habs_pos : 0 < |y₀| := abs_pos.mpr hy0
        have habs_Bc : |y₀| ∈ (B_c : Set N) := by
          rcases lt_or_gt_of_ne hy0 with hneg | hpos
          · rw [abs_of_neg hneg]
            have hm1 : (-1 : N) ∈ (B_c : Set N) := by
              have h1 : realEmbed F N (-1 : ℝ) ∈ (B_c : Set N) :=
                hsub_B₀_Bc ((mem_resRangeOfPowEmb_iff jR.toEmbedding).mpr ⟨-1, hjR_eq (-1)⟩)
              simpa only [map_neg, map_one] using h1
            have hmul := mul_mem_elementarySubstructure B_c hm1 hy₀_Bc
            simpa only [neg_one_mul] using hmul
          · rw [abs_of_pos hpos]; exact hy₀_Bc
        obtain ⟨a₀, ha₀_B₀, ha₀_pos, k, w, hk, n, hn, _, hhi⟩ :=
          hBc_span |y₀| habs_Bc habs_pos
        obtain ⟨r₀, rfl⟩ := (mem_resRangeOfPowEmb_iff jR.toEmbedding).mp ha₀_B₀
        have hr₀_eq : jR.toEmbedding r₀ = realEmbed F N r₀ := hjR_eq r₀
        have hr₀_pos : 0 < r₀ := realEmbed_pos_iff.mp (hr₀_eq ▸ ha₀_pos)
        have hhi' : |y₀| ^ k / (realEmbed F N r₀ * powFun K w c) ≤ (n : N) :=
          hr₀_eq ▸ hhi
        let N₀ : ℕ := ⌊max ((w : ℝ) / (k : ℝ)) 0⌋₊ + 2
        refine ⟨N₀, ?_⟩
        let d : K := (k * N₀ : K) - w
        have hd_pos : (0 : ℝ) < (d : ℝ) := by
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
          have hfloor : max ((w : ℝ) / (k : ℝ)) 0 < (N₀ : ℝ) := by
            have h1 := Nat.lt_floor_add_one (max ((w : ℝ) / (k : ℝ)) 0)
            push_cast [N₀]; linarith
          have hwk : (w : ℝ) / (k : ℝ) < (N₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hfloor
          have hmul : (w : ℝ) < (k : ℝ) * (N₀ : ℝ) := by
            rwa [div_lt_iff₀ hk_pos, mul_comm] at hwk
          change (0 : ℝ) < ((k * N₀ : K) : ℝ) - (w : ℝ)
          push_cast; linarith
        let M_real : ℝ := ((n : ℝ) * r₀) ^ ((d : ℝ)⁻¹) + 1
        have hM_pos : 0 < M_real := by positivity
        have hM_lt_c : realEmbed F N M_real < c := hreal_lt_c M_real
        have hpow_d : realEmbed F N ((n : ℝ) * r₀) < powFun K d c := by
          have h1 : realEmbed F N (M_real ^ (d : ℝ)) < powFun K d c := by
            rw [← powFun_realEmbed d hM_pos]
            exact powFun_strictMono_of_pos hd_pos (realEmbed_pos_iff.mpr hM_pos) hM_lt_c
          have h2 : (n : ℝ) * r₀ < M_real ^ (d : ℝ) := by
            have hnr_pos : (0 : ℝ) < (n : ℝ) * r₀ := mul_pos (Nat.cast_pos.mpr hn) hr₀_pos
            have hlt : ((n : ℝ) * r₀) ^ ((d : ℝ)⁻¹) < M_real := by
              dsimp only [M_real]; linarith
            have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hnr_pos.le _) hlt hd_pos
            rwa [← Real.rpow_mul hnr_pos.le, inv_mul_cancel₀ hd_pos.ne', Real.rpow_one] at hpow
          exact (realEmbed_lt_iff.mpr h2).trans h1
        have hyk_le : |y₀| ^ k ≤ realEmbed F N ((n : ℝ) * r₀) * powFun K w c := by
          have hden_pos : 0 < realEmbed F N r₀ * powFun K w c :=
            mul_pos (realEmbed_pos_iff.mpr hr₀_pos) (powFun_pos_of_pos w hc_pos)
          have h1 := (div_le_iff₀ hden_pos).mp hhi'
          rw [map_mul, map_natCast]; linarith
        have hlt_pow : |y₀| ^ k < (c ^ N₀) ^ k := by
          have h2 : realEmbed F N ((n : ℝ) * r₀) * powFun K w c <
              powFun K d c * powFun K w c :=
            mul_lt_mul_of_pos_right hpow_d (powFun_pos_of_pos w hc_pos)
          have h3 : powFun K d c * powFun K w c = (c ^ N₀) ^ k := by
            rw [← powFun_add_exp d w hc_pos]
            have hdw : d + w = ((k * N₀ : ℕ) : K) := by
              dsimp only [d]; push_cast; ring
            rw [hdw, powFun_natCast_exp (K := K) (k * N₀) hc_pos, mul_comm, pow_mul]
          exact hyk_le.trans_lt (h3 ▸ h2)
        by_contra hnot
        push Not at hnot
        have hge : (c ^ N₀) ^ k ≤ |y₀| ^ k :=
          pow_le_pow_left₀ (pow_nonneg hc_pos.le N₀) hnot k
        exact not_lt_of_ge hge hlt_pow
    obtain ⟨N₀, hN₀⟩ := hex_N0
    refine ⟨N₀, ?_⟩
    by_contra hnot_ev
    rw [Filter.eventually_atTop] at hnot_ev
    push Not at hnot_ev
    let badF : L.Formula (Fin 1) :=
      reLt F (reConst F a) (Term.var 0) ⊓
        reExLast (φ ⊓ (reLt F (reNatPow F (Term.var 0) N₀) (Term.var 1) ⊔
          reLt F (reNatPow F (Term.var 0) N₀) (reMul F (reConst F (-1)) (Term.var 1))))
    have hbad_real : ∀ {P : Type} [Field P] [LinearOrder P] [IsStrictOrderedRing P]
        [L.Structure P] [CompatibleRealExpansion F P] [P ⊨ realExpansionTheory F] (x : P),
        badF.Realize ![x] ↔
          realEmbed F P a < x ∧ ∃ y : P, φ.Realize ![x, y] ∧ x ^ N₀ < |y| := by
      intro P _ _ _ _ _ _ x
      rw [Formula.realize_inf, realize_reLt, realize_reConst, Term.realize_var, realize_reExLast]
      refine and_congr Iff.rfl (exists_congr fun y ↦ ?_)
      have hxy : Fin.snoc ![x] y = ![x, y] := by funext i; fin_cases i <;> rfl
      rw [Formula.realize_inf, Formula.realize_sup, hxy, realize_reLt, realize_reLt,
        realize_reNatPow, realize_reMul, realize_reConst, Term.realize_var, Term.realize_var]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, map_one, neg_one_mul,
        lt_abs]
    let Sbad : Set ℝ := {t : ℝ | badF.Realize ![t]}
    have hSbad_fupi : Sbad.IsFiniteUnionOfPointsAndIntervals := by
      have hdef : (Set.univ : Set ℝ).Definable₁ L Sbad := by
        refine (Set.empty_definable_iff.mpr ⟨badF, ?_⟩).mono (Set.empty_subset _)
        ext v
        have hv : v = ![v 0] := by funext i; fin_cases i; rfl
        simp only [Set.mem_ofPred_eq, Sbad]
        conv_rhs => rw [hv]
      exact (isOMinimal_iff.mp hOmin) hdef
    have hSbad_unb : ∀ M : ℝ, ∃ t : ℝ, M < t ∧ t ∈ Sbad := fun M ↦ by
      obtain ⟨t, ht_ge, ht_bad⟩ := hnot_ev (max (M + 1) (a + 1))
      refine ⟨t, by linarith [le_max_left (M + 1) (a + 1)], ?_⟩
      refine (hbad_real t).mpr ⟨show realEmbed F ℝ a < t by
          change a < t; linarith [le_max_right (M + 1) (a + 1)],
        f t, (hφ_real t (f t)).mpr ⟨by linarith [le_max_right (M + 1) (a + 1)], rfl⟩, ht_bad⟩
    obtain ⟨M₀, hM₀_sub⟩ := exists_Ioi_subset_of_unbounded_above hSbad_fupi hSbad_unb
    let badRaySent : L.Sentence :=
      (reAllLast (reLt F (reConst F M₀) (Term.var 0) ⟹ badF)).relabel Fin.elim0
    have hray_real : ∀ {P : Type} [Field P] [LinearOrder P] [IsStrictOrderedRing P]
        [L.Structure P] [CompatibleRealExpansion F P] [P ⊨ realExpansionTheory F],
        (P ⊨ badRaySent) ↔ ∀ x : P, realEmbed F P M₀ < x → badF.Realize ![x] := by
      intro P _ _ _ _ _ _
      rw [realize_relabel_elim0, realize_reAllLast]
      refine forall_congr' fun x ↦ ?_
      have hx : Fin.snoc (Fin.elim0 : Fin 0 → P) x = ![x] := by funext i; fin_cases i; rfl
      rw [Formula.realize_imp, realize_reLt, realize_reConst, Term.realize_var, hx]
      rfl
    have hR_ray : ℝ ⊨ badRaySent := hray_real.mpr fun t ht ↦ hM₀_sub ht
    have hN_ray := (hray_real (P := N)).mp
      (realize_sentence_of_real badRaySent hR_ray) c (hreal_lt_c M₀)
    obtain ⟨_, y, hφ_y, hy_gt⟩ := (hbad_real c).mp hN_ray
    rw [huniq_y₀ y hφ_y] at hy_gt
    exact not_lt_of_gt hN₀ hy_gt
  · -- Exact exponent field `definableExponents = ↑K`
    apply Set.Subset.antisymm
    · intro r hr
      obtain ⟨a, φ, y₀, hφ_real, hy₀_Bc, hφ_y₀, huniq_y₀⟩ :=
        hev_extract (fun t ↦ t ^ r) hr
      -- Show `0 < y₀` in `N`
      let a' : ℝ := max a 0
      let posPsi : L.Formula (Fin 2) := reLt F (reConst F 0) (Term.var 1)
      let posSent : L.Sentence :=
        (reAllLast (reLt F (reConst F a') (Term.var 0) ⟹
          reAllLast (φ ⟹ posPsi))).relabel Fin.elim0
      have hR_pos : ℝ ⊨ posSent :=
        (realize_forall_gt_rel a' φ posPsi).mpr fun x hx y hy ↦ by
          have hxy := (hφ_real x y).mp hy
          simp only [posPsi, realize_reLt, realize_reConst, Term.realize_var, map_zero,
            Matrix.cons_val_one, Matrix.cons_val_zero, hxy.2]
          exact Real.rpow_pos_of_pos (lt_of_le_of_lt (le_max_right a 0) hx) r
      have hy₀_pos : 0 < y₀ := by
        have h := (realize_forall_gt_rel a' φ posPsi).mp
          (realize_sentence_of_real posSent hR_pos) c (hreal_lt_c a') y₀ hφ_y₀
        simpa only [posPsi, realize_reLt, realize_reConst, Term.realize_var, map_zero,
          Matrix.cons_val_one, Matrix.cons_val_zero] using h
      obtain ⟨a₀, ha₀_B₀, ha₀_pos, k, w, hk, n, hn, hlo, hhi⟩ :=
        hBc_span y₀ hy₀_Bc hy₀_pos
      obtain ⟨r₀, rfl⟩ := (mem_resRangeOfPowEmb_iff jR.toEmbedding).mp ha₀_B₀
      have hr₀_eq : jR.toEmbedding r₀ = realEmbed F N r₀ := hjR_eq r₀
      have hr₀_pos : 0 < r₀ := realEmbed_pos_iff.mp (hr₀_eq ▸ ha₀_pos)
      have hlo' : (n : N)⁻¹ ≤ y₀ ^ k / (realEmbed F N r₀ * powFun K w c) :=
        hr₀_eq ▸ hlo
      have hhi' : y₀ ^ k / (realEmbed F N r₀ * powFun K w c) ≤ (n : N) := hr₀_eq ▸ hhi
      have hden_pos : 0 < realEmbed F N r₀ * powFun K w c :=
        mul_pos (realEmbed_pos_iff.mpr hr₀_pos) (powFun_pos_of_pos w hc_pos)
      let e : K := w / (k : K)
      have he_eq : (e : ℝ) = r := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
        have he_real : (e : ℝ) = (w : ℝ) / (k : ℝ) := by
          simp [e]
        rcases lt_trichotomy (e : ℝ) r with hlt | heq | hgt
        · exfalso
          have hdiff : (0 : ℝ) < (k : ℝ) * r - (w : ℝ) := by
            rw [he_real, div_lt_iff₀ hk_pos] at hlt; linarith
          let B₁ : ℝ := ((n : ℝ) * r₀ + 1) ^ (((k : ℝ) * r - (w : ℝ))⁻¹) + 1
          let M₁ : ℝ := max (max a 1) B₁
          let gtPsi : L.Formula (Fin 2) :=
            reLt F (reMul F (reConst F ((n : ℝ) * r₀)) (powTerm K w (Term.var 0)))
              (reNatPow F (Term.var 1) k)
          let gtSent : L.Sentence :=
            (reAllLast (reLt F (reConst F M₁) (Term.var 0) ⟹
              reAllLast (φ ⟹ gtPsi))).relabel Fin.elim0
          have hR_gt : ℝ ⊨ gtSent :=
            (realize_forall_gt_rel M₁ φ gtPsi).mpr fun t ht y hy ↦ by
              change M₁ < t at ht
              have ht1 : (1 : ℝ) < t :=
                lt_of_le_of_lt ((le_max_right a 1).trans (le_max_left _ _)) ht
              have ht0 : (0 : ℝ) < t := by linarith
              have hy_eq : y = t ^ r := ((hφ_real t y).mp hy).2
              simp only [gtPsi, realize_reLt, realize_reMul, realize_reConst, realize_powTerm,
                realize_reNatPow, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
                hy_eq, powFun_real, ht0, ↓reduceIte]
              have ht_big : ((n : ℝ) * r₀ + 1) ^ (((k : ℝ) * r - (w : ℝ))⁻¹) < t :=
                lt_of_le_of_lt (by linarith [le_max_right (max a 1) B₁]) ht
              have hnr_pos : (0 : ℝ) < (n : ℝ) * r₀ := mul_pos (Nat.cast_pos.mpr hn) hr₀_pos
              have hpow_gt : (n : ℝ) * r₀ + 1 < t ^ ((k : ℝ) * r - (w : ℝ)) := by
                have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (by linarith) _) ht_big hdiff
                rwa [← Real.rpow_mul (by linarith), inv_mul_cancel₀ hdiff.ne',
                  Real.rpow_one] at h1
              have hmul := mul_lt_mul_of_pos_right (show (n : ℝ) * r₀ <
                t ^ ((k : ℝ) * r - (w : ℝ)) by linarith) (Real.rpow_pos_of_pos ht0 (w : ℝ))
              have hpow_eq : t ^ ((k : ℝ) * r - (w : ℝ)) * t ^ (w : ℝ) = (t ^ r) ^ k := by
                rw [← Real.rpow_add ht0, sub_add_cancel, mul_comm, Real.rpow_mul ht0.le,
                  Real.rpow_natCast]
              exact hpow_eq ▸ hmul
          have hN_gt : realEmbed F N ((n : ℝ) * r₀) * powFun K w c < y₀ ^ k := by
            have h := (realize_forall_gt_rel M₁ φ gtPsi).mp
              (realize_sentence_of_real gtSent hR_gt) c (hreal_lt_c M₁) y₀ hφ_y₀
            simpa only [gtPsi, realize_reLt, realize_reMul, realize_reConst, realize_powTerm,
              realize_reNatPow, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one] using h
          have hN_le : y₀ ^ k ≤ realEmbed F N ((n : ℝ) * r₀) * powFun K w c := by
            have h1 := (div_le_iff₀ hden_pos).mp hhi'
            rw [map_mul, map_natCast]; linarith
          exact not_lt_of_ge hN_le hN_gt
        · exact heq
        · exfalso
          have hdiff : (0 : ℝ) < (w : ℝ) - (k : ℝ) * r := by
            rw [he_real, lt_div_iff₀ hk_pos] at hgt; linarith
          let C : ℝ := ((n : ℝ) * r₀⁻¹) + 1
          let B₂ : ℝ := C ^ (((w : ℝ) - (k : ℝ) * r)⁻¹) + 1
          let M₂ : ℝ := max (max a 1) B₂
          let ltPsi : L.Formula (Fin 2) :=
            reLt F (reNatPow F (Term.var 1) k)
              (reMul F (reConst F ((n : ℝ)⁻¹ * r₀)) (powTerm K w (Term.var 0)))
          let ltSent : L.Sentence :=
            (reAllLast (reLt F (reConst F M₂) (Term.var 0) ⟹
              reAllLast (φ ⟹ ltPsi))).relabel Fin.elim0
          have hR_lt : ℝ ⊨ ltSent :=
            (realize_forall_gt_rel M₂ φ ltPsi).mpr fun t ht y hy ↦ by
              change M₂ < t at ht
              have ht1 : (1 : ℝ) < t :=
                lt_of_le_of_lt ((le_max_right a 1).trans (le_max_left _ _)) ht
              have ht0 : (0 : ℝ) < t := by linarith
              have hy_eq : y = t ^ r := ((hφ_real t y).mp hy).2
              simp only [ltPsi, realize_reLt, realize_reMul, realize_reConst, realize_powTerm,
                realize_reNatPow, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
                hy_eq, powFun_real, ht0, ↓reduceIte]
              have hC_pos : (0 : ℝ) < C := by
                have hpos : (0 : ℝ) < (n : ℝ) * r₀⁻¹ :=
                  mul_pos (Nat.cast_pos.mpr hn) (inv_pos.mpr hr₀_pos)
                dsimp only [C]; linarith
              have ht_big : C ^ (((w : ℝ) - (k : ℝ) * r)⁻¹) < t :=
                lt_of_le_of_lt (by linarith [le_max_right (max a 1) B₂]) ht
              have hpow_gt : C < t ^ ((w : ℝ) - (k : ℝ) * r) := by
                have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hC_pos.le _) ht_big hdiff
                rwa [← Real.rpow_mul hC_pos.le, inv_mul_cancel₀ hdiff.ne', Real.rpow_one] at h1
              have hcoef_pos : (0 : ℝ) < (n : ℝ)⁻¹ * r₀ :=
                mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn)) hr₀_pos
              have h1_lt : 1 < ((n : ℝ)⁻¹ * r₀) * t ^ ((w : ℝ) - (k : ℝ) * r) := by
                have hinv_C : ((n : ℝ)⁻¹ * r₀)⁻¹ < t ^ ((w : ℝ) - (k : ℝ) * r) := by
                  have hinv_eq : ((n : ℝ)⁻¹ * r₀)⁻¹ = (n : ℝ) * r₀⁻¹ := by
                    rw [mul_inv, inv_inv]
                  rw [hinv_eq]; dsimp only [C] at hpow_gt; linarith
                exact (inv_lt_iff_one_lt_mul₀' hcoef_pos).mp hinv_C
              have hmul := mul_lt_mul_of_pos_right h1_lt
                (Real.rpow_pos_of_pos ht0 ((k : ℝ) * r))
              have hpow_eq :
                  t ^ ((w : ℝ) - (k : ℝ) * r) * t ^ ((k : ℝ) * r) = t ^ (w : ℝ) := by
                rw [← Real.rpow_add ht0, sub_add_cancel]
              have hlhs : 1 * t ^ ((k : ℝ) * r) = (t ^ r) ^ k := by
                rw [one_mul, mul_comm, Real.rpow_mul ht0.le, Real.rpow_natCast]
              rw [hlhs, mul_assoc, hpow_eq] at hmul
              exact hmul
          have hN_lt : y₀ ^ k < realEmbed F N ((n : ℝ)⁻¹ * r₀) * powFun K w c := by
            have h := (realize_forall_gt_rel M₂ φ ltPsi).mp
              (realize_sentence_of_real ltSent hR_lt) c (hreal_lt_c M₂) y₀ hφ_y₀
            simpa only [ltPsi, realize_reLt, realize_reMul, realize_reConst, realize_powTerm,
              realize_reNatPow, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one] using h
          have hN_ge : realEmbed F N ((n : ℝ)⁻¹ * r₀) * powFun K w c ≤ y₀ ^ k := by
            have h1 := (le_div_iff₀ hden_pos).mp hlo'
            rw [map_mul, map_inv₀, map_natCast]; linarith
          exact not_lt_of_ge hN_ge hN_lt
      rw [← he_eq]
      exact e.property
    · exact (OMinimalStructure.isExpansion_powerFunctionFamily_iff_subset_definableExponents
        (D := toOMinimalStructureOfRealExpansion hOmin) K).mp
        (isExpansion_toOMinimalStructureOfRealExpansion hOmin)

/-- **Proof (under standard Lean axioms) of the Miller–Bianconi Pure Power-Field Theorem for
$\mathbb{R}^K$**. -/
theorem miller_powerField_oMinimal_proved (K : Subfield ℝ) :
    (∀ (n : ℕ) (S : Set (Fin n → ℝ)),
      IsExistentialDefinableIn (powerFunctionFamily K) S →
        IsExistentialDefinableIn (powerFunctionFamily K) Sᶜ) ∧
    (realExpansionTheory (powerFunctionFamily K)).IsModelComplete ∧
    ∃ hOmin : (realExpansion (powerFunctionFamily K)).IsOMinimal ℝ,
      (toOMinimalStructureOfRealExpansion hOmin).IsPolynomiallyBounded ∧
      (toOMinimalStructureOfRealExpansion hOmin).definableExponents = ↑K :=
  ⟨isExistentialDefinableIn_compl_powerFunctionFamily K,
    isModelComplete_powerFunctionFamily K,
    isOMinimal_powerFunctionFamily K,
    isPolynomiallyBounded_and_definableExponents_powerFunctionFamily K
      (isOMinimal_powerFunctionFamily K)⟩

end PolynomialBoundednessAndExponents

end Real
