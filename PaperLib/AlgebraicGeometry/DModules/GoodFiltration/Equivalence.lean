module

public import PaperLib.AlgebraicGeometry.DModules.GoodFiltration.Basic

/-!
# Stepwise Characterization, Bounded Equivalence, and Exactness of Good Filtrations

Building on `PaperLib.AlgebraicGeometry.DModules.GoodFiltration.Basic`, this module establishes
the main structural equivalences for good module filtrations `IsGoodModuleFiltration F Γ`:

- Homogeneous generation of finitely generated associated graded modules
  (`exists_homogeneous_generators_of_finite`) and the stepwise finite-generator equivalence
  (`isGoodModuleFiltration_iff_exists_generators`).
- Existence of good filtrations precisely on finitely generated `A`-modules via the standard
  generator filtration (`stdModuleFiltration`, `isGoodModuleFiltration_stdModuleFiltration`,
  `exists_isGoodModuleFiltration_iff_moduleFinite`).
- Bounded domination (`exists_le_shift_of_isGoodModuleFiltration`) and mutual bounded equivalence
  (`areBoundedlyEquivalent_of_isGoodModuleFiltration`) of any two good filtrations.
- Submodule/quotient permanence (`isGoodModuleFiltration_pullback_of_injective`,
  `isGoodModuleFiltration_pushforward_of_surjective`) and associated-graded exactness
  (`exact_mapAssociatedGradedModule_pullback_pushforward`), together with positive and negative
  filtration witnesses on `R[X]`.

## Main declarations

- `Algebra.Filtration.exists_homogeneous_generators_of_finite`,
  `Algebra.Filtration.isGoodModuleFiltration_iff_exists_generators`,
  `Algebra.Filtration.moduleFinite_of_isGoodModuleFiltration`,
  `Algebra.Filtration.stdModuleFiltration`,
  `Algebra.Filtration.isGoodModuleFiltration_stdModuleFiltration`,
  `Algebra.Filtration.exists_isGoodModuleFiltration_iff_moduleFinite`,
  `Algebra.Filtration.exists_le_shift_of_isGoodModuleFiltration`,
  `Algebra.Filtration.areBoundedlyEquivalent_of_isGoodModuleFiltration`,
  `Algebra.Filtration.isGoodModuleFiltration_pullback_of_injective`,
  `Algebra.Filtration.isGoodModuleFiltration_pushforward_of_surjective`,
  `Algebra.Filtration.exact_mapAssociatedGradedModule_pullback_pushforward`,
  `Algebra.Filtration.isGoodModuleFiltration_stdModuleFiltration_polynomial_one`,
  `Algebra.Filtration.not_isGoodModuleFiltration_const_top_polynomial`,
  `Algebra.Filtration.not_areBoundedlyEquivalent_std_const_top_polynomial`.
-/

public section

open scoped DirectSum Polynomial

namespace Algebra.Filtration

/-! ### Stepwise finite generation, bounded equivalence, and exactness of good filtrations -/
section GoodFiltrationEquivalence
variable {R A M N Q : Type*} [CommRing R] [Ring A] [_root_.Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
  [AddCommGroup Q] [Module R Q] [Module A Q] [IsScalarTower R A Q]

omit [IsScalarTower R A M] in
private lemma graded_smul_mem_eq {F : ℕ → Submodule R A} {Γ : ℕ → Submodule R M}
    [SetLike.GradedSMul F Γ] {p q n : ℕ} {a : A} {m : M}
    (ha : a ∈ F p) (hm : m ∈ Γ q) (hdeg : p + q = n) : a • m ∈ Γ n := by
  have hmem : a • m ∈ Γ (p + q) := SetLike.GradedSMul.smul_mem ha hm
  exact hdeg ▸ hmem

private lemma dfinsupp_sum_apply {G : ℕ → Type*} [∀ k, AddCommGroup (G k)]
    {ι : Type*} (s : Finset ι) (f : ι → ⨁ k, G k) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, (f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]

private lemma dfinsupp_eq_sum_of_support {G : ℕ → Type*} [∀ k, AddCommGroup (G k)]
    (s : Finset ℕ) (x : ⨁ k, G k) (f : ∀ k, G k → ⨁ n, G n)
    (hs : ∀ n, x n ≠ 0 → n ∈ s) (hf_same : ∀ n, (f n (x n)) n = x n)
    (hf_ne : ∀ b n, b ≠ n → (f b (x b)) n = 0) :
    ∑ k ∈ s, f k (x k) = x := by
  classical
  ext n; rw [dfinsupp_sum_apply]
  by_cases hn : n ∈ s
  · rw [Finset.sum_eq_single n (fun b _ hbn ↦ hf_ne b n hbn) (fun hnot ↦ absurd hn hnot),
      hf_same n]
  · rw [Finset.sum_eq_zero fun b hb ↦ hf_ne b n (fun h ↦ hn (h ▸ hb))]
    by_contra hne; exact hn (hs n (Ne.symm hne))

private lemma smul_moduleSymbol_apply_lt (F : ℕ → Submodule R A) (Γ : ℕ → Submodule R M)
    [IsRingFiltration F (prev F)] [IsModuleFiltration F (prev F) Γ (modulePrev Γ)]
    (s : AssociatedGraded F) {k n : ℕ} (hlt : n < k) (m : Γ k) :
    (s • moduleSymbol Γ k m) n = 0 := by
  induction s using DirectSum.induction_on with
  | zero => simp
  | add u v ih₁ ih₂ => rw [add_smul, DirectSum.add_apply, ih₁, ih₂, add_zero]
  | of j u =>
    obtain ⟨b, rfl⟩ := principalSymbol_surjective F j u
    rw [← DirectSum.lof_eq_of R, lof_principalSymbol, symbol_smul_moduleSymbol, moduleSymbol_def,
      LinearMap.comp_apply, DirectSum.lof_eq_of]
    exact DirectSum.of_eq_of_ne _ _ _ (by omega)

private lemma exists_smul_eq_deg (F : ℕ → Submodule R A) (Γ : ℕ → Submodule R M)
    [IsRingFiltration F (prev F)] [IsModuleFiltration F (prev F) Γ (modulePrev Γ)]
    (s : AssociatedGraded F) {k n : ℕ} (m : Γ k) :
    ∃ a : F (n - k),
      (s • moduleSymbol Γ k m) n =
        if hkn : k ≤ n then
          modulePrincipalSymbol Γ n
            ⟨a.val • m.val, graded_smul_mem_eq a.property m.property (Nat.sub_add_cancel hkn)⟩
        else 0 := by
  have haux : ∀ (p : ℕ) (a : F p) (ha : principalSymbol F p a = s p) (hp : p + k = n),
      (s • moduleSymbol Γ k m) n =
        modulePrincipalSymbol Γ n ⟨a.val • m.val, graded_smul_mem_eq a.property m.property hp⟩ := by
    rintro p a ha rfl; rw [smul_moduleSymbol_apply_add, ← ha, gradedModuleSMul_principalSymbol]
  obtain ⟨a, ha⟩ := principalSymbol_surjective F (n - k) (s (n - k))
  refine ⟨a, ?_⟩
  by_cases hkn : k ≤ n
  · rw [dite_eq_left_of_eq_true (eq_true hkn)]; exact haux (n - k) a ha (Nat.sub_add_cancel hkn)
  · rw [dite_eq_right_of_eq_false (eq_false hkn)]
    exact smul_moduleSymbol_apply_lt F Γ s (Nat.lt_of_not_ge hkn) m

/-- A finitely generated `AssociatedGraded F`-module `AssociatedGradedModule Γ` is generated over
`AssociatedGraded F` by finitely many homogeneous module symbols `moduleSymbol Γ (k i) (m i)`. -/
theorem exists_homogeneous_generators_of_finite (F : ℕ → Submodule R A)
    (Γ : ℕ → Submodule R M) [IsRingFiltration F (prev F)]
    [IsModuleFiltration F (prev F) Γ (modulePrev Γ)]
    [hfin : Module.Finite (AssociatedGraded F) (AssociatedGradedModule Γ)] :
    ∃ (r : ℕ) (k : Fin r → ℕ) (m : ∀ i : Fin r, Γ (k i)),
      Submodule.span (AssociatedGraded F)
        (Set.range fun i : Fin r ↦ moduleSymbol Γ (k i) (m i)) = ⊤ := by
  classical
  obtain ⟨S, hS⟩ := hfin.fg_top
  let T : Finset (Σ n : ℕ, GradedModulePiece Γ n) :=
    S.biUnion fun x ↦ (DFinsupp.support x).attach.image fun kn ↦ ⟨kn.val, x kn.val⟩
  have hS_le : (S : Set (AssociatedGradedModule Γ)) ⊆
      Submodule.span (AssociatedGraded F)
        (Set.range fun p : T ↦ DirectSum.lof R ℕ (GradedModulePiece Γ) p.val.1 p.val.2) := by
    intro x hx
    have hx_sum : x = ∑ k ∈ DFinsupp.support x,
        DirectSum.lof R ℕ (GradedModulePiece Γ) k (x k) := by
      simpa only [DirectSum.lof_eq_of R] using (DirectSum.sum_support_of x).symm
    rw [hx_sum, ← Finset.sum_attach (DFinsupp.support x)]
    exact sum_mem fun kn _ ↦ Submodule.subset_span ⟨⟨⟨kn.val, x kn.val⟩,
      Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨kn, Finset.mem_attach _ _, rfl⟩⟩⟩, rfl⟩
  let e : Fin T.card ≃ T := T.equivFin.symm
  let k : Fin T.card → ℕ := fun i ↦ (e i).val.1
  let m : ∀ i : Fin T.card, Γ (k i) := fun i ↦
    Classical.choose (modulePrincipalSymbol_surjective Γ (k i) (e i).val.2)
  have hm : ∀ i : Fin T.card,
      moduleSymbol Γ (k i) (m i) =
        DirectSum.lof R ℕ (GradedModulePiece Γ) (e i).val.1 (e i).val.2 := fun i ↦ by
    rw [← lof_modulePrincipalSymbol]
    exact congrArg (DirectSum.lof R ℕ (GradedModulePiece Γ) (k i))
      (Classical.choose_spec (modulePrincipalSymbol_surjective Γ (k i) (e i).val.2))
  refine ⟨T.card, k, m, top_unique ?_⟩
  rw [← hS, Submodule.span_le]
  refine hS_le.trans (Submodule.span_mono ?_)
  rintro _ ⟨p, rfl⟩
  refine ⟨e.symm p, ?_⟩
  change moduleSymbol Γ (k (e.symm p)) (m (e.symm p)) =
    DirectSum.lof R ℕ (GradedModulePiece Γ) p.val.1 p.val.2
  rw [hm (e.symm p), e.apply_symm_apply]

/-- **Stepwise finite-generator characterization of good filtrations**: for an exhaustive
`F`-module filtration `Γ` on `M`, `IsGoodModuleFiltration F Γ` holds if and only if there exist a
finite family of elements `m i ∈ Γ (k i)` (`i : Fin r`) such that
`Γ n = ⨆ (i : Fin r) (_ : k i ≤ n),
(F (n - k i)).map ((LinearMap.toSpanSingleton A M (m i).1).restrictScalars R)`
for every `n : ℕ`. -/
theorem isGoodModuleFiltration_iff_exists_generators (F : ℕ → Submodule R A)
    (Γ : ℕ → Submodule R M) [IsRingFiltration F (prev F)]
    [IsModuleFiltration F (prev F) Γ (modulePrev Γ)] [IsExhaustiveModule Γ] :
    IsGoodModuleFiltration F Γ ↔
      ∃ (r : ℕ) (k : Fin r → ℕ) (m : ∀ i : Fin r, Γ (k i)), ∀ n : ℕ,
        Γ n = ⨆ (i : Fin r) (_ : k i ≤ n),
          (F (n - k i)).map ((LinearMap.toSpanSingleton A M (m i).val).restrictScalars R) := by
  classical
  let stepSub : ∀ {r : ℕ} (k : Fin r → ℕ) (m : ∀ i : Fin r, Γ (k i)) (n : ℕ), Submodule R M :=
    fun {r} k m n ↦ ⨆ (i : Fin r) (_ : k i ≤ n),
      (F (n - k i)).map ((LinearMap.toSpanSingleton A M (m i).val).restrictScalars R)
  have hstep_le : ∀ {r : ℕ} (k : Fin r → ℕ) (m : ∀ i : Fin r, Γ (k i)) (n : ℕ),
      stepSub k m n ≤ Γ n := fun {r} k m n ↦
    iSup₂_le fun i hi ↦ Submodule.map_le_iff_le_comap.mpr fun a ha ↦
      graded_smul_mem_eq ha (m i).property (Nat.sub_add_cancel hi)
  have hstep_mono : ∀ {r : ℕ} (k : Fin r → ℕ) (m : ∀ i : Fin r, Γ (k i)) {n₁ n₂ : ℕ},
      n₁ ≤ n₂ → stepSub k m n₁ ≤ stepSub k m n₂ := fun {r} k m {n₁ n₂} hle ↦
    iSup₂_le fun i (hi : k i ≤ n₁) ↦ le_iSup₂_of_le i (le_trans hi hle) <|
      Submodule.map_mono (mono F (Nat.sub_le_sub_right hle (k i)))
  rw [isGoodModuleFiltration_iff]
  refine ⟨fun ⟨_, hfin⟩ ↦ ?_, fun ⟨r, k, m, hgen⟩ ↦ ⟨inferInstance, ?_⟩⟩
  · obtain ⟨r, k, m, hspan⟩ := exists_homogeneous_generators_of_finite F Γ
    refine ⟨r, k, m, fun n ↦ le_antisymm ?_ (hstep_le k m n)⟩
    have hsurj_step : ∀ (d : ℕ) (x : M) (hx : x ∈ Γ d),
        ∃ y ∈ stepSub k m d, ∃ hy : y ∈ Γ d,
          modulePrincipalSymbol Γ d ⟨y, hy⟩ = modulePrincipalSymbol Γ d ⟨x, hx⟩ := fun d x hx ↦ by
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (AssociatedGraded F)).mp
        (show moduleSymbol Γ d ⟨x, hx⟩ ∈ _ from hspan ▸ Submodule.mem_top)
      have hcd := congrArg (fun z : AssociatedGradedModule Γ ↦ z d) hc
      rw [dfinsupp_sum_apply, moduleSymbol_def, LinearMap.comp_apply, DirectSum.lof_eq_of,
        DirectSum.of_eq_same] at hcd
      choose a ha using fun i : Fin r ↦ exists_smul_eq_deg F Γ (c i) (m i) (n := d)
      let y : M := ∑ i : Fin r, if k i ≤ d then (a i).val • (m i).val else 0
      have hy_step : y ∈ stepSub k m d := sum_mem fun i _ ↦ by
        split_ifs with hki
        · exact (le_iSup₂ (f := fun j (_ : k j ≤ d) ↦
            (F (d - k j)).map ((LinearMap.toSpanSingleton A M (m j).val).restrictScalars R))
            i hki) ⟨(a i).val, (a i).property, rfl⟩
        · exact zero_mem _
      have hy_mem : y ∈ Γ d := hstep_le k m d hy_step
      refine ⟨y, hy_step, hy_mem, ?_⟩
      rw [← hcd]; symm
      have hsum : (⟨y, hy_mem⟩ : Γ d) = ∑ i : Fin r,
          if hki : k i ≤ d then
            ⟨(a i).val • (m i).val, graded_smul_mem_eq (a i).property (m i).property
                (Nat.sub_add_cancel hki)⟩
          else 0 := Subtype.ext <| by
        change y = ((Γ d).subtype) (∑ i : Fin r, _); rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> rfl
      rw [hsum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [ha i]; split_ifs <;> simp
    induction n with
    | zero =>
      intro x hx
      obtain ⟨y, hy_step, hy_mem, hsym_eq⟩ := hsurj_step 0 x hx
      have hdiff : y - x ∈ modulePrev Γ 0 := by
        rw [← modulePrincipalSymbol_eq_zero_iff Γ ⟨y - x, (Γ 0).sub_mem hy_mem hx⟩]
        change modulePrincipalSymbol Γ 0 (⟨y, hy_mem⟩ - ⟨x, hx⟩) = 0
        rw [map_sub, hsym_eq, sub_self]
      rw [modulePrev_zero, Submodule.mem_bot, sub_eq_zero] at hdiff
      exact hdiff ▸ hy_step
    | succ n ih =>
      intro x hx
      obtain ⟨y, hy_step, hy_mem, hsym_eq⟩ := hsurj_step (n + 1) x hx
      have hdiff : x - y ∈ modulePrev Γ (n + 1) := by
        rw [← modulePrincipalSymbol_eq_zero_iff Γ ⟨x - y, (Γ (n + 1)).sub_mem hx hy_mem⟩]
        change modulePrincipalSymbol Γ (n + 1) (⟨x, hx⟩ - ⟨y, hy_mem⟩) = 0
        rw [map_sub, hsym_eq, sub_self]
      rw [modulePrev_succ] at hdiff
      simpa only [sub_add_cancel] using
        (stepSub k m (n + 1)).add_mem (hstep_mono k m (Nat.le_succ n) (ih hdiff)) hy_step
  · let G : Finset (AssociatedGradedModule Γ) :=
      Finset.univ.image fun i : Fin r ↦ moduleSymbol Γ (k i) (m i)
    refine ⟨⟨G, top_unique ?_⟩⟩
    suffices h_all : ∀ z : AssociatedGradedModule Γ,
        z ∈ Submodule.span (AssociatedGraded F) (G : Set (AssociatedGradedModule Γ)) from
      fun z _ ↦ h_all z
    intro z
    induction z using DirectSum.induction_on with
    | zero => exact zero_mem _
    | add _ _ ih₁ ih₂ => exact add_mem ih₁ ih₂
    | of n v =>
      obtain ⟨x, rfl⟩ := modulePrincipalSymbol_surjective Γ n v
      rw [← DirectSum.lof_eq_of R, lof_modulePrincipalSymbol]
      let P : Submodule R M :=
        { carrier := {w : M | ∃ hw : w ∈ Γ n,
            moduleSymbol Γ n ⟨w, hw⟩ ∈ Submodule.span (AssociatedGraded F)
              (G : Set (AssociatedGradedModule Γ))}
          zero_mem' := ⟨zero_mem _, by
            change moduleSymbol Γ n 0 ∈ _; rw [map_zero]; exact zero_mem _⟩
          add_mem' := fun {w₁ w₂} ⟨hw₁, hm₁⟩ ⟨hw₂, hm₂⟩ ↦
            ⟨add_mem hw₁ hw₂, by
              change moduleSymbol Γ n (⟨w₁, hw₁⟩ + ⟨w₂, hw₂⟩) ∈ _
              rw [map_add]; exact add_mem hm₁ hm₂⟩
          smul_mem' := fun c {w} ⟨hw, hm⟩ ↦
            ⟨(Γ n).smul_mem c hw, by
              change moduleSymbol Γ n (c • ⟨w, hw⟩) ∈ _
              rw [map_smul, ← algebraMap_smul (AssociatedGraded F) c]
              exact Submodule.smul_mem _ _ hm⟩ }
      have hleP : stepSub k m n ≤ P :=
        iSup₂_le fun i hi ↦ Submodule.map_le_iff_le_comap.mpr fun a ha ↦ by
          change ∃ hw : a • (m i).val ∈ Γ n,
            moduleSymbol Γ n ⟨a • (m i).val, hw⟩ ∈
              Submodule.span (AssociatedGraded F) (G : Set (AssociatedGradedModule Γ))
          have hmem := graded_smul_mem_eq ha (m i).property (Nat.sub_add_cancel hi)
          refine ⟨hmem, ?_⟩
          have hsym : moduleSymbol Γ n ⟨a • (m i).val, hmem⟩ =
              symbol F (n - k i) ⟨a, ha⟩ • moduleSymbol Γ (k i) (m i) := by
            rw [symbol_smul_moduleSymbol]
            exact moduleSymbol_congr_deg (Nat.sub_add_cancel hi).symm _ _ rfl
          rw [hsym]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
            (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      exact (hleP ((le_of_eq (hgen n)) x.property)).2

/-- Any `A`-module `M` admitting a good `F`-module filtration is finitely generated over `A`. -/
theorem moduleFinite_of_isGoodModuleFiltration {F : ℕ → Submodule R A} {Γ : ℕ → Submodule R M}
    [IsRingFiltration F (prev F)] [IsModuleFiltration F (prev F) Γ (modulePrev Γ)]
    (hgood : IsGoodModuleFiltration F Γ) : Module.Finite A M := by
  classical
  have := ((isGoodModuleFiltration_iff F Γ).mp hgood).1
  obtain ⟨r, k, m, hgen⟩ := (isGoodModuleFiltration_iff_exists_generators F Γ).mp hgood
  let S : Finset M := Finset.univ.image fun i : Fin r ↦ (m i).val
  refine ⟨⟨S, top_unique fun x _ ↦ ?_⟩⟩
  obtain ⟨n, hn⟩ := exists_mem_module Γ x; rw [hgen n] at hn
  have hle : (⨆ (i : Fin r) (_ : k i ≤ n),
      (F (n - k i)).map ((LinearMap.toSpanSingleton A M (m i).val).restrictScalars R)) ≤
      (Submodule.span A (S : Set M)).restrictScalars R :=
    iSup₂_le fun i _ ↦ Submodule.map_le_iff_le_comap.mpr fun a _ ↦
      Submodule.smul_mem (Submodule.span A (S : Set M)) a (Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  exact hle hn

/-- Standard generator filtration `Γ^{\mathrm{std}}_n M = ∑_{m ∈ s} F_n A • m` associated to a
finite subset `s : Finset M`. -/
def stdModuleFiltration (F : ℕ → Submodule R A) (s : Finset M) : ℕ → Submodule R M :=
  fun n ↦ ⨆ m ∈ s, (F n).map ((LinearMap.toSpanSingleton A M m).restrictScalars R)

/-- Degree-`n` step of `stdModuleFiltration F s` as the supremum of `(F n) • m` over `m ∈ s`. -/
@[grind =]
theorem stdModuleFiltration_apply (F : ℕ → Submodule R A) (s : Finset M) (n : ℕ) :
    stdModuleFiltration F s n =
      ⨆ m ∈ s, (F n).map ((LinearMap.toSpanSingleton A M m).restrictScalars R) := by rfl

private lemma smul_mem_stdModuleFiltration (F : ℕ → Submodule R A) {s : Finset M} {n : ℕ}
    {a : A} {m : M} (ha : a ∈ F n) (hm : m ∈ s) : a • m ∈ stdModuleFiltration F s n :=
  (le_iSup₂ (f := fun x (_ : x ∈ s) ↦
    (F n).map ((LinearMap.toSpanSingleton A M x).restrictScalars R)) m hm) ⟨a, ha, rfl⟩

private lemma mem_zero_stdModuleFiltration (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)]
    {s : Finset M} {m : M} (hm : m ∈ s) : m ∈ stdModuleFiltration F s 0 := by
  simpa only [one_smul] using smul_mem_stdModuleFiltration F (SetLike.one_mem_graded F) hm

/-- `SetLike.GradedSMul` instance on `stdModuleFiltration F s`. -/
instance instGradedSMulStdModuleFiltration (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)]
    (s : Finset M) : SetLike.GradedSMul F (stdModuleFiltration F s) where
  smul_mem {p q a x} ha hx := by
    let P : Submodule R M := (stdModuleFiltration F s (p + q)).comap
      ((DistribSMul.toLinearMap R M a) : M →ₗ[R] M)
    have hle : stdModuleFiltration F s q ≤ P :=
      iSup₂_le fun m hm ↦ Submodule.map_le_iff_le_comap.mpr fun b hb ↦ by
        change a • (b • m) ∈ stdModuleFiltration F s (p + q); rw [← mul_smul]
        exact smul_mem_stdModuleFiltration F (SetLike.mul_mem_graded ha hb) hm
    exact hle hx

/-- `IsModuleFiltration` instance on `stdModuleFiltration F s`. -/
instance instIsModuleFiltrationStdModuleFiltration (F : ℕ → Submodule R A)
    [IsRingFiltration F (prev F)] (s : Finset M) :
    IsModuleFiltration F (prev F) (stdModuleFiltration F s)
      (modulePrev (stdModuleFiltration F s)) :=
  isModuleFiltration fun _ _ hmn ↦
    iSup₂_le fun m hm ↦ le_iSup₂_of_le m hm (Submodule.map_mono (mono F hmn))

/-- Each step of `stdModuleFiltration F s` equals `(F n) • (stdModuleFiltration F s 0)`. -/
theorem stdModuleFiltration_eq_smul_zero (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)]
    (s : Finset M) (n : ℕ) :
    stdModuleFiltration F s n =
      ⨆ x ∈ stdModuleFiltration F s 0,
        (F n).map ((LinearMap.toSpanSingleton A M x).restrictScalars R) :=
  le_antisymm
    (iSup₂_le fun m hm ↦ le_iSup₂_of_le m (mem_zero_stdModuleFiltration F hm) le_rfl)
    (iSup₂_le fun _ hx ↦ Submodule.map_le_iff_le_comap.mpr fun _ ha ↦
      graded_smul_mem_eq ha hx (Nat.add_zero n))

/-- When `F` is exhaustive and `s : Finset M` generates `M` over `A`, `stdModuleFiltration F s` is
exhaustive. -/
theorem isExhaustiveModule_stdModuleFiltration (F : ℕ → Submodule R A)
    [IsRingFiltration F (prev F)] [IsExhaustive F] {s : Finset M}
    (hs : Submodule.span A (s : Set M) = ⊤) :
    IsExhaustiveModule (stdModuleFiltration F s) := by
  rw [isExhaustiveModule_def]
  refine top_unique fun x _ ↦ ?_
  let U : Submodule A M :=
    { carrier := (⨆ k : ℕ, stdModuleFiltration F s k : Submodule R M)
      add_mem' := (⨆ k : ℕ, stdModuleFiltration F s k).add_mem
      zero_mem' := (⨆ k : ℕ, stdModuleFiltration F s k).zero_mem
      smul_mem' := fun a {y} hy ↦ by
        rw [SetLike.mem_coe,
          mem_iSup_module_iff_exists_mem (moduleMono (stdModuleFiltration F s))] at hy ⊢
        obtain ⟨p, hp⟩ := exists_mem F a; obtain ⟨q, hq⟩ := hy
        exact ⟨p + q, SetLike.GradedSMul.smul_mem hp hq⟩ }
  have hle : Submodule.span A (s : Set M) ≤ U := Submodule.span_le.mpr fun m hm ↦ by
    change m ∈ (⨆ k : ℕ, stdModuleFiltration F s k : Submodule R M)
    rw [mem_iSup_module_iff_exists_mem (moduleMono (stdModuleFiltration F s))]
    exact ⟨0, mem_zero_stdModuleFiltration F (Finset.mem_coe.mp hm)⟩
  exact hle (hs ▸ Submodule.mem_top)

/-- When `F` is exhaustive and `s : Finset M` generates `M` over `A`, `stdModuleFiltration F s` is a
good `F`-module filtration on `M`. -/
theorem isGoodModuleFiltration_stdModuleFiltration (F : ℕ → Submodule R A)
    [IsRingFiltration F (prev F)] [IsExhaustive F] {s : Finset M}
    (hs : Submodule.span A (s : Set M) = ⊤) :
    IsGoodModuleFiltration F (stdModuleFiltration F s) := by
  classical
  have : IsExhaustiveModule (stdModuleFiltration F s) :=
    isExhaustiveModule_stdModuleFiltration F hs
  rw [isGoodModuleFiltration_iff_exists_generators]
  let e : Fin s.card ≃ s := s.equivFin.symm
  refine ⟨s.card, fun _ ↦ 0,
    fun i ↦ ⟨(e i).val, mem_zero_stdModuleFiltration F (e i).property⟩, fun n ↦ ?_⟩
  simp only [Nat.zero_le, Nat.sub_zero, iSup_pos]
  refine le_antisymm (iSup₂_le fun m hm ↦ le_iSup_of_le (e.symm ⟨m, hm⟩) ?_)
    (iSup_le fun i ↦ le_iSup₂_of_le (e i).val (e i).property le_rfl)
  rw [congrArg Subtype.val (e.apply_symm_apply ⟨m, hm⟩)]

/-- Over an algebra with exhaustive filtration `F`, a left `A`-module `M` admits a good `F`-module
filtration if and only if `M` is finitely generated over `A`. -/
theorem exists_isGoodModuleFiltration_iff_moduleFinite (F : ℕ → Submodule R A)
    [IsRingFiltration F (prev F)] [IsExhaustive F] :
    (∃ (Γ : ℕ → Submodule R M) (_ : IsModuleFiltration F (prev F) Γ (modulePrev Γ)),
      IsGoodModuleFiltration F Γ) ↔ Module.Finite A M := by
  refine ⟨fun ⟨Γ, _, hgood⟩ ↦ moduleFinite_of_isGoodModuleFiltration hgood, fun hfin ↦ ?_⟩
  obtain ⟨s, hs⟩ := hfin.fg_top
  exact ⟨stdModuleFiltration F s, inferInstance, isGoodModuleFiltration_stdModuleFiltration F hs⟩

/-- **Domination of exhaustive filtrations by good filtrations**: if `Γ` is a good `F`-module
filtration on `M` and `Γ'` is any exhaustive `F`-module filtration on `M`, then
`IsModuleFiltrationDominated Γ Γ'`. -/
theorem exists_le_shift_of_isGoodModuleFiltration {F : ℕ → Submodule R A}
    {Γ Γ' : ℕ → Submodule R M} [IsRingFiltration F (prev F)]
    [IsModuleFiltration F (prev F) Γ (modulePrev Γ)]
    [IsModuleFiltration F (prev F) Γ' (modulePrev Γ')]
    (hgood : IsGoodModuleFiltration F Γ) [IsExhaustiveModule Γ'] :
    IsModuleFiltrationDominated Γ Γ' := by
  have := ((isGoodModuleFiltration_iff F Γ).mp hgood).1
  obtain ⟨r, k, m, hgen⟩ := (isGoodModuleFiltration_iff_exists_generators F Γ).mp hgood
  choose d_i hd_i using fun i : Fin r ↦ exists_mem_module Γ' (m i).val
  let d : ℕ := Finset.univ.sup d_i
  rw [isModuleFiltrationDominated_iff]
  refine ⟨d, fun n ↦ ?_⟩; rw [hgen n]
  refine iSup₂_le fun i hi ↦ Submodule.map_le_iff_le_comap.mpr fun a ha ↦ ?_
  have hmi : (m i).val ∈ Γ' (k i + d) :=
    moduleMono Γ' (le_trans (Finset.le_sup (Finset.mem_univ i)) (Nat.le_add_left d (k i))) (hd_i i)
  exact graded_smul_mem_eq ha hmi (by omega)

/-- **Bounded equivalence of good filtrations**: any two good `F`-module filtrations `Γ` and `Γ'` on
`M` are boundedly equivalent. -/
theorem areBoundedlyEquivalent_of_isGoodModuleFiltration {F : ℕ → Submodule R A}
    {Γ Γ' : ℕ → Submodule R M} [IsRingFiltration F (prev F)]
    [IsModuleFiltration F (prev F) Γ (modulePrev Γ)]
    [IsModuleFiltration F (prev F) Γ' (modulePrev Γ')]
    (hgood : IsGoodModuleFiltration F Γ) (hgood' : IsGoodModuleFiltration F Γ') :
    AreBoundedlyEquivalent Γ Γ' := by
  have := ((isGoodModuleFiltration_iff F Γ).mp hgood).1
  have := ((isGoodModuleFiltration_iff F Γ').mp hgood').1
  exact (areBoundedlyEquivalent_iff_dominated (moduleMono Γ) (moduleMono Γ')).mpr
    ⟨exists_le_shift_of_isGoodModuleFiltration hgood,
      exists_le_shift_of_isGoodModuleFiltration hgood'⟩

/-- For an injective `A`-linear map `ι : N →ₗ[A] M`, the induced graded homomorphism
`mapAssociatedGradedModule F (isFilteredLinearMap_pullback Γ ι)` is injective. -/
theorem injective_mapAssociatedGradedModule_pullback (F : ℕ → Submodule R A)
    (Γ : ℕ → Submodule R M) [IsRingFiltration F (prev F)]
    [IsModuleFiltration F (prev F) Γ (modulePrev Γ)] {ι : N →ₗ[A] M}
    (hι : Function.Injective ι) :
    Function.Injective (mapAssociatedGradedModule F (isFilteredLinearMap_pullback Γ ι)) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
  ext n; rw [DirectSum.zero_apply]
  obtain ⟨x, hx⟩ := modulePrincipalSymbol_surjective (pullbackModuleFiltration Γ ι) n (z n)
  rw [← hx, modulePrincipalSymbol_eq_zero_iff]
  have hzn : mapGradedModulePiece (isFilteredLinearMap_pullback Γ ι) n
      (modulePrincipalSymbol (pullbackModuleFiltration Γ ι) n x) = 0 := by
    rw [hx, ← mapAssociatedGradedModule_apply_deg F, hz, DirectSum.zero_apply]
  rw [mapGradedModulePiece_principalSymbol, modulePrincipalSymbol_eq_zero_iff] at hzn
  cases n with
  | zero => rw [modulePrev_zero, Submodule.mem_bot] at hzn ⊢; exact hι (hzn.trans (map_zero ι).symm)
  | succ n => simpa only [modulePrev_succ, mem_pullbackModuleFiltration_iff] using hzn

/-- Over a left Noetherian associated graded algebra `AssociatedGraded F`, pulling back a good
`F`-module filtration `Γ` along an injective `A`-linear map `ι : N →ₗ[A] M` yields a good
`F`-module filtration on `N`. -/
theorem isGoodModuleFiltration_pullback_of_injective {F : ℕ → Submodule R A}
    {Γ : ℕ → Submodule R M} [IsRingFiltration F (prev F)]
    [IsModuleFiltration F (prev F) Γ (modulePrev Γ)]
    [IsNoetherianRing (AssociatedGraded F)] (hgood : IsGoodModuleFiltration F Γ)
    {ι : N →ₗ[A] M} (hι : Function.Injective ι) :
    IsGoodModuleFiltration F (pullbackModuleFiltration Γ ι) := by
  obtain ⟨hex, hfin⟩ := (isGoodModuleFiltration_iff F Γ).mp hgood
  have _ : IsNoetherian (AssociatedGraded F) (AssociatedGradedModule Γ) :=
    isNoetherian_of_isNoetherianRing_of_finite (AssociatedGraded F) (AssociatedGradedModule Γ)
  exact (isGoodModuleFiltration_iff F (pullbackModuleFiltration Γ ι)).mpr
    ⟨inferInstance, Module.Finite.of_injective
      (mapAssociatedGradedModule F (isFilteredLinearMap_pullback Γ ι))
      (injective_mapAssociatedGradedModule_pullback F Γ hι)⟩

/-- For an `A`-submodule `N : Submodule A M`, the induced graded homomorphism from
`AssociatedGradedModule (subspaceFiltration Γ N)` to `AssociatedGradedModule Γ` is injective. -/
theorem injective_mapAssociatedGradedModule_subspace (F : ℕ → Submodule R A)
    (Γ : ℕ → Submodule R M) [IsRingFiltration F (prev F)]
    [IsModuleFiltration F (prev F) Γ (modulePrev Γ)] (N : Submodule A M) :
    Function.Injective (mapAssociatedGradedModule F (isFilteredLinearMap_pullback Γ N.subtype)) :=
  injective_mapAssociatedGradedModule_pullback F Γ N.subtype_injective

/-- Over a left Noetherian associated graded algebra `AssociatedGraded F`, the induced subspace
filtration `subspaceFiltration Γ N` on any `A`-submodule `N : Submodule A M` of a module with good
filtration `Γ` is good. -/
theorem isGoodModuleFiltration_subspace {F : ℕ → Submodule R A} {Γ : ℕ → Submodule R M}
    [IsRingFiltration F (prev F)] [IsModuleFiltration F (prev F) Γ (modulePrev Γ)]
    [IsNoetherianRing (AssociatedGraded F)] (hgood : IsGoodModuleFiltration F Γ)
    (N : Submodule A M) :
    IsGoodModuleFiltration F (subspaceFiltration Γ N) :=
  isGoodModuleFiltration_pullback_of_injective hgood N.subtype_injective

/-- For any `A`-linear map `π : M →ₗ[A] Q`, the induced graded homomorphism onto
`AssociatedGradedModule (pushforwardModuleFiltration Γ π)` is surjective. -/
theorem surjective_mapAssociatedGradedModule_pushforward (F : ℕ → Submodule R A)
    (Γ : ℕ → Submodule R M) [IsRingFiltration F (prev F)]
    [IsModuleFiltration F (prev F) Γ (modulePrev Γ)] (π : M →ₗ[A] Q) :
    Function.Surjective (mapAssociatedGradedModule F (isFilteredLinearMap_pushforward Γ π)) := by
  intro y
  induction y using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add u v ih₁ ih₂ =>
    rcases ih₁ with ⟨x₁, rfl⟩; rcases ih₂ with ⟨x₂, rfl⟩; exact ⟨x₁ + x₂, map_add _ x₁ x₂⟩
  | of n v =>
    obtain ⟨q, rfl⟩ := modulePrincipalSymbol_surjective (pushforwardModuleFiltration Γ π) n v
    obtain ⟨m, hm, hπm⟩ := (mem_pushforwardModuleFiltration_iff Γ π n q.val).mp q.property
    refine ⟨moduleSymbol Γ n ⟨m, hm⟩, ?_⟩
    rw [mapAssociatedGradedModule_moduleSymbol, ← DirectSum.lof_eq_of R, lof_modulePrincipalSymbol]
    exact congrArg (moduleSymbol (pushforwardModuleFiltration Γ π) n) (Subtype.ext hπm)

/-- For a surjective `A`-linear map `π : M →ₗ[A] Q` (without Noetherianity assumptions), pushing
forward a good `F`-module filtration `Γ` yields a good `F`-module filtration on `Q`. -/
theorem isGoodModuleFiltration_pushforward_of_surjective {F : ℕ → Submodule R A}
    {Γ : ℕ → Submodule R M} [IsRingFiltration F (prev F)]
    [IsModuleFiltration F (prev F) Γ (modulePrev Γ)] (hgood : IsGoodModuleFiltration F Γ)
    {π : M →ₗ[A] Q} (hπ : Function.Surjective π) :
    IsGoodModuleFiltration F (pushforwardModuleFiltration Γ π) := by
  obtain ⟨hex, hfin⟩ := (isGoodModuleFiltration_iff F Γ).mp hgood
  exact (isGoodModuleFiltration_iff F (pushforwardModuleFiltration Γ π)).mpr
    ⟨isExhaustiveModule_pushforward_of_surjective Γ hπ,
      Module.Finite.of_surjective
        (mapAssociatedGradedModule F (isFilteredLinearMap_pushforward Γ π))
        (surjective_mapAssociatedGradedModule_pushforward F Γ π)⟩

/-- Without Noetherianity assumptions, the quotient filtration `quotientFiltration Γ N` on `M ⧸ N`
induced by a good `F`-module filtration `Γ` is good. -/
theorem isGoodModuleFiltration_quotient {F : ℕ → Submodule R A} {Γ : ℕ → Submodule R M}
    [IsRingFiltration F (prev F)] [IsModuleFiltration F (prev F) Γ (modulePrev Γ)]
    (hgood : IsGoodModuleFiltration F Γ) (N : Submodule A M) :
    IsGoodModuleFiltration F (quotientFiltration Γ N) :=
  isGoodModuleFiltration_pushforward_of_surjective hgood (Submodule.Quotient.mk_surjective N)

/-- **Exactness on associated graded modules**: for any middle-exact sequence
`N →ₗ[A] M →ₗ[A] Q` equipped with `pullbackModuleFiltration Γ ι` and
`pushforwardModuleFiltration Γ π`, the induced sequence of `AssociatedGraded F`-modules is exact. -/
theorem exact_mapAssociatedGradedModule_pullback_pushforward (F : ℕ → Submodule R A)
    (Γ : ℕ → Submodule R M) [IsRingFiltration F (prev F)]
    [IsModuleFiltration F (prev F) Γ (modulePrev Γ)]
    {ι : N →ₗ[A] M} {π : M →ₗ[A] Q} (hexact : Function.Exact ι π) :
    Function.Exact
      (mapAssociatedGradedModule F (isFilteredLinearMap_pullback Γ ι))
      (mapAssociatedGradedModule F (isFilteredLinearMap_pushforward Γ π)) := by
  have hfι := isFilteredLinearMap_pullback Γ ι
  have hfπ := isFilteredLinearMap_pushforward Γ π
  intro y
  refine ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · have hdeg : ∀ k : ℕ, ∃ w : pullbackModuleFiltration Γ ι k,
        mapGradedModulePiece hfι k
          (modulePrincipalSymbol (pullbackModuleFiltration Γ ι) k w) = y k := fun k ↦ by
      obtain ⟨m, hm⟩ := modulePrincipalSymbol_surjective Γ k (y k)
      have hπ0 : mapGradedModulePiece hfπ k (modulePrincipalSymbol Γ k m) = 0 := by
        rw [hm, ← mapAssociatedGradedModule_apply_deg F hfπ, hy, DirectSum.zero_apply]
      rw [mapGradedModulePiece_principalSymbol, modulePrincipalSymbol_eq_zero_iff] at hπ0
      cases k with
      | zero =>
        rw [modulePrev_zero, Submodule.mem_bot] at hπ0
        obtain ⟨x, hx⟩ := (hexact m.val).mp hπ0
        refine ⟨⟨x, by rw [mem_pullbackModuleFiltration_iff, hx]; exact m.property⟩, ?_⟩
        rw [mapGradedModulePiece_principalSymbol, ← hm]
        exact congrArg (modulePrincipalSymbol Γ 0) (Subtype.ext hx)
      | succ k =>
        rw [modulePrev_succ, mem_pushforwardModuleFiltration_iff] at hπ0
        obtain ⟨m', hm', hπm'⟩ := hπ0
        obtain ⟨x, hx⟩ := (hexact (m.val - m')).mp (by rw [map_sub, hπm', sub_self])
        refine ⟨⟨x, by
          rw [mem_pullbackModuleFiltration_iff, hx]
          exact (Γ (k + 1)).sub_mem m.property (moduleMono Γ (Nat.le_succ k) hm')⟩, ?_⟩
        rw [mapGradedModulePiece_principalSymbol, ← hm, ← sub_eq_zero, ← map_sub,
          modulePrincipalSymbol_eq_zero_iff, modulePrev_succ]
        change ι x - m.val ∈ Γ k; rw [hx]
        simpa only [sub_sub_cancel_left] using (Γ k).neg_mem hm'
    classical
    choose w hw using hdeg
    refine ⟨∑ k ∈ DFinsupp.support y, moduleSymbol (pullbackModuleFiltration Γ ι) k (w k), ?_⟩
    rw [map_sum]
    exact dfinsupp_eq_sum_of_support (DFinsupp.support y) y
      (fun k _ ↦ mapAssociatedGradedModule F hfι
        (moduleSymbol (pullbackModuleFiltration Γ ι) k (w k)))
      (fun n hn ↦ (DFinsupp.mem_support_toFun y n).mpr hn)
      (fun n ↦ by
        rw [mapAssociatedGradedModule_moduleSymbol F hfι, moduleSymbol_def, LinearMap.comp_apply,
          DirectSum.lof_eq_of, DirectSum.of_eq_same, ← mapGradedModulePiece_principalSymbol hfι,
          hw n])
      (fun b n hbn ↦ by
        rw [mapAssociatedGradedModule_moduleSymbol F hfι, moduleSymbol_def, LinearMap.comp_apply,
          DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hbn.symm])
  · rw [← hx, ← LinearMap.comp_apply, ← mapAssociatedGradedModule_comp F hfπ hfι]
    ext k; rw [mapAssociatedGradedModule_apply_deg, DirectSum.zero_apply]
    obtain ⟨w, hw⟩ := modulePrincipalSymbol_surjective (pullbackModuleFiltration Γ ι) k (x k)
    rw [← hw, mapGradedModulePiece_principalSymbol, modulePrincipalSymbol_eq_zero_iff]
    change π (ι w.val) ∈ modulePrev (pushforwardModuleFiltration Γ π) k
    rw [hexact.apply_apply_eq_zero]; exact zero_mem _
end GoodFiltrationEquivalence

/-! ### Non-vacuity and separation witnesses on `R[X]` -/
section PolynomialWitnesses
variable (R : Type*) [CommRing R]

/-- On `M = A = R[X]` with `F = polyDegreeFiltration R`, the standard generator filtration
`stdModuleFiltration (polyDegreeFiltration R) {1}` is a good filtration. -/
theorem isGoodModuleFiltration_stdModuleFiltration_polynomial_one :
    IsGoodModuleFiltration (polyDegreeFiltration R)
      (stdModuleFiltration (polyDegreeFiltration R) ({1} : Finset R[X])) :=
  isGoodModuleFiltration_stdModuleFiltration (polyDegreeFiltration R) <| by
    rw [Finset.coe_singleton, Submodule.span_singleton_eq_top_iff]
    exact fun v ↦ ⟨v, mul_one v⟩

/-- Over any nontrivial commutative ring `R`, the constant full filtration `fun _ : ℕ ↦ ⊤` on
`M = A = R[X]` is an exhaustive `polyDegreeFiltration R`-module filtration on a finitely generated
`R[X]`-module that is **not** a good filtration. -/
theorem not_isGoodModuleFiltration_const_top_polynomial [Nontrivial R] :
    ∃ (hmod : IsModuleFiltration (polyDegreeFiltration R) (prev (polyDegreeFiltration R))
        (fun _ : ℕ ↦ (⊤ : Submodule R R[X]))
        (modulePrev (fun _ : ℕ ↦ (⊤ : Submodule R R[X])))),
      IsExhaustiveModule (fun _ : ℕ ↦ (⊤ : Submodule R R[X])) ∧
      ¬ @IsGoodModuleFiltration R R[X] R[X] _ _ _ _ _ _ _
          (polyDegreeFiltration R) (fun _ : ℕ ↦ (⊤ : Submodule R R[X])) _ hmod := by
  let Γtop : ℕ → Submodule R R[X] := fun _ ↦ ⊤
  let _ : SetLike.GradedSMul (polyDegreeFiltration R) Γtop := ⟨fun _ _ _ _ _ _ ↦ Submodule.mem_top⟩
  have hmod : IsModuleFiltration (polyDegreeFiltration R) (prev (polyDegreeFiltration R))
      Γtop (modulePrev Γtop) := isModuleFiltration fun _ _ _ ↦ le_rfl
  have hex : IsExhaustiveModule Γtop :=
    (isExhaustiveModule_iff_forall_exists_mem (Γ := Γtop) fun _ _ _ ↦ le_rfl).mpr
      fun _ ↦ ⟨0, Submodule.mem_top⟩
  refine ⟨hmod, hex, fun hgood ↦ Polynomial.not_finite (R := R) ?_⟩
  obtain ⟨r, k, m, hgen⟩ :=
    (@isGoodModuleFiltration_iff_exists_generators R R[X] R[X] _ _ _ _ _ _ _
      (polyDegreeFiltration R) Γtop _ hmod hex).mp hgood
  classical
  let S : Finset R[X] := Finset.univ.image fun i : Fin r ↦ (m i).val
  refine ⟨⟨S, top_unique fun p _ ↦ ?_⟩⟩
  have hp0 : p ∈ Γtop 0 := Submodule.mem_top; rw [hgen 0] at hp0
  exact (iSup₂_le (α := Submodule R R[X]) fun i _ ↦
    Submodule.map_le_iff_le_comap.mpr fun a ha ↦ by
      have ha0 : a.degree ≤ (0 : ℕ) := (mem_polyDegreeFiltration_iff R).mp (by simpa using ha)
      rw [Nat.cast_zero] at ha0; change a * (m i).val ∈ Submodule.span R (S : Set R[X])
      rw [Polynomial.eq_C_of_degree_le_zero ha0, Polynomial.C_mul']
      exact Submodule.smul_mem _ (a.coeff 0) (Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _ (Finset.mem_univ i))))) hp0

/-- Over any nontrivial commutative ring `R`, the standard generator filtration
`stdModuleFiltration (polyDegreeFiltration R) {1}` on `R[X]` is not boundedly equivalent to the
constant full filtration `fun _ : ℕ ↦ ⊤`. -/
theorem not_areBoundedlyEquivalent_std_const_top_polynomial [Nontrivial R] :
    ¬ AreBoundedlyEquivalent
      (stdModuleFiltration (polyDegreeFiltration R) ({1} : Finset R[X]))
      (fun _ : ℕ ↦ (⊤ : Submodule R R[X])) := by
  intro heq
  obtain ⟨d, hd⟩ := (areBoundedlyEquivalent_iff _ _).mp heq
  have hle : stdModuleFiltration (polyDegreeFiltration R) ({1} : Finset R[X]) d ≤
      polyDegreeFiltration R d := by
    rw [stdModuleFiltration_apply]
    refine iSup₂_le fun m hm ↦ ?_
    rw [Finset.mem_singleton.mp hm]
    exact Submodule.map_le_iff_le_comap.mpr fun p hp ↦ by simpa [mul_one] using hp
  have hmem : (Polynomial.X : R[X]) ^ (d + 1) ∈ polyDegreeFiltration R d :=
    hle ((Nat.zero_add d ▸ (hd 0).2) Submodule.mem_top)
  have hdeg : ((Polynomial.X : R[X]) ^ (d + 1)).degree ≤ (d : ℕ) :=
    (mem_polyDegreeFiltration_iff R).mp hmem
  rw [Polynomial.degree_X_pow (d + 1)] at hdeg
  exact Nat.not_succ_le_self d (WithBot.coe_le_coe.mp hdeg)
end PolynomialWitnesses

end Algebra.Filtration
