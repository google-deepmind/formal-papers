module

public import PaperLib.GroupTheory.GroupCohomology.BaerSum
public import PaperLib.GroupTheory.GroupCohomology.ComplementConjugacy

/-!
# Derivation–Complement Correspondence for Split Extensions and Semidirect Products

Establishes the correspondence between homomorphic splittings, subgroup complements of the normal
kernel, and multiplicative $1$-cocycles (derivations) for split group extensions and semidirect
products:

1. **Splittings and Kernel Complements (`GroupExtension`)**: without kernel commutativity,
   `GroupExtension.splittingEquivIsComplement'` identifies `S.Splitting` with
   `{K : Subgroup E // S.inl.range.IsComplement' K}` and induces
   `GroupExtension.complementConjClassesEquivConjClasses` onto `S.ConjClasses`.
2. **Derivations and Complements (`GroupExtension.Splitting`)**: for abelian-kernel split
   extensions inducing the `G`-action (`InducesAction S`), `derivationComplement` and
   `derivationComplementEquiv` classify complements via `{d : G → M // IsMulCocycle₁ d}`, bridge to
   `crossedProjection`, characterize conjugacy via `IsMulCoboundary₁ (d₂ / d₁)`, and yield
   `complementConjClassesEquivH1` onto $H^1(G, M)$.
3. **Semidirect Product Specializations (`SemidirectProduct`)**: specializes to
   `SemidirectProduct.twistedGraph` for arbitrary `φ : G →* MulAut N` and to
   `SemidirectProduct.derivationComplement` for `M ⋊[MulDistribMulAction.toMulAut G M] G`.
4. **Non-Vacuity and Sharpness**: exhibits `D₄ = ℤ/4ℤ ⋊ ℤ/2ℤ` with coboundary and non-coboundary
   derivation complements, and shows via `TauCeti.zmodFourExtension` that derivations exist while
   `inl.range` has no complement.

## Main declarations

* `GroupExtension.bijective_rightHom_comp_of_isComplement'`,
  `GroupExtension.rightHomEquivOfIsComplement'`, `GroupExtension.splittingOfIsComplement'`,
  `GroupExtension.splittingEquivIsComplement'`,
  `GroupExtension.exists_isComplement'_iff_nonempty_splitting`,
  `GroupExtension.isConj_iff_exists_mem_conjAct_smul_eq`,
  `GroupExtension.isConj_iff_exists_conjAct_smul_eq`,
  `GroupExtension.complementConjClassesEquivConjClasses`.
* `GroupExtension.Splitting.derivationComplement`,
  `GroupExtension.Splitting.derivationComplementEquiv`,
  `GroupExtension.Splitting.isComplement'_iff_exists_derivationComplement`,
  `GroupExtension.Splitting.existsUnique_isMulCocycle₁_derivationComplement_eq`,
  `GroupExtension.Splitting.coe_crossedProjection_derivationComplement_splitting`,
  `GroupExtension.Splitting.conjAct_inl_smul_derivationComplement_eq_iff`,
  `GroupExtension.Splitting.exists_conjAct_inl_smul_derivationComplement_eq_iff`,
  `GroupExtension.Splitting.exists_conjAct_smul_derivationComplement_eq_iff`,
  `GroupExtension.Splitting.complementConjClassesEquivH1`,
  `GroupExtension.Splitting.subsingleton_complementConjClasses_iff`.
* `SemidirectProduct.twistedGraph`, `SemidirectProduct.isComplement'_inl_range_twistedGraph`,
  `SemidirectProduct.twistedGraphEquivIsComplement'`,
  `SemidirectProduct.isComplement'_inl_range_iff_exists_twistedGraph`,
  `SemidirectProduct.existsUnique_twistedGraph_eq`,
  `SemidirectProduct.conjAct_inl_smul_twistedGraph_eq_iff`,
  `SemidirectProduct.conjAct_inl_smul_twistedGraph_eq_iff_comm`,
  `SemidirectProduct.exists_conjAct_smul_twistedGraph_eq_iff`.
* `SemidirectProduct.derivationComplement`, `SemidirectProduct.derivationComplementEquiv`,
  `SemidirectProduct.isComplement'_inl_range_iff_exists_derivationComplement`,
  `SemidirectProduct.existsUnique_isMulCocycle₁_derivationComplement_eq`,
  `SemidirectProduct.conjAct_inl_smul_derivationComplement_eq_iff`,
  `SemidirectProduct.exists_conjAct_inl_smul_derivationComplement_eq_iff`,
  `SemidirectProduct.exists_conjAct_smul_derivationComplement_eq_iff`,
  `SemidirectProduct.complementConjClassesEquivH1`,
  `SemidirectProduct.subsingleton_complementConjClasses_iff`.
* `SemidirectProduct.exists_nonabelian_derivationComplements`,
  `GroupExtension.isEmpty_complement_zmodFourExtension`,
  `GroupExtension.zmodFourExtension_has_derivation_no_complement`.

## References

* Valeriy Bardakov, Mahender Singh, *Quandle cohomology, extensions and automorphisms*,
  arXiv:2005.08564 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise IsMulCommutative
open groupCohomology

/-! ### 1. Splitting–Complement Correspondence for Arbitrary Extensions -/

namespace GroupExtension

section ComplementEquiv

universe u v w
variable {N : Type u} {E : Type v} {G : Type w} [Group N] [Group E] [Group G]
  {S : GroupExtension N E G}

/-- Restricting `S.rightHom` along `K.subtype` for a complement `K` of `S.inl.range` gives a
bijective homomorphism `K →* G`. -/
theorem bijective_rightHom_comp_of_isComplement' {K : Subgroup E}
    (hK : S.inl.range.IsComplement' K) : Function.Bijective (S.rightHom.comp K.subtype) := by
  refine ⟨(injective_iff_map_eq_one _).mpr fun ⟨k, hkK⟩ hk ↦ Subtype.ext ?_, fun g ↦ ?_⟩
  · have hker : k ∈ S.rightHom.ker := hk; rw [← S.range_inl_eq_ker_rightHom] at hker
    exact Subgroup.mem_bot.mp ((disjoint_iff.mp hK.disjoint) ▸ Subgroup.mem_inf.mpr ⟨hker, hkK⟩)
  · obtain ⟨e, he⟩ := S.rightHom_surjective g; refine ⟨(hK.equiv e).2, ?_⟩
    obtain ⟨m, hm⟩ := (hK.equiv e).1.property
    have h1 : S.rightHom ((hK.equiv e).1 : E) = 1 := by rw [← hm, S.rightHom_inl]
    have h2 := congrArg S.rightHom (hK.equiv_fst_mul_equiv_snd e)
    rw [map_mul, h1, one_mul, he] at h2; exact h2

/-- Group isomorphism `K ≃* G` induced by `S.rightHom` for a complement `K` of `S.inl.range`. -/
noncomputable def rightHomEquivOfIsComplement' {K : Subgroup E}
    (hK : S.inl.range.IsComplement' K) : K ≃* G :=
  MulEquiv.ofBijective (S.rightHom.comp K.subtype) (bijective_rightHom_comp_of_isComplement' hK)

theorem rightHomEquivOfIsComplement'_def {K : Subgroup E} (hK : S.inl.range.IsComplement' K) :
    rightHomEquivOfIsComplement' hK = MulEquiv.ofBijective (S.rightHom.comp K.subtype)
      (bijective_rightHom_comp_of_isComplement' hK) := (rfl)

@[simp, grind =] theorem rightHomEquivOfIsComplement'_apply {K : Subgroup E}
    (hK : S.inl.range.IsComplement' K) (k : K) :
    rightHomEquivOfIsComplement' hK k = S.rightHom (k : E) := (rfl)

/-- Homomorphic splitting of `S` associated to a complement `K` of `S.inl.range` in `E`. -/
noncomputable def splittingOfIsComplement' {K : Subgroup E} (hK : S.inl.range.IsComplement' K) :
    S.Splitting where
  toMonoidHom := K.subtype.comp (rightHomEquivOfIsComplement' hK).symm.toMonoidHom
  rightInverse_rightHom g := (rightHomEquivOfIsComplement' hK).apply_symm_apply g

theorem splittingOfIsComplement'_def {K : Subgroup E} (hK : S.inl.range.IsComplement' K) :
    (S.splittingOfIsComplement' hK).toMonoidHom =
      K.subtype.comp (rightHomEquivOfIsComplement' hK).symm.toMonoidHom := (rfl)

@[simp] theorem splittingOfIsComplement'_range {K : Subgroup E}
    (hK : S.inl.range.IsComplement' K) : (S.splittingOfIsComplement' hK).toMonoidHom.range = K := by
  rw [splittingOfIsComplement'_def, MonoidHom.range_comp]; simp [← MonoidHom.range_eq_map]

@[simp] theorem splittingOfIsComplement'_rightHom {K : Subgroup E}
    (hK : S.inl.range.IsComplement' K) (k : K) :
    S.splittingOfIsComplement' hK (S.rightHom (k : E)) = k := by
  change ((rightHomEquivOfIsComplement' hK).symm (rightHomEquivOfIsComplement' hK k) : E) = k
  rw [MulEquiv.symm_apply_apply]

@[simp] theorem splittingOfIsComplement'_range_self (s : S.Splitting) :
    S.splittingOfIsComplement' s.isComplement'_range = s :=
  Splitting.eq_of_range_eq _ _ (splittingOfIsComplement'_range s.isComplement'_range)

variable (S) in
/-- Canonical bijection between homomorphic splittings of `S` and subgroup complements of
`S.inl.range` in `E`, with no commutativity assumptions on `N`. -/
noncomputable def splittingEquivIsComplement' :
    S.Splitting ≃ {K : Subgroup E // S.inl.range.IsComplement' K} where
  toFun s := ⟨s.toMonoidHom.range, s.isComplement'_range⟩
  invFun K := S.splittingOfIsComplement' K.property
  left_inv s := S.splittingOfIsComplement'_range_self s
  right_inv K := Subtype.ext (S.splittingOfIsComplement'_range K.property)

theorem splittingEquivIsComplement'_def (s : S.Splitting) :
    S.splittingEquivIsComplement' s = ⟨s.toMonoidHom.range, s.isComplement'_range⟩ := (rfl)

@[simp, grind =] theorem splittingEquivIsComplement'_apply_coe (s : S.Splitting) :
    (S.splittingEquivIsComplement' s : Subgroup E) = s.toMonoidHom.range := (rfl)

@[simp, grind =] theorem splittingEquivIsComplement'_symm_apply
    (K : {K : Subgroup E // S.inl.range.IsComplement' K}) :
    S.splittingEquivIsComplement'.symm K = S.splittingOfIsComplement' K.property := (rfl)

/-- The kernel image `S.inl.range` admits a subgroup complement in `E` iff `S` splits. -/
theorem exists_isComplement'_iff_nonempty_splitting :
    (∃ K : Subgroup E, S.inl.range.IsComplement' K) ↔ Nonempty S.Splitting := by
  rw [← nonempty_subtype]; exact S.splittingEquivIsComplement'.nonempty_congr.symm

/-- Two splittings of `S` satisfy `S.IsConj s₁ s₂` iff their ranges are
`S.inl.range`-conjugate complements in `E`. -/
theorem isConj_iff_exists_mem_conjAct_smul_eq (s₁ s₂ : S.Splitting) :
    S.IsConj s₁ s₂ ↔
      ∃ x ∈ S.inl.range, ConjAct.toConjAct x • s₂.toMonoidHom.range = s₁.toMonoidHom.range := by
  constructor
  · rintro ⟨n, hn⟩; refine ⟨S.inl n, ⟨n, rfl⟩, ?_⟩; ext e
    rw [Subgroup.mem_conjAct_smul_iff]; simp only [MonoidHom.mem_range, Splitting.toMonoidHom_apply]
    have hsn (g : G) : s₁ g = S.inl n * s₂ g * (S.inl n)⁻¹ := congrFun hn g
    refine ⟨fun ⟨g, hg⟩ ↦ ⟨g, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨g, ?_⟩⟩
    · rw [hsn g, hg]; group
    · rw [← hg, hsn g]; group
  · rintro ⟨_, ⟨n, rfl⟩, hconj⟩; refine ⟨n, funext fun g ↦ ?_⟩
    have hmem : S.inl n * s₂ g * (S.inl n)⁻¹ ∈ s₁.toMonoidHom.range := by
      rw [← hconj, Subgroup.mem_conjAct_smul_iff]
      rw [show (S.inl n)⁻¹ * (S.inl n * s₂ g * (S.inl n)⁻¹) * S.inl n = s₂ g by group]
      exact ⟨g, rfl⟩
    obtain ⟨g', hg'⟩ := hmem; have hgg' : g' = g := by simpa using congrArg S.rightHom hg'
    have hres : s₁ g = S.inl n * s₂ g * (S.inl n)⁻¹ := by simpa [hgg'] using hg'
    exact hres

/-- Two splittings of `S` satisfy `S.IsConj s₁ s₂` iff their ranges are `E`-conjugate. -/
theorem isConj_iff_exists_conjAct_smul_eq (s₁ s₂ : S.Splitting) :
    S.IsConj s₁ s₂ ↔
      ∃ e : E, ConjAct.toConjAct e • s₂.toMonoidHom.range = s₁.toMonoidHom.range := by
  rw [isConj_iff_exists_mem_conjAct_smul_eq, s₂.isComplement'_range.exists_conjAct_smul_eq_iff]

private lemma quotientExtension_isConj_iff_isConj
    (t₁ t₂ : S.inl.range.quotientExtension.Splitting) :
    S.inl.range.quotientExtension.IsConj t₁ t₂ ↔
      S.IsConj (S.splittingEquivIsComplement'.symm (S.inl.range.quotientSplittingEquiv t₁))
        (S.splittingEquivIsComplement'.symm (S.inl.range.quotientSplittingEquiv t₂)) := by
  rw [Subgroup.quotientExtension_isConj_iff_exists_mem_conjAct_smul_eq,
    isConj_iff_exists_mem_conjAct_smul_eq]
  simp [splittingEquivIsComplement'_symm_apply, splittingOfIsComplement'_range]

private noncomputable def quotientConjClassesEquivConjClasses (S : GroupExtension N E G) :
    S.inl.range.quotientExtension.ConjClasses ≃ S.ConjClasses :=
  Equiv.ofBijective
    (Quotient.lift (fun t ↦ (Quotient.mk (IsConj.setoid S)
      (S.splittingEquivIsComplement'.symm (S.inl.range.quotientSplittingEquiv t)) : S.ConjClasses))
      fun t₁ t₂ h ↦ Quotient.sound ((quotientExtension_isConj_iff_isConj t₁ t₂).mp h))
    ⟨fun x y ↦ Quotient.inductionOn₂ x y fun t₁ t₂ h ↦
      Quotient.sound ((quotientExtension_isConj_iff_isConj t₁ t₂).mpr (Quotient.exact h)),
     fun q ↦ Quotient.inductionOn q fun s ↦
      ⟨Quotient.mk _ (S.inl.range.quotientSplittingEquiv.symm (S.splittingEquivIsComplement' s)), by
        change (Quotient.mk (IsConj.setoid S) (S.splittingEquivIsComplement'.symm
          (S.inl.range.quotientSplittingEquiv
            (S.inl.range.quotientSplittingEquiv.symm (S.splittingEquivIsComplement' s)))) :
          S.ConjClasses) = Quotient.mk _ s
        rw [S.inl.range.quotientSplittingEquiv.apply_symm_apply,
          S.splittingEquivIsComplement'.symm_apply_apply]⟩⟩

variable (S) in
/-- Canonical bijection between `S.inl.range`-conjugacy classes of complements of `S.inl.range`
and `N`-conjugacy classes of splittings `S.ConjClasses`. -/
noncomputable def complementConjClassesEquivConjClasses :
    S.inl.range.ComplementConjClasses ≃ S.ConjClasses :=
  S.inl.range.complementConjClassesEquivQuotientConjClasses.trans
    (quotientConjClassesEquivConjClasses S)

@[simp] theorem complementConjClassesEquivConjClasses_mk
    (K : {K : Subgroup E // S.inl.range.IsComplement' K}) :
    S.complementConjClassesEquivConjClasses (Quotient.mk _ K) =
      Quotient.mk _ (S.splittingEquivIsComplement'.symm K) := by
  change quotientConjClassesEquivConjClasses S
    (S.inl.range.complementConjClassesEquivQuotientConjClasses (Quotient.mk _ K)) = _
  rw [Subgroup.complementConjClassesEquivQuotientConjClasses_mk]
  change (Quotient.mk (IsConj.setoid S) (S.splittingEquivIsComplement'.symm
    (S.inl.range.quotientSplittingEquiv (S.inl.range.quotientSplittingEquiv.symm K))) :
    S.ConjClasses) = _
  rw [S.inl.range.quotientSplittingEquiv.apply_symm_apply]

@[simp] theorem complementConjClassesEquivConjClasses_symm_mk (s : S.Splitting) :
    S.complementConjClassesEquivConjClasses.symm (Quotient.mk _ s) =
      Quotient.mk _ (S.splittingEquivIsComplement' s) := by
  apply S.complementConjClassesEquivConjClasses.injective
  have h1 := S.complementConjClassesEquivConjClasses.apply_symm_apply
    (Quotient.mk (IsConj.setoid S) s : S.ConjClasses)
  rw [h1, complementConjClassesEquivConjClasses_mk]
  exact congrArg (Quotient.mk (IsConj.setoid S)) (S.splittingEquivIsComplement'.left_inv s).symm

end ComplementEquiv

/-! ### 2. Derivation–Complement Correspondence for Split Abelian-Kernel Extensions -/

namespace Splitting

section DerivationComplement

universe u v w
variable {G : Type u} {M : Type v} {E : Type w} [Group G] [CommGroup M] [Group E]
  [MulDistribMulAction G M] {S : GroupExtension M E G}
  (s : S.Splitting) (hact : GroupExtension.InducesAction S)

/-- Subgroup complement of `S.inl.range` in `E` obtained by twisting a reference splitting
`s : S.Splitting` by a derivation (multiplicative $1$-cocycle) `d : G → M`. -/
def derivationComplement (d : G → M) (hd : IsMulCocycle₁ d) : Subgroup E :=
  (s.ofMulCocycle₁ hact ⟨d, hd⟩).toMonoidHom.range

theorem derivationComplement_def (d : G → M) (hd : IsMulCocycle₁ d) :
    s.derivationComplement hact d hd = (s.ofMulCocycle₁ hact ⟨d, hd⟩).toMonoidHom.range := (rfl)

@[simp, grind =] theorem mem_derivationComplement_iff (d : G → M) (hd : IsMulCocycle₁ d) (e : E) :
    e ∈ s.derivationComplement hact d hd ↔ ∃ g : G, S.inl (d g) * s g = e := by
  rw [derivationComplement_def]
  simp only [MonoidHom.mem_range, toMonoidHom_apply, ofMulCocycle₁_apply]

/-- Quantifier-free characterization of membership in `s.derivationComplement hact d hd`. -/
theorem mem_derivationComplement_iff_eq (d : G → M) (hd : IsMulCocycle₁ d) (e : E) :
    e ∈ s.derivationComplement hact d hd ↔ S.inl (d (S.rightHom e)) * s (S.rightHom e) = e := by
  rw [mem_derivationComplement_iff]; refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun h ↦ ⟨S.rightHom e, h⟩⟩
  have hr : S.rightHom e = g := by
    rw [← hg, map_mul, S.rightHom_inl, one_mul, s.rightHom_splitting]
  rw [hr, hg]

@[simp] theorem derivationComplement_one (hd : IsMulCocycle₁ (1 : G → M)) :
    s.derivationComplement hact 1 hd = s.toMonoidHom.range := by
  ext e; simp [mem_derivationComplement_iff]

/-- The subgroup `s.derivationComplement hact d hd` complements `S.inl.range` in `E`. -/
theorem isComplement'_derivationComplement (d : G → M) (hd : IsMulCocycle₁ d) :
    S.inl.range.IsComplement' (s.derivationComplement hact d hd) :=
  (s.ofMulCocycle₁ hact ⟨d, hd⟩).isComplement'_range

/-- Distinct derivations produce distinct complements of `S.inl.range`. -/
theorem derivationComplement_injective {d₁ d₂ : G → M}
    (hd₁ : IsMulCocycle₁ d₁) (hd₂ : IsMulCocycle₁ d₂)
    (h : s.derivationComplement hact d₁ hd₁ = s.derivationComplement hact d₂ hd₂) : d₁ = d₂ := by
  have heq : (s.mulCocycle₁Equiv hact).symm ⟨d₁, hd₁⟩ =
      (s.mulCocycle₁Equiv hact).symm ⟨d₂, hd₂⟩ := by
    rw [mulCocycle₁Equiv_symm_apply, mulCocycle₁Equiv_symm_apply]; exact eq_of_range_eq _ _ h
  exact congrArg Subtype.val ((s.mulCocycle₁Equiv hact).symm.injective heq)

/-- Canonical equivalence between derivations (`IsMulCocycle₁`) and subgroup complements of
`S.inl.range` in `E`, relative to `s`. -/
noncomputable def derivationComplementEquiv :
    {d : G → M // IsMulCocycle₁ d} ≃ {K : Subgroup E // S.inl.range.IsComplement' K} :=
  (s.mulCocycle₁Equiv hact).symm.trans S.splittingEquivIsComplement'

theorem derivationComplementEquiv_def :
    s.derivationComplementEquiv hact =
      (s.mulCocycle₁Equiv hact).symm.trans S.splittingEquivIsComplement' := (rfl)

@[simp, grind =] theorem derivationComplementEquiv_apply_coe (d : {d : G → M // IsMulCocycle₁ d}) :
    (s.derivationComplementEquiv hact d : Subgroup E) =
      s.derivationComplement hact d.val d.property := by
  change (S.splittingEquivIsComplement' ((s.mulCocycle₁Equiv hact).symm d) : Subgroup E) = _
  rw [splittingEquivIsComplement'_apply_coe, mulCocycle₁Equiv_symm_apply, derivationComplement_def]

@[simp, grind =] theorem derivationComplementEquiv_symm_apply
    (K : {K : Subgroup E // S.inl.range.IsComplement' K}) :
    (s.derivationComplementEquiv hact).symm K =
      s.toMulCocycle₁ hact (S.splittingOfIsComplement' K.property) := by
  change (s.mulCocycle₁Equiv hact) (S.splittingEquivIsComplement'.symm K) = _
  rw [splittingEquivIsComplement'_symm_apply, mulCocycle₁Equiv_apply]

/-- **Existence and presentation of complements via derivations**: `K ≤ E` complements
`S.inl.range` iff `K = s.derivationComplement hact d hd` for a derivation `d`. -/
theorem isComplement'_iff_exists_derivationComplement (K : Subgroup E) :
    S.inl.range.IsComplement' K ↔
      ∃ (d : G → M) (hd : IsMulCocycle₁ d), s.derivationComplement hact d hd = K := by
  refine ⟨fun hK ↦ ?_, fun ⟨d, hd, hK⟩ ↦ hK ▸ s.isComplement'_derivationComplement hact d hd⟩
  let d := (s.derivationComplementEquiv hact).symm ⟨K, hK⟩; refine ⟨d.val, d.property, ?_⟩
  rw [← s.derivationComplementEquiv_apply_coe hact d]
  exact congrArg Subtype.val ((s.derivationComplementEquiv hact).apply_symm_apply ⟨K, hK⟩)

/-- **Uniqueness and existence of the derivation of a complement**: every complement `K` of
`S.inl.range` in `E` arises from a unique multiplicative $1$-cocycle `d : G → M`. -/
theorem existsUnique_isMulCocycle₁_derivationComplement_eq {K : Subgroup E}
    (hK : S.inl.range.IsComplement' K) :
    ∃! d : {d : G → M // IsMulCocycle₁ d}, s.derivationComplement hact d.val d.property = K := by
  refine ⟨(s.derivationComplementEquiv hact).symm ⟨K, hK⟩, ?_, fun d hd ↦ ?_⟩
  · change s.derivationComplement hact
        ((s.derivationComplementEquiv hact).symm ⟨K, hK⟩).val _ = K
    rw [← s.derivationComplementEquiv_apply_coe hact]
    exact congrArg Subtype.val ((s.derivationComplementEquiv hact).apply_symm_apply ⟨K, hK⟩)
  · have hsub : (s.derivationComplementEquiv hact d : Subgroup E) = K := by
      rw [s.derivationComplementEquiv_apply_coe hact d]; exact hd
    exact (s.derivationComplementEquiv hact).eq_symm_apply.mpr (Subtype.ext hsub)

/-- Bridge to crossed projections: for `K = s.derivationComplement hact d hd`, the crossed
projection of `s g` with respect to `S.inl.range` and `K` equals `S.inl (d g)⁻¹`. -/
theorem coe_crossedProjection_derivationComplement_splitting (d : G → M) (hd : IsMulCocycle₁ d)
    (g : G) : ((s.isComplement'_derivationComplement hact d hd).crossedProjection (s g) : E) =
      S.inl (d g)⁻¹ := by
  have hdecomp : s g = (S.inl (d g)⁻¹ : E) * (S.inl (d g) * s g) := by
    rw [map_inv, ← mul_assoc, inv_mul_cancel, one_mul]
  have hmemK : S.inl (d g) * s g ∈ s.derivationComplement hact d hd :=
    (s.mem_derivationComplement_iff hact d hd _).mpr ⟨g, rfl⟩
  have hcp := (s.isComplement'_derivationComplement hact d hd).crossedProjection_mul
    ⟨S.inl (d g)⁻¹, (d g)⁻¹, rfl⟩ ⟨S.inl (d g) * s g, hmemK⟩
  rw [← hdecomp] at hcp; exact congrArg Subtype.val hcp

/-- Fixed-element conjugacy of derivation complements: `ConjAct.toConjAct (S.inl m)` conjugates
`s.derivationComplement hact d₁ hd₁` to `s.derivationComplement hact d₂ hd₂` iff
`d₂ g / d₁ g = g • m⁻¹ / m⁻¹` for all `g : G`. -/
theorem conjAct_inl_smul_derivationComplement_eq_iff {d₁ d₂ : G → M}
    (hd₁ : IsMulCocycle₁ d₁) (hd₂ : IsMulCocycle₁ d₂) (m : M) :
    ConjAct.toConjAct (S.inl m) • s.derivationComplement hact d₁ hd₁ =
        s.derivationComplement hact d₂ hd₂ ↔ ∀ g : G, d₂ g / d₁ g = g • m⁻¹ / m⁻¹ := by
  let t₁ := s.ofMulCocycle₁ hact ⟨d₁, hd₁⟩; let t₂ := s.ofMulCocycle₁ hact ⟨d₂, hd₂⟩
  have hdiff (g : G) : (s.toMulCocycle₁ hact t₂).val g / (s.toMulCocycle₁ hact t₁).val g =
      d₂ g / d₁ g := by
    have h1 := congrFun (congrArg Subtype.val (s.toMulCocycle₁_ofMulCocycle₁ hact ⟨d₁, hd₁⟩)) g
    have h2 := congrFun (congrArg Subtype.val (s.toMulCocycle₁_ofMulCocycle₁ hact ⟨d₂, hd₂⟩)) g
    change (s.toMulCocycle₁ hact t₂).val g / (s.toMulCocycle₁ hact t₁).val g = d₂ g / d₁ g
    rw [h1, h2]
  have hconj := s.conj_splitting_iff_toMulCocycle₁_div_eq hact t₂ t₁ m
  simp_rw [hdiff] at hconj; rw [← hconj]
  constructor
  · intro hK g
    have hmem : S.inl m * t₁ g * (S.inl m)⁻¹ ∈ s.derivationComplement hact d₂ hd₂ := by
      rw [← hK, Subgroup.mem_conjAct_smul_iff]
      rw [show (S.inl m)⁻¹ * (S.inl m * t₁ g * (S.inl m)⁻¹) * S.inl m = t₁ g by group]
      rw [mem_derivationComplement_iff]
      exact ⟨g, (s.ofMulCocycle₁_apply hact ⟨d₁, hd₁⟩ g).symm⟩
    obtain ⟨g', hg'⟩ := (mem_derivationComplement_iff s hact d₂ hd₂ _).mp hmem
    have hg'_eq : t₂ g' = S.inl m * t₁ g * (S.inl m)⁻¹ := by rw [ofMulCocycle₁_apply]; exact hg'
    have hgg' : g' = g := by simpa [t₁, t₂] using congrArg S.rightHom hg'_eq
    exact hgg' ▸ hg'_eq
  · intro ht; ext e; dsimp only [t₁, t₂] at ht
    rw [Subgroup.mem_conjAct_smul_iff, mem_derivationComplement_iff, mem_derivationComplement_iff]
    refine ⟨fun ⟨g, hg⟩ ↦ ⟨g, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨g, ?_⟩⟩
    · rw [← ofMulCocycle₁_apply s hact ⟨d₁, hd₁⟩ g] at hg
      rw [← ofMulCocycle₁_apply s hact ⟨d₂, hd₂⟩ g, ht g, hg]; group
    · rw [← ofMulCocycle₁_apply s hact ⟨d₂, hd₂⟩ g] at hg
      rw [← ofMulCocycle₁_apply s hact ⟨d₁, hd₁⟩ g, ← hg, ht g]; group

/-- Two derivation complements of `S.inl.range` are `M`-conjugate iff `d₂ / d₁` is a
multiplicative $1$-coboundary. -/
theorem exists_conjAct_inl_smul_derivationComplement_eq_iff {d₁ d₂ : G → M}
    (hd₁ : IsMulCocycle₁ d₁) (hd₂ : IsMulCocycle₁ d₂) :
    (∃ m : M, ConjAct.toConjAct (S.inl m) • s.derivationComplement hact d₁ hd₁ =
        s.derivationComplement hact d₂ hd₂) ↔ IsMulCoboundary₁ (d₂ / d₁) := by
  simp only [conjAct_inl_smul_derivationComplement_eq_iff, IsMulCoboundary₁, Pi.div_apply]
  exact (_root_.Equiv.inv M).exists_congr fun m ↦ forall_congr' fun g ↦ by simp [eq_comm]

/-- Two derivation complements of `S.inl.range` are `E`-conjugate iff `d₂ / d₁` is a
multiplicative $1$-coboundary. -/
theorem exists_conjAct_smul_derivationComplement_eq_iff {d₁ d₂ : G → M}
    (hd₁ : IsMulCocycle₁ d₁) (hd₂ : IsMulCocycle₁ d₂) :
    (∃ e : E, ConjAct.toConjAct e • s.derivationComplement hact d₁ hd₁ =
        s.derivationComplement hact d₂ hd₂) ↔ IsMulCoboundary₁ (d₂ / d₁) := by
  rw [(s.isComplement'_derivationComplement hact d₁ hd₁).exists_conjAct_smul_eq_iff,
    ← exists_conjAct_inl_smul_derivationComplement_eq_iff s hact hd₁ hd₂]
  exact ⟨fun ⟨_, ⟨m, rfl⟩, h⟩ ↦ ⟨m, h⟩, fun ⟨m, h⟩ ↦ ⟨S.inl m, ⟨m, rfl⟩, h⟩⟩
end DerivationComplement
section H1Classification
variable {G M : Type} {E : Type*} [Group G] [CommGroup M] [Group E]
  [MulDistribMulAction G M] {S : GroupExtension M E G}
  (s : S.Splitting) (hact : GroupExtension.InducesAction S)
/-- Canonical bijection between `S.inl.range`-conjugacy classes of complements of `S.inl.range`
and `groupCohomology.H1 (Rep.ofMulDistribMulAction G M)`, sending `⟦s.toMonoidHom.range⟧` to `0`. -/
noncomputable def complementConjClassesEquivH1 :
    S.inl.range.ComplementConjClasses ≃ H1 (Rep.ofMulDistribMulAction G M) :=
  S.complementConjClassesEquivConjClasses.trans (s.conjClassesEquivH1 hact)

theorem complementConjClassesEquivH1_def :
    s.complementConjClassesEquivH1 hact =
      S.complementConjClassesEquivConjClasses.trans (s.conjClassesEquivH1 hact) := (rfl)

@[simp] theorem complementConjClassesEquivH1_mk_self :
    s.complementConjClassesEquivH1 hact
        (Quotient.mk _ ⟨s.toMonoidHom.range, s.isComplement'_range⟩) = 0 := by
  change (s.conjClassesEquivH1 hact)
    (S.complementConjClassesEquivConjClasses (Quotient.mk _ (S.splittingEquivIsComplement' s))) = 0
  rw [← complementConjClassesEquivConjClasses_symm_mk]
  have hinv := S.complementConjClassesEquivConjClasses.apply_symm_apply
    (Quotient.mk (IsConj.setoid S) s : S.ConjClasses)
  rw [hinv]; exact s.conjClassesEquivH1_mk_self hact

@[simp] theorem complementConjClassesEquivH1_symm_zero :
    (s.complementConjClassesEquivH1 hact).symm 0 =
      Quotient.mk _ ⟨s.toMonoidHom.range, s.isComplement'_range⟩ :=
  (s.complementConjClassesEquivH1 hact).injective <|
    ((s.complementConjClassesEquivH1 hact).apply_symm_apply 0).trans
      (s.complementConjClassesEquivH1_mk_self hact).symm

@[simp] theorem complementConjClassesEquivH1_mk_derivationComplement
    (d : G → M) (hd : IsMulCocycle₁ d) :
    s.complementConjClassesEquivH1 hact (Quotient.mk _
      ⟨s.derivationComplement hact d hd, s.isComplement'_derivationComplement hact d hd⟩) =
      H1π (Rep.ofMulDistribMulAction G M) (cocyclesOfIsMulCocycle₁ hd) := by
  change (s.conjClassesEquivH1 hact) (S.complementConjClassesEquivConjClasses
    (Quotient.mk _ (S.splittingEquivIsComplement' (s.ofMulCocycle₁ hact ⟨d, hd⟩)))) = _
  rw [← complementConjClassesEquivConjClasses_symm_mk]
  have hinv := S.complementConjClassesEquivConjClasses.apply_symm_apply
    (Quotient.mk (IsConj.setoid S) (s.ofMulCocycle₁ hact ⟨d, hd⟩) : S.ConjClasses)
  rw [hinv, conjClassesEquivH1_mk, toH1_def]; congr 1; ext g
  exact congrArg Additive.ofMul
    (congrFun (congrArg Subtype.val (s.toMulCocycle₁_ofMulCocycle₁ hact ⟨d, hd⟩)) g)

omit s hact in
/-- All complements of `S.inl.range` in `E` are `S.inl.range`-conjugate (equivalently
`E`-conjugate) iff $H^1(G, M)$ is trivial. -/
theorem subsingleton_complementConjClasses_iff (s : S.Splitting)
    (hact : GroupExtension.InducesAction S) :
    Subsingleton S.inl.range.ComplementConjClasses ↔
      Subsingleton (H1 (Rep.ofMulDistribMulAction G M)) :=
  (s.complementConjClassesEquivH1 hact).subsingleton_congr

end H1Classification

end Splitting

end GroupExtension

/-! ### 3. Specialization to Semidirect Products -/

namespace SemidirectProduct

section GeneralTwistedGraph

variable {N G : Type*} [Group N] [Group G] (φ : G →* MulAut N)

private theorem twistedGraph_map_one {d : G → N}
    (hd : ∀ g h : G, d (g * h) = d g * φ g (d h)) : d 1 = 1 := by
  have h1 := hd 1 1; rw [one_mul, map_one, MulAut.one_apply] at h1
  exact (mul_left_cancel (a := d 1) (by simpa using h1)).symm

/-- Twisted graph subgroup `{(d g, g) | g : G}` in `N ⋊[φ] G` for a crossed homomorphism
`d : G → N`, with no commutativity assumption on `N`. -/
def twistedGraph (d : G → N) (hd : ∀ g h : G, d (g * h) = d g * φ g (d h)) :
    Subgroup (N ⋊[φ] G) where
  carrier := {x | x.left = d x.right}
  one_mem' := by simp [twistedGraph_map_one φ hd]
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, mul_left, mul_right] at hx hy ⊢; rw [hx, hy, hd]
  inv_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq, inv_left, inv_right] at hx ⊢
    have hmul := hd x.right⁻¹ x.right
    rw [inv_mul_cancel, twistedGraph_map_one φ hd] at hmul
    have hinv : d x.right⁻¹ = φ x.right⁻¹ (d x.right)⁻¹ := by
      have heq := congrArg (· * (φ x.right⁻¹ (d x.right))⁻¹) hmul
      simpa [mul_assoc, map_inv] using heq.symm
    rw [hinv, hx]

theorem twistedGraph_def (d : G → N) (hd : ∀ g h : G, d (g * h) = d g * φ g (d h)) :
    (twistedGraph φ d hd : Set (N ⋊[φ] G)) = {x | x.left = d x.right} := (rfl)

@[simp, grind =] theorem mem_twistedGraph_iff (d : G → N)
    (hd : ∀ g h : G, d (g * h) = d g * φ g (d h)) (x : N ⋊[φ] G) :
    x ∈ twistedGraph φ d hd ↔ x.left = d x.right := Iff.rfl

/-- Explicit set-range presentation `{(d g, g) | g : G}` of `twistedGraph`. -/
theorem coe_twistedGraph_eq_range (d : G → N) (hd : ∀ g h : G, d (g * h) = d g * φ g (d h)) :
    (twistedGraph φ d hd : Set (N ⋊[φ] G)) = Set.range fun g : G ↦ ⟨d g, g⟩ := by
  ext x; simp only [SetLike.mem_coe, mem_twistedGraph_iff, Set.mem_range]
  exact ⟨fun hx ↦ ⟨x.right, SemidirectProduct.ext hx.symm rfl⟩, fun ⟨g, hg⟩ ↦ by rw [← hg]⟩

@[simp] theorem twistedGraph_one (hd : ∀ g h : G, (1 : G → N) (g * h) = 1 * φ g 1) :
    twistedGraph φ 1 hd = (inr : G →* N ⋊[φ] G).range := by
  ext x; simp only [mem_twistedGraph_iff, Pi.one_apply, MonoidHom.mem_range]
  exact ⟨fun hx ↦ ⟨x.right, SemidirectProduct.ext hx.symm rfl⟩, fun ⟨g, hg⟩ ↦ by simp [← hg]⟩

/-- The twisted graph of any crossed homomorphism complements `(inl : N →* N ⋊[φ] G).range`. -/
theorem isComplement'_inl_range_twistedGraph (d : G → N)
    (hd : ∀ g h : G, d (g * h) = d g * φ g (d h)) :
    (inl : N →* N ⋊[φ] G).range.IsComplement' (twistedGraph φ d hd) := by
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    (disjoint_iff_inf_le.mpr ?_) (Set.eq_univ_iff_forall.mpr fun x ↦ ?_)
  · rintro x ⟨⟨n, rfl⟩, hx⟩
    have hx' : (inl n : N ⋊[φ] G) ∈ twistedGraph φ d hd := hx
    rw [mem_twistedGraph_iff, left_inl, right_inl, twistedGraph_map_one φ hd] at hx'
    exact SemidirectProduct.ext hx' rfl
  · refine ⟨inl (x.left * (d x.right)⁻¹), ⟨x.left * (d x.right)⁻¹, rfl⟩,
      ⟨d x.right, x.right⟩, rfl, ?_⟩; ext <;> simp

/-- Distinct crossed homomorphisms yield distinct twisted graphs. -/
theorem twistedGraph_injective {d₁ d₂ : G → N}
    (hd₁ : ∀ g h : G, d₁ (g * h) = d₁ g * φ g (d₁ h))
    (hd₂ : ∀ g h : G, d₂ (g * h) = d₂ g * φ g (d₂ h))
    (h : twistedGraph φ d₁ hd₁ = twistedGraph φ d₂ hd₂) : d₁ = d₂ := by
  funext g; have hg : (⟨d₁ g, g⟩ : N ⋊[φ] G) ∈ twistedGraph φ d₁ hd₁ := rfl
  rw [h, mem_twistedGraph_iff] at hg; exact hg

private lemma splitting_twistedGraph_left_mul (K : {K : Subgroup (N ⋊[φ] G) //
    (inl : N →* N ⋊[φ] G).range.IsComplement' K}) (g h : G) :
    let s := (toGroupExtension φ).splittingOfIsComplement' K.property
    (s (g * h)).left = (s g).left * φ g (s h).left := by
  intro s; have hmul : s (g * h) = s g * s h := map_mul s.toMonoidHom g h
  have hr : (s g).right = g := s.rightHom_splitting g
  have hl := congrArg SemidirectProduct.left hmul; rw [mul_left, hr] at hl; exact hl

/-- Canonical bijection between crossed homomorphisms `d : G → N` and subgroup complements of
`(inl : N →* N ⋊[φ] G).range` in `N ⋊[φ] G`, with no commutativity assumption on `N`. -/
noncomputable def twistedGraphEquivIsComplement' :
    {d : G → N // ∀ g h : G, d (g * h) = d g * φ g (d h)} ≃
      {K : Subgroup (N ⋊[φ] G) // (inl : N →* N ⋊[φ] G).range.IsComplement' K} where
  toFun d :=
    ⟨twistedGraph φ d.val d.property, isComplement'_inl_range_twistedGraph φ d.val d.property⟩
  invFun K := ⟨fun g ↦ ((toGroupExtension φ).splittingOfIsComplement' K.property g).left,
    splitting_twistedGraph_left_mul φ K⟩
  left_inv d := by
    ext g; let s := (toGroupExtension φ).splittingOfIsComplement'
      (isComplement'_inl_range_twistedGraph φ d.val d.property)
    have hmem : s g ∈ twistedGraph φ d.val d.property := by
      rw [← (toGroupExtension φ).splittingOfIsComplement'_range
        (isComplement'_inl_range_twistedGraph φ d.val d.property)]; exact ⟨g, rfl⟩
    rw [mem_twistedGraph_iff] at hmem; exact hmem.trans (congrArg d.val (s.rightHom_splitting g))
  right_inv K := by
    apply Subtype.ext; ext x; let s := (toGroupExtension φ).splittingOfIsComplement' K.property
    rw [mem_twistedGraph_iff]; change x.left = (s x.right).left ↔ x ∈ K.val
    rw [← (toGroupExtension φ).splittingOfIsComplement'_range K.property]
    change x.left = (s x.right).left ↔ x ∈ s.toMonoidHom.range
    refine ⟨fun h ↦ ⟨x.right, SemidirectProduct.ext h.symm (s.rightHom_splitting x.right)⟩,
      fun ⟨g, hg⟩ ↦ ?_⟩
    have hg' : s g = x := hg
    have hrg : g = x.right := by
      rw [← s.rightHom_splitting g]; exact congrArg SemidirectProduct.right hg'
    exact congrArg SemidirectProduct.left (hg'.symm.trans (congrArg s hrg))

theorem twistedGraphEquivIsComplement'_def
    (d : {d : G → N // ∀ g h : G, d (g * h) = d g * φ g (d h)}) :
    twistedGraphEquivIsComplement' φ d =
      ⟨twistedGraph φ d.val d.property,
        isComplement'_inl_range_twistedGraph φ d.val d.property⟩ := (rfl)

@[simp, grind =] theorem twistedGraphEquivIsComplement'_apply_coe
    (d : {d : G → N // ∀ g h : G, d (g * h) = d g * φ g (d h)}) :
    (twistedGraphEquivIsComplement' φ d : Subgroup (N ⋊[φ] G)) =
      twistedGraph φ d.val d.property := (rfl)

@[simp, grind =] theorem twistedGraphEquivIsComplement'_symm_apply_apply
    (K : {K : Subgroup (N ⋊[φ] G) // (inl : N →* N ⋊[φ] G).range.IsComplement' K}) (g : G) :
    ((twistedGraphEquivIsComplement' φ).symm K).val g =
      ((toGroupExtension φ).splittingOfIsComplement' K.property g).left := (rfl)

/-- A subgroup `K ≤ N ⋊[φ] G` complements `inl.range` iff `K = twistedGraph φ d hd`. -/
theorem isComplement'_inl_range_iff_exists_twistedGraph (K : Subgroup (N ⋊[φ] G)) :
    (inl : N →* N ⋊[φ] G).range.IsComplement' K ↔
      ∃ (d : G → N) (hd : ∀ g h : G, d (g * h) = d g * φ g (d h)), twistedGraph φ d hd = K := by
  refine ⟨fun hK ↦ ?_, fun ⟨d, hd, hK⟩ ↦ hK ▸ isComplement'_inl_range_twistedGraph φ d hd⟩
  let d := (twistedGraphEquivIsComplement' φ).symm ⟨K, hK⟩; refine ⟨d.val, d.property, ?_⟩
  rw [← twistedGraphEquivIsComplement'_apply_coe φ d]
  exact congrArg Subtype.val ((twistedGraphEquivIsComplement' φ).apply_symm_apply ⟨K, hK⟩)

/-- Every complement of `inl.range` in `N ⋊[φ] G` is the twisted graph of a unique crossed
homomorphism. -/
theorem existsUnique_twistedGraph_eq {K : Subgroup (N ⋊[φ] G)}
    (hK : (inl : N →* N ⋊[φ] G).range.IsComplement' K) :
    ∃! d : {d : G → N // ∀ g h : G, d (g * h) = d g * φ g (d h)},
      twistedGraph φ d.val d.property = K := by
  refine ⟨(twistedGraphEquivIsComplement' φ).symm ⟨K, hK⟩, ?_, fun d hd ↦ ?_⟩
  · change twistedGraph φ ((twistedGraphEquivIsComplement' φ).symm ⟨K, hK⟩).val _ = K
    rw [← twistedGraphEquivIsComplement'_apply_coe φ]
    exact congrArg Subtype.val ((twistedGraphEquivIsComplement' φ).apply_symm_apply ⟨K, hK⟩)
  · have hsub : (twistedGraphEquivIsComplement' φ d : Subgroup (N ⋊[φ] G)) = K := by
      rw [twistedGraphEquivIsComplement'_apply_coe φ d]; exact hd
    exact (twistedGraphEquivIsComplement' φ).eq_symm_apply.mpr (Subtype.ext hsub)

/-- Conjugation of twisted graphs by `inl n` in `N ⋊[φ] G`:
`ConjAct.toConjAct (inl n) • twistedGraph φ d₁ hd₁ = twistedGraph φ d₂ hd₂` iff
`d₂ g = n * d₁ g * φ g n⁻¹` for all `g : G`. -/
theorem conjAct_inl_smul_twistedGraph_eq_iff {d₁ d₂ : G → N}
    (hd₁ : ∀ g h : G, d₁ (g * h) = d₁ g * φ g (d₁ h))
    (hd₂ : ∀ g h : G, d₂ (g * h) = d₂ g * φ g (d₂ h)) (n : N) :
    ConjAct.toConjAct (inl n : N ⋊[φ] G) • twistedGraph φ d₁ hd₁ = twistedGraph φ d₂ hd₂ ↔
      ∀ g : G, d₂ g = n * d₁ g * φ g n⁻¹ := by
  constructor
  · intro hK g
    have hmem : (inl n : N ⋊[φ] G) * ⟨d₁ g, g⟩ * (inl n)⁻¹ ∈ twistedGraph φ d₂ hd₂ := by
      rw [← hK, Subgroup.mem_conjAct_smul_iff]
      rw [show (inl n : N ⋊[φ] G)⁻¹ * ((inl n) * ⟨d₁ g, g⟩ * (inl n)⁻¹) * inl n = ⟨d₁ g, g⟩ by
        group]; rfl
    rw [mem_twistedGraph_iff] at hmem
    simpa [mul_left, mul_right, left_inl, right_inl, inv_left, inv_right] using hmem.symm
  · intro h; ext x
    rw [Subgroup.mem_conjAct_smul_iff, mem_twistedGraph_iff, mem_twistedGraph_iff]
    simp only [mul_left, mul_right, left_inl, right_inl, inv_left, inv_right, map_one,
      MulAut.one_apply, mul_one, one_mul, inv_one]
    rw [h x.right]; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · calc x.left = n * (n⁻¹ * x.left * (φ x.right) n) * (φ x.right) n⁻¹ := by rw [map_inv]; group
        _ = n * d₁ x.right * (φ x.right) n⁻¹ := by rw [hx]
    · calc n⁻¹ * x.left * (φ x.right) n =
            n⁻¹ * (n * d₁ x.right * (φ x.right) n⁻¹) * (φ x.right) n := by rw [hx]
        _ = d₁ x.right := by rw [map_inv]; group
end GeneralTwistedGraph
section CommTwistedGraph
variable {M G : Type*} [CommGroup M] [Group G] (φ : G →* MulAut M)
/-- For abelian `M`, `ConjAct.toConjAct (inl m)` conjugates `twistedGraph φ d₁ hd₁` to
`twistedGraph φ d₂ hd₂` iff `d₂ g / d₁ g = φ g m⁻¹ / m⁻¹`. -/
theorem conjAct_inl_smul_twistedGraph_eq_iff_comm {d₁ d₂ : G → M}
    (hd₁ : ∀ g h : G, d₁ (g * h) = d₁ g * φ g (d₁ h))
    (hd₂ : ∀ g h : G, d₂ (g * h) = d₂ g * φ g (d₂ h)) (m : M) :
    ConjAct.toConjAct (inl m : M ⋊[φ] G) • twistedGraph φ d₁ hd₁ = twistedGraph φ d₂ hd₂ ↔
      ∀ g : G, d₂ g / d₁ g = φ g m⁻¹ / m⁻¹ := by
  rw [conjAct_inl_smul_twistedGraph_eq_iff]; refine forall_congr' fun g ↦ ?_
  rw [div_eq_iff_eq_mul, div_eq_mul_inv, inv_inv]
  exact ⟨fun h ↦ by rw [h]; ac_rfl, fun h ↦ by rw [h]; ac_rfl⟩

/-- For abelian `M`, two twisted graphs are conjugate in `M ⋊[φ] G` iff `d₂ / d₁` is a principal
`φ`-derivation `g ↦ φ g m / m`. -/
theorem exists_conjAct_smul_twistedGraph_eq_iff {d₁ d₂ : G → M}
    (hd₁ : ∀ g h : G, d₁ (g * h) = d₁ g * φ g (d₁ h))
    (hd₂ : ∀ g h : G, d₂ (g * h) = d₂ g * φ g (d₂ h)) :
    (∃ x : M ⋊[φ] G, ConjAct.toConjAct x • twistedGraph φ d₁ hd₁ = twistedGraph φ d₂ hd₂) ↔
      ∃ m : M, ∀ g : G, φ g m / m = d₂ g / d₁ g := by
  rw [(isComplement'_inl_range_twistedGraph φ d₁ hd₁).exists_conjAct_smul_eq_iff]
  constructor
  · rintro ⟨_, ⟨m, rfl⟩, hm⟩
    rw [conjAct_inl_smul_twistedGraph_eq_iff_comm] at hm; exact ⟨m⁻¹, fun g ↦ (hm g).symm⟩
  · rintro ⟨m, hm⟩; refine ⟨inl m⁻¹, ⟨m⁻¹, rfl⟩, ?_⟩
    rw [conjAct_inl_smul_twistedGraph_eq_iff_comm, inv_inv]; exact fun g ↦ (hm g).symm
end CommTwistedGraph
section MulDistribMulActionSpecialization
variable {G M : Type*} [Group G] [CommGroup M] [MulDistribMulAction G M]
/-- Derivation complement subgroup `{(d g, g) | g : G}` in
`M ⋊[MulDistribMulAction.toMulAut G M] G` for a multiplicative $1$-cocycle `d : G → M`. -/
def derivationComplement (d : G → M) (hd : IsMulCocycle₁ d) :
    Subgroup (M ⋊[MulDistribMulAction.toMulAut G M] G) :=
  twistedGraph (MulDistribMulAction.toMulAut G M) d fun g h ↦ by
    simpa [MulDistribMulAction.toMulAut_apply, mul_comm] using hd g h

theorem derivationComplement_def (d : G → M) (hd : IsMulCocycle₁ d) :
    derivationComplement d hd = twistedGraph (MulDistribMulAction.toMulAut G M) d fun g h ↦ by
      simpa [MulDistribMulAction.toMulAut_apply, mul_comm] using hd g h := (rfl)

@[simp, grind =] theorem mem_derivationComplement_iff (d : G → M) (hd : IsMulCocycle₁ d)
    (x : M ⋊[MulDistribMulAction.toMulAut G M] G) :
    x ∈ derivationComplement d hd ↔ x.left = d x.right := Iff.rfl

/-- Agreement of `SemidirectProduct.derivationComplement` with
`GroupExtension.Splitting.derivationComplement` at `inr_splitting`. -/
theorem derivationComplement_eq_splitting (d : G → M) (hd : IsMulCocycle₁ d) :
    derivationComplement d hd =
      (inr_splitting (MulDistribMulAction.toMulAut G M)).derivationComplement
        inducesAction_toGroupExtension d hd := by
  ext x; rw [mem_derivationComplement_iff, GroupExtension.Splitting.mem_derivationComplement_iff]
  refine ⟨fun hx ↦ ⟨x.right, ?_⟩, fun ⟨g, hg⟩ ↦ ?_⟩
  · change inl (d x.right) * inr x.right = x; ext <;> simp [hx]
  · have hg' : inl (d g) * inr g = x := hg; rw [← hg']; simp

@[simp] theorem derivationComplement_one (hd : IsMulCocycle₁ (1 : G → M)) :
    derivationComplement 1 hd = (inr : G →* M ⋊[MulDistribMulAction.toMulAut G M] G).range := by
  rw [derivationComplement_def, twistedGraph_one]

/-- Every derivation complement `derivationComplement d hd` complements `inl.range` in `M ⋊ G`. -/
theorem isComplement'_inl_range_derivationComplement (d : G → M) (hd : IsMulCocycle₁ d) :
    (inl : M →* M ⋊[MulDistribMulAction.toMulAut G M] G).range.IsComplement'
      (derivationComplement d hd) := isComplement'_inl_range_twistedGraph _ d _

/-- Distinct derivations produce distinct derivation complements in `M ⋊ G`. -/
theorem derivationComplement_injective {d₁ d₂ : G → M}
    (hd₁ : IsMulCocycle₁ d₁) (hd₂ : IsMulCocycle₁ d₂)
    (h : derivationComplement d₁ hd₁ = derivationComplement d₂ hd₂) : d₁ = d₂ :=
  twistedGraph_injective _ _ _ h

variable (G M) in
/-- Canonical bijection between multiplicative $1$-cocycles `d : G → M` and subgroup complements of
`inl.range` in `M ⋊[MulDistribMulAction.toMulAut G M] G`. -/
noncomputable def derivationComplementEquiv :
    {d : G → M // IsMulCocycle₁ d} ≃
      {K : Subgroup (M ⋊[MulDistribMulAction.toMulAut G M] G) //
        (inl : M →* M ⋊[MulDistribMulAction.toMulAut G M] G).range.IsComplement' K} :=
  (inr_splitting (MulDistribMulAction.toMulAut G M)).derivationComplementEquiv
    inducesAction_toGroupExtension

theorem derivationComplementEquiv_def :
    derivationComplementEquiv G M =
      (inr_splitting (MulDistribMulAction.toMulAut G M)).derivationComplementEquiv
        inducesAction_toGroupExtension := (rfl)

@[simp, grind =] theorem derivationComplementEquiv_apply_coe
    (d : {d : G → M // IsMulCocycle₁ d}) :
    (derivationComplementEquiv G M d :
      Subgroup (M ⋊[MulDistribMulAction.toMulAut G M] G)) =
        derivationComplement d.val d.property := by
  change ((inr_splitting (MulDistribMulAction.toMulAut G M)).derivationComplementEquiv
    inducesAction_toGroupExtension d : Subgroup (M ⋊[MulDistribMulAction.toMulAut G M] G)) = _
  rw [GroupExtension.Splitting.derivationComplementEquiv_apply_coe]
  rw [← derivationComplement_eq_splitting]

@[simp, grind =] theorem derivationComplementEquiv_symm_apply_apply
    (K : {K : Subgroup (M ⋊[MulDistribMulAction.toMulAut G M] G) //
      (inl : M →* M ⋊[MulDistribMulAction.toMulAut G M] G).range.IsComplement' K}) (g : G) :
    ((derivationComplementEquiv G M).symm K).val g =
      ((toGroupExtension (MulDistribMulAction.toMulAut G M)).splittingOfIsComplement'
        K.property g).left := by
  change (((inr_splitting (MulDistribMulAction.toMulAut G M)).derivationComplementEquiv
    inducesAction_toGroupExtension).symm ⟨K.val, K.property⟩).val g = _
  rw [GroupExtension.Splitting.derivationComplementEquiv_symm_apply,
    GroupExtension.Splitting.coe_toMulCocycle₁]
  let s :=
    (toGroupExtension (MulDistribMulAction.toMulAut G M)).splittingOfIsComplement' K.property
  have hinl := TauCeti.GroupExtension.inl_sectionDiff s.toSection
    (inr_splitting (MulDistribMulAction.toMulAut G M)).toSection g
  have hr : (s g).right = g := s.rightHom_splitting g
  have h1 : (toGroupExtension (MulDistribMulAction.toMulAut G M)).inl
      (TauCeti.GroupExtension.sectionDiff s.toSection
        (inr_splitting (MulDistribMulAction.toMulAut G M)).toSection g) = inl (s g).left := by
    rw [hinl]; change s g * (inr g)⁻¹ = inl (s g).left; ext <;> simp [hr]
  exact inl_injective h1

/-- A subgroup `K ≤ M ⋊ G` complements `inl.range` iff `K = derivationComplement d hd`. -/
theorem isComplement'_inl_range_iff_exists_derivationComplement
    (K : Subgroup (M ⋊[MulDistribMulAction.toMulAut G M] G)) :
    (inl : M →* M ⋊[MulDistribMulAction.toMulAut G M] G).range.IsComplement' K ↔
      ∃ (d : G → M) (hd : IsMulCocycle₁ d), derivationComplement d hd = K := by
  rw [← toGroupExtension_inl (MulDistribMulAction.toMulAut G M),
    (inr_splitting _).isComplement'_iff_exists_derivationComplement inducesAction_toGroupExtension]
  simp_rw [← derivationComplement_eq_splitting]

/-- Every complement of `inl.range` in `M ⋊ G` is the graph of a unique derivation `d : G → M`. -/
theorem existsUnique_isMulCocycle₁_derivationComplement_eq
    {K : Subgroup (M ⋊[MulDistribMulAction.toMulAut G M] G)}
    (hK : (inl : M →* M ⋊[MulDistribMulAction.toMulAut G M] G).range.IsComplement' K) :
    ∃! d : {d : G → M // IsMulCocycle₁ d}, derivationComplement d.val d.property = K := by
  have h := (inr_splitting (MulDistribMulAction.toMulAut G M))
    |>.existsUnique_isMulCocycle₁_derivationComplement_eq
      inducesAction_toGroupExtension (K := K) hK
  simpa only [← derivationComplement_eq_splitting] using h

/-- Fixed-element conjugacy of derivation complements in `M ⋊ G`. -/
theorem conjAct_inl_smul_derivationComplement_eq_iff {d₁ d₂ : G → M}
    (hd₁ : IsMulCocycle₁ d₁) (hd₂ : IsMulCocycle₁ d₂) (m : M) :
    ConjAct.toConjAct (inl m : M ⋊[MulDistribMulAction.toMulAut G M] G) •
        derivationComplement d₁ hd₁ = derivationComplement d₂ hd₂ ↔
      ∀ g : G, d₂ g / d₁ g = g • m⁻¹ / m⁻¹ := by
  rw [derivationComplement_def, derivationComplement_def,
    conjAct_inl_smul_twistedGraph_eq_iff_comm]; rfl

/-- Two derivation complements in `M ⋊ G` are `M`-conjugate iff `d₂ / d₁` is a
multiplicative $1$-coboundary. -/
theorem exists_conjAct_inl_smul_derivationComplement_eq_iff {d₁ d₂ : G → M}
    (hd₁ : IsMulCocycle₁ d₁) (hd₂ : IsMulCocycle₁ d₂) :
    (∃ m : M, ConjAct.toConjAct (inl m : M ⋊[MulDistribMulAction.toMulAut G M] G) •
        derivationComplement d₁ hd₁ = derivationComplement d₂ hd₂) ↔
      IsMulCoboundary₁ (d₂ / d₁) := by
  rw [derivationComplement_eq_splitting, derivationComplement_eq_splitting]
  exact (inr_splitting _).exists_conjAct_inl_smul_derivationComplement_eq_iff
    inducesAction_toGroupExtension hd₁ hd₂

/-- Two derivation complements in `M ⋊ G` are conjugate in `M ⋊ G` iff `d₂ / d₁` is a
multiplicative $1$-coboundary. -/
theorem exists_conjAct_smul_derivationComplement_eq_iff {d₁ d₂ : G → M}
    (hd₁ : IsMulCocycle₁ d₁) (hd₂ : IsMulCocycle₁ d₂) :
    (∃ x : M ⋊[MulDistribMulAction.toMulAut G M] G,
        ConjAct.toConjAct x • derivationComplement d₁ hd₁ = derivationComplement d₂ hd₂) ↔
      IsMulCoboundary₁ (d₂ / d₁) := by
  rw [derivationComplement_eq_splitting, derivationComplement_eq_splitting]
  exact (inr_splitting _).exists_conjAct_smul_derivationComplement_eq_iff
    inducesAction_toGroupExtension hd₁ hd₂
end MulDistribMulActionSpecialization
section H1Semidirect
variable (G M : Type) [Group G] [CommGroup M] [MulDistribMulAction G M]
/-- Canonical bijection between `inl.range`-conjugacy classes of complements of `inl.range` in
`M ⋊[MulDistribMulAction.toMulAut G M] G` and `groupCohomology.H1 (Rep.ofMulDistribMulAction G M)`,
sending `⟦inr.range⟧` to `0`. -/
noncomputable def complementConjClassesEquivH1 :
    (inl : M →* M ⋊[MulDistribMulAction.toMulAut G M] G).range.ComplementConjClasses ≃
      H1 (Rep.ofMulDistribMulAction G M) :=
  (inr_splitting (MulDistribMulAction.toMulAut G M)).complementConjClassesEquivH1
    inducesAction_toGroupExtension

theorem complementConjClassesEquivH1_def :
    complementConjClassesEquivH1 G M =
      (inr_splitting (MulDistribMulAction.toMulAut G M)).complementConjClassesEquivH1
        inducesAction_toGroupExtension := (rfl)

@[simp] theorem complementConjClassesEquivH1_mk_inr :
    complementConjClassesEquivH1 G M
        (Quotient.mk _ ⟨(inr : G →* M ⋊[MulDistribMulAction.toMulAut G M] G).range,
          (inr_splitting (MulDistribMulAction.toMulAut G M)).isComplement'_range⟩) = 0 :=
  (inr_splitting _).complementConjClassesEquivH1_mk_self inducesAction_toGroupExtension

@[simp] theorem complementConjClassesEquivH1_symm_zero :
    (complementConjClassesEquivH1 G M).symm 0 =
      Quotient.mk _ ⟨(inr : G →* M ⋊[MulDistribMulAction.toMulAut G M] G).range,
        (inr_splitting (MulDistribMulAction.toMulAut G M)).isComplement'_range⟩ :=
  (inr_splitting _).complementConjClassesEquivH1_symm_zero inducesAction_toGroupExtension

variable {G M} in
@[simp] theorem complementConjClassesEquivH1_mk_derivationComplement
    (d : G → M) (hd : IsMulCocycle₁ d) :
    complementConjClassesEquivH1 G M
        (Quotient.mk _ ⟨derivationComplement d hd,
          isComplement'_inl_range_derivationComplement d hd⟩) =
      H1π (Rep.ofMulDistribMulAction G M) (cocyclesOfIsMulCocycle₁ hd) := by
  let K : {K // (toGroupExtension (MulDistribMulAction.toMulAut G M)).inl.range.IsComplement' K} :=
    ⟨derivationComplement d hd, isComplement'_inl_range_derivationComplement d hd⟩
  let K' : {K // (toGroupExtension (MulDistribMulAction.toMulAut G M)).inl.range.IsComplement' K} :=
    ⟨(inr_splitting (MulDistribMulAction.toMulAut G M)).derivationComplement
      inducesAction_toGroupExtension d hd,
     (inr_splitting (MulDistribMulAction.toMulAut G M)).isComplement'_derivationComplement
      inducesAction_toGroupExtension d hd⟩
  have heq : (Quotient.mk _ K :
      (toGroupExtension (MulDistribMulAction.toMulAut G M)).inl.range.ComplementConjClasses) =
      Quotient.mk _ K' :=
    congrArg (Quotient.mk _) (Subtype.ext (derivationComplement_eq_splitting d hd))
  change (inr_splitting (MulDistribMulAction.toMulAut G M)).complementConjClassesEquivH1
    inducesAction_toGroupExtension (Quotient.mk _ K) = _
  rw [heq]
  exact (inr_splitting (MulDistribMulAction.toMulAut G M))
    |>.complementConjClassesEquivH1_mk_derivationComplement inducesAction_toGroupExtension d hd

/-- Every complement of `inl.range` in `M ⋊ G` is conjugate to `inr.range` iff $H^1(G, M)$ is
trivial. -/
theorem subsingleton_complementConjClasses_iff :
    Subsingleton (inl : M →* M ⋊[MulDistribMulAction.toMulAut G M] G).range.ComplementConjClasses ↔
      Subsingleton (H1 (Rep.ofMulDistribMulAction G M)) :=
  (complementConjClassesEquivH1 G M).subsingleton_congr

end H1Semidirect

end SemidirectProduct

/-! ### 4. Non-Vacuity and Splitting-Hypothesis Sharpness Witnesses -/

section Witnesses

private def zmodTwoInvAut (M : Type*) [CommGroup M] :
    Multiplicative (ZMod 2) →* MulAut M where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else MulEquiv.inv M
  map_one' := by simp
  map_mul' g₁ g₂ := by
    have hZ2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rcases hZ2 (Multiplicative.toAdd g₁) with h₁ | h₁ <;>
      rcases hZ2 (Multiplicative.toAdd g₂) with h₂ | h₂ <;>
      ext m <;> simp [toAdd_mul, h₁, h₂, h11, h10]

@[instance_reducible]
private def zmodTwoInvAction (M : Type*) [CommGroup M] :
    MulDistribMulAction (Multiplicative (ZMod 2)) M :=
  MulDistribMulAction.compHom M (zmodTwoInvAut M)

section D4Witness

attribute [local instance] zmodTwoInvAction

private lemma zmodTwoInvAction_smul (g : Multiplicative (ZMod 2)) (m : Multiplicative (ZMod 4)) :
    g • m = if Multiplicative.toAdd g = 0 then m else m⁻¹ := by
  change (if Multiplicative.toAdd g = 0 then (1 : MulAut (Multiplicative (ZMod 4)))
    else MulEquiv.inv (Multiplicative (ZMod 4))) m = _
  split_ifs <;> rfl

private lemma isMulCocycle₁_ofZModFour (a : Multiplicative (ZMod 4)) :
    IsMulCocycle₁ (fun g : Multiplicative (ZMod 2) ↦
      if Multiplicative.toAdd g = 0 then (1 : Multiplicative (ZMod 4)) else a) := by
  intro g₁ g₂
  have hZ2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases hZ2 (Multiplicative.toAdd g₁) with h₁ | h₁ <;>
    rcases hZ2 (Multiplicative.toAdd g₂) with h₂ | h₂ <;>
    simp [toAdd_mul, h₁, h₂, h11, h10, zmodTwoInvAction_smul]

/-- **Non-vacuity witness in a non-abelian semidirect product (`D₄ = ℤ/4ℤ ⋊ ℤ/2ℤ`)**:
there exist nontrivial groups `G, M` with a nontrivial action `MulDistribMulAction G M` such that
`M ⋊ G` is non-abelian and admits both a nontrivial coboundary derivation complement
`K₁ ≠ inr.range` conjugate to `inr.range`, and a nontrivial non-coboundary derivation complement
`K₂ ≠ inr.range` not conjugate to `inr.range`. -/
theorem SemidirectProduct.exists_nonabelian_derivationComplements :
    ∃ (G M : Type) (_ : Group G) (_ : CommGroup M) (_ : MulDistribMulAction G M)
      (_ : Nontrivial G) (_ : Nontrivial M)
      (d₁ d₂ : G → M) (hd₁ : IsMulCocycle₁ d₁) (hd₂ : IsMulCocycle₁ d₂),
      let K₁ := SemidirectProduct.derivationComplement d₁ hd₁
      let K₂ := SemidirectProduct.derivationComplement d₂ hd₂
      let inrRange := (SemidirectProduct.inr : G →*
        M ⋊[MulDistribMulAction.toMulAut G M] G).range
      let inlRange := (SemidirectProduct.inl : M →*
        M ⋊[MulDistribMulAction.toMulAut G M] G).range
      ¬ (∀ x y : M ⋊[MulDistribMulAction.toMulAut G M] G, x * y = y * x) ∧
      inlRange.IsComplement' K₁ ∧ inlRange.IsComplement' K₂ ∧
      K₁ ≠ inrRange ∧ K₂ ≠ inrRange ∧
      (∃ x : M ⋊[MulDistribMulAction.toMulAut G M] G, ConjAct.toConjAct x • inrRange = K₁) ∧
      ¬ (∃ x : M ⋊[MulDistribMulAction.toMulAut G M] G, ConjAct.toConjAct x • inrRange = K₂) := by
  let a₁ : Multiplicative (ZMod 4) := Multiplicative.ofAdd 2
  let a₂ : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
  let d₁ : Multiplicative (ZMod 2) → Multiplicative (ZMod 4) :=
    fun g ↦ if Multiplicative.toAdd g = 0 then 1 else a₁
  let d₂ : Multiplicative (ZMod 2) → Multiplicative (ZMod 4) :=
    fun g ↦ if Multiplicative.toAdd g = 0 then 1 else a₂
  have hnt4 : Nontrivial (Multiplicative (ZMod 4)) :=
    ⟨⟨1, Multiplicative.ofAdd 1, fun h ↦ absurd (congrArg Multiplicative.toAdd h) (by decide)⟩⟩
  refine ⟨Multiplicative (ZMod 2), Multiplicative (ZMod 4), inferInstance, inferInstance,
    inferInstance, inferInstance, hnt4, d₁, d₂, isMulCocycle₁_ofZModFour a₁,
    isMulCocycle₁_ofZModFour a₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hcomm
    have hl := congrArg SemidirectProduct.left
      (hcomm ⟨Multiplicative.ofAdd 1, 1⟩ ⟨1, Multiplicative.ofAdd 1⟩)
    change Multiplicative.ofAdd 1 *
        ((1 : Multiplicative (ZMod 2)) • (1 : Multiplicative (ZMod 4))) =
      (1 : Multiplicative (ZMod 4)) *
        ((Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) • Multiplicative.ofAdd 1) at hl
    rw [zmodTwoInvAction_smul, zmodTwoInvAction_smul] at hl
    have : (1 : ZMod 4) = -1 := by
      simpa [toAdd_one, toAdd_ofAdd, toAdd_inv] using congrArg Multiplicative.toAdd hl
    revert this; decide
  · exact SemidirectProduct.isComplement'_inl_range_derivationComplement d₁ _
  · exact SemidirectProduct.isComplement'_inl_range_derivationComplement d₂ _
  · intro heq
    have hmem : (⟨a₁, Multiplicative.ofAdd 1⟩ :
        Multiplicative (ZMod 4) ⋊[MulDistribMulAction.toMulAut _ _] Multiplicative (ZMod 2)) ∈
        SemidirectProduct.derivationComplement d₁ (isMulCocycle₁_ofZModFour a₁) := by
      rw [SemidirectProduct.mem_derivationComplement_iff]; simp [d₁]
    rw [heq, MonoidHom.mem_range] at hmem; obtain ⟨g, hg⟩ := hmem
    have ha : (0 : ZMod 4) = 2 := congrArg Multiplicative.toAdd (congrArg SemidirectProduct.left hg)
    revert ha; decide
  · intro heq
    have hmem : (⟨a₂, Multiplicative.ofAdd 1⟩ :
        Multiplicative (ZMod 4) ⋊[MulDistribMulAction.toMulAut _ _] Multiplicative (ZMod 2)) ∈
        SemidirectProduct.derivationComplement d₂ (isMulCocycle₁_ofZModFour a₂) := by
      rw [SemidirectProduct.mem_derivationComplement_iff]; simp [d₂]
    rw [heq, MonoidHom.mem_range] at hmem; obtain ⟨g, hg⟩ := hmem
    have ha : (0 : ZMod 4) = 1 := congrArg Multiplicative.toAdd (congrArg SemidirectProduct.left hg)
    revert ha; decide
  · have hd1_one : IsMulCocycle₁ (1 : Multiplicative (ZMod 2) → Multiplicative (ZMod 4)) :=
      fun _ _ ↦ by simp
    rw [← SemidirectProduct.derivationComplement_one hd1_one,
      SemidirectProduct.exists_conjAct_smul_derivationComplement_eq_iff]
    refine ⟨Multiplicative.ofAdd 1, fun g ↦ ?_⟩
    have hZ2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hZ2 (Multiplicative.toAdd g) with hg | hg
    · have hg1 : g = 1 := Multiplicative.toAdd.injective hg; simp [d₁, hg1]
    · simp only [Pi.div_apply, Pi.one_apply, div_one, zmodTwoInvAction_smul, hg, one_ne_zero,
        ↓reduceIte, d₁, a₁]
      apply Multiplicative.toAdd.injective; decide
  · have hd1_one : IsMulCocycle₁ (1 : Multiplicative (ZMod 2) → Multiplicative (ZMod 4)) :=
      fun _ _ ↦ by simp
    rw [← SemidirectProduct.derivationComplement_one hd1_one,
      SemidirectProduct.exists_conjAct_smul_derivationComplement_eq_iff]
    rintro ⟨m, hm⟩
    have h1 := hm (Multiplicative.ofAdd 1)
    simp only [Pi.div_apply, Pi.one_apply, div_one, zmodTwoInvAction_smul, toAdd_ofAdd,
      one_ne_zero, ↓reduceIte, d₂, a₂] at h1
    have h2 : -(Multiplicative.toAdd m) - Multiplicative.toAdd m = (1 : ZMod 4) := by
      simpa [toAdd_div, toAdd_inv] using congrArg Multiplicative.toAdd h1
    revert h2; generalize Multiplicative.toAdd m = z; revert z; decide

end D4Witness

section ZModFourSharpness

/-- **Sharpness of the splitting hypothesis**: in the non-split cyclic extension
`1 → ℤ/2 → ℤ/4 → ℤ/2 → 1` (`TauCeti.zmodFourExtension`), `zmodFourExtension.inl.range` admits
no subgroup complement in `Multiplicative (ZMod 4)`. -/
theorem GroupExtension.isEmpty_complement_zmodFourExtension :
    IsEmpty {K : Subgroup (Multiplicative (ZMod 4)) //
      TauCeti.zmodFourExtension.inl.range.IsComplement' K} :=
  ⟨fun ⟨K, hK⟩ ↦
    let ⟨s⟩ := (GroupExtension.exists_isComplement'_iff_nonempty_splitting).mp ⟨K, hK⟩
    TauCeti.isEmpty_splitting_zmodFourExtension.false s⟩

/-- **Sharpness witness contrasting derivations and complements on `TauCeti.zmodFourExtension`**:
the extension induces the trivial `MulDistribMulAction` and admits derivations, yet
`zmodFourExtension.inl.range` has no complement in `Multiplicative (ZMod 4)`. -/
theorem GroupExtension.zmodFourExtension_has_derivation_no_complement :
    ∃ (inst : MulDistribMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))),
      @GroupExtension.InducesAction _ _ _ _ _ _ TauCeti.zmodFourExtension inst ∧
      Nonempty {d : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) //
        @IsMulCocycle₁ _ _ _ _ inst.toSMul d} ∧
      ¬ ∃ K : Subgroup (Multiplicative (ZMod 4)),
        TauCeti.zmodFourExtension.inl.range.IsComplement' K := by
  let inst := TauCeti.trivialMulDistribMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
  refine ⟨inst, GroupExtension.zmodFourExtension_inducesAction, ⟨⟨fun _ ↦ 1, fun _ _ ↦ ?_⟩⟩,
    fun ⟨K, hK⟩ ↦ GroupExtension.isEmpty_complement_zmodFourExtension.false ⟨K, hK⟩⟩
  change (1 : Multiplicative (ZMod 2)) = (1 : Multiplicative (ZMod 2)) * 1
  rw [mul_one]

end ZModFourSharpness

end Witnesses
