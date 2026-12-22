module

public import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Basic
public import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Permanence
public import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Segre
public import PaperLib.AlgebraicGeometry.Morphisms.ProjectiveBundle

import PaperLib.AlgebraicGeometry.Morphisms.Projective

/-!
# The Serre--Grothendieck Embedding Theorem and Quasi-Projectivity

Let $R$ be a commutative ring and let $p: X \to \mathrm{Spec}\,R$ be an $R$-scheme. While
ampleness of a Picard class $a \in \mathrm{Pic}(X)$ is an intrinsic open-covering condition on all
positive powers $a^n$, very ampleness over $R$ embeds $X$ into a single projective space
$\mathbb{P}^n_R$. The **Serre--Grothendieck theorem**
bridges the two notions whenever $X$ is quasi-compact and locally of finite type over $R$:

1. **Very ample twisted by globally generated**: on a quasi-compact $R$-scheme $X$, tensoring a
   very ample invertible sheaf $\mathcal{V}$ (or Picard class $a$) with any globally generated
   invertible sheaf $\mathcal{G}$ yields an invertible sheaf $\mathcal{V} \otimes \mathcal{G}$ (or
   class $a \cdot [\mathcal{G}]$) very ample over $R$, via a finite generating subcover of
   $\mathcal{G}$, the graph-product immersion into
   $\mathbb{P}^n_R \times_{\mathrm{Spec}\,R} \mathbb{P}^\ell_R$, and `segreEmbedding`.
2. **Affine finite-type chart criterion ( (a))**: if $X$ is
   quasi-compact and covered by finitely many affine nonvanishing loci $X_{s_k}$ of global sections
   $s_k \in \Gamma(X, \mathcal{L})$ whose coordinate rings $\Gamma(X, X_{s_k})$ are finitely
   generated $R$-algebras, then there exists $m \ge 1$ such that $\mathcal{L}^{\otimes m}$ is very
   ample over $R$.
3. **Asymptotic very ampleness and morphism consequences
   ( (b))**: when $p: X \to \mathrm{Spec}\,R$ is locally of
   finite type,
   * $X$ is quasi-compact and $a \in \mathrm{Pic}(X)$ is ample if and only if there exists
     $m \ge 1$ such that $a^m$ is very ample over $R$;
   * when $a$ is ample, there exists $N \ge 1$ such that $a^n$ is very ample over $R$ for **every**
     integer $n \ge N$;
   * any $R$-scheme locally of finite type carrying an ample Picard class has quasi-projective
     structure morphism $p: X \to \mathrm{Spec}\,R$, and when $p$ is proper it is projective
     (`IsProjective p` and `X.IsProjectiveOver R`).

## Main declarations

All declarations live in namespace `TauCeti.AlgebraicGeometry`:

* `InvertibleSheaf.IsGloballyGenerated.exists_fin_isGeneratingSectionFamily`,
  `LineBundleClass.IsVeryAmple.mul_of_isGloballyGenerated`, and
  `InvertibleSheaf.IsVeryAmple.tensorProduct_of_isGloballyGenerated`.
* `InvertibleSheaf.exists_npow_isVeryAmple_of_finite_cover` and
  `InvertibleSheaf.exists_npow_isVeryAmple_of_fin_cover`.
* `LineBundleClass.IsAmple.exists_forall_ge_pow_isVeryAmple` and
  `InvertibleSheaf.IsAmple.exists_forall_ge_npow_isVeryAmple`.
* `LineBundleClass.isAmple_iff_compactSpace_and_exists_pow_isVeryAmple`,
  `LineBundleClass.isAmple_iff_exists_pow_isVeryAmple`,
  `LineBundleClass.compactSpace_and_isAmple_iff_exists_pow_isVeryAmple`,
  `LineBundleClass.compactSpace_and_isAmple_iff_exists_pow_isVeryAmple_of_isNoetherianRing`, and
  `InvertibleSheaf.isAmple_iff_exists_npow_isVeryAmple`.
* `LineBundleClass.IsVeryAmple.isQuasiProjective_over`,
  `LineBundleClass.IsVeryAmple.isProjective_over`,
  `LineBundleClass.IsVeryAmple.isProjectiveOver`,
  `LineBundleClass.IsAmple.isQuasiProjective_over`,
  `LineBundleClass.IsAmple.isProjective_over`, and
  `LineBundleClass.IsAmple.isProjectiveOver`.
* `exists_nontrivial_projective_and_forall_ge_pow_isVeryAmple_rat`.

## References

* Philip Engel, Salim Tayou, *On the non-abelian Hodge locus I*, arXiv:2305.00943 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open scoped TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

/-! ### Twisting a very ample bundle by a globally generated bundle -/

section TwistByGloballyGenerated

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]

/-- On a quasi-compact scheme $X$, every globally generated invertible sheaf $\mathcal{G}$ admits a
finite generating family of global sections $(w_0, \dots, w_\ell)$. -/
theorem InvertibleSheaf.IsGloballyGenerated.exists_fin_isGeneratingSectionFamily [CompactSpace X]
    {G : InvertibleSheaf X} (hG : G.IsGloballyGenerated) :
    ∃ (ℓ : ℕ) (w : Fin (ℓ + 1) → Γ(G.obj, ⊤)), G.IsGeneratingSectionFamily w := by
  classical
  choose sec hsec using isGloballyGenerated_iff.mp hG
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ (G.obj.nonvanishingLocus (sec x) : Set X))
    (fun x ↦ (G.obj.nonvanishingLocus (sec x)).isOpen)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hsec x⟩)
  let e := F.equivFin
  refine ⟨F.card, fun j ↦ Fin.lastCases 0 (fun i ↦ sec (e.symm i).val) j, ?_⟩
  rw [isGeneratingSectionFamily_iff_forall]
  intro x
  obtain ⟨y, hyF, hxy⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
  refine ⟨(e ⟨y, hyF⟩).castSucc, ?_⟩
  rw [Fin.lastCases_castSucc, Equiv.symm_apply_apply]
  exact hxy

/-- **Twisting a very ample class by a globally generated sheaf**: on a quasi-compact $R$-scheme
$X$, if $a \in \mathrm{Pic}(X)$ is very ample over $R$ and $\mathcal{G}$ is globally generated on
$X$, then $a \cdot [\mathcal{G}]$ is very ample over $R$
( proof). -/
theorem LineBundleClass.IsVeryAmple.mul_of_isGloballyGenerated [CompactSpace X]
    {a : LineBundleClass X} (ha : a.IsVeryAmple R) {G : InvertibleSheaf X}
    (hG : G.IsGloballyGenerated) :
    (a * LineBundleClass.mk G).IsVeryAmple R := by
  obtain ⟨n, i₁, _, _, rfl⟩ := ha
  obtain ⟨ℓ, w, hw⟩ := hG.exists_fin_isGeneratingSectionFamily
  let i₂ : X ⟶ projectiveSpace R ℓ := G.toProjectiveSpace R w hw
  have hw_over : i₁ ≫ (projectiveSpace R n ↘ Spec (.of R)) =
      i₂ ≫ (projectiveSpace R ℓ ↘ Spec (.of R)) :=
    (comp_over i₁ (Spec (.of R))).trans (comp_over i₂ (Spec (.of R))).symm
  let pair := Limits.pullback.lift i₁ i₂ hw_over
  have : IsImmersion pair := isImmersion_pullback_lift_left i₁ i₂ hw_over
  have hpair_over : pair ≫ (Limits.pullback (projectiveSpace R n ↘ Spec (.of R))
      (projectiveSpace R ℓ ↘ Spec (.of R)) ↘ Spec (.of R)) = X ↘ Spec (.of R) := by
    change pair ≫ Limits.pullback.snd _ _ ≫ (projectiveSpace R ℓ ↘ Spec (.of R)) = _
    rw [Limits.pullback.lift_snd_assoc, comp_over i₂ (Spec (.of R))]
  let _ : pair.IsOver (Spec (.of R)) := ⟨hpair_over⟩
  have hi₂_class : LineBundleClass.mk G =
      LineBundleClass.pullback i₂ (LineBundleClass.mk (projectiveSpaceTwistingOne R ℓ)) := by
    rw [LineBundleClass.pullback_mk]
    exact LineBundleClass.mk_eq_mk_iff.mpr
      ⟨(SheafOfModules.isInvertible X).ι.mapIso
        (G.pullbackTwistingIsoOfToProjectiveSpace R w hw).symm⟩
  refine ⟨n * ℓ + n + ℓ, pair ≫ segreEmbedding R n ℓ, inferInstance, inferInstance, ?_⟩
  rw [hi₂_class, ← LineBundleClass.pullback_comp, pullback_segreEmbedding_twistingOne,
    LineBundleClass.pullback_mul, LineBundleClass.pullback_comp, LineBundleClass.pullback_comp,
    Limits.pullback.lift_fst, Limits.pullback.lift_snd]

/-- Sheaf form of `LineBundleClass.IsVeryAmple.mul_of_isGloballyGenerated`: on a quasi-compact
$R$-scheme $X$, if $\mathcal{V}$ is very ample over $R$ and $\mathcal{G}$ is globally generated on
$X$, then $\mathcal{V} \otimes \mathcal{G}$ is very ample over $R$. -/
theorem InvertibleSheaf.IsVeryAmple.tensorProduct_of_isGloballyGenerated [CompactSpace X]
    {V G : InvertibleSheaf X} (hV : V.IsVeryAmple R) (hG : G.IsGloballyGenerated) :
    (V.tensorProduct G).IsVeryAmple R := by
  rw [← LineBundleClass.isVeryAmple_mk_iff, LineBundleClass.mk_tensorProduct]
  exact (LineBundleClass.isVeryAmple_mk_iff.mpr hV).mul_of_isGloballyGenerated hG

end TwistByGloballyGenerated

/-! ### Serre--Grothendieck Part (a): finite affine finite-type cover criterion -/

section SerreGrothendieckPartA

private def tensorPowLeftTrivialObjIsoNpowObj {X : Scheme.{u}} (L : InvertibleSheaf X) :
    (m : ℕ) → (L.tensorPowLeft (InvertibleSheaf.trivial X) m).obj ≅ (L.npow m).obj
  | 0 => Iso.refl _
  | m + 1 =>
    InvertibleSheaf.tensorProductObjIso L (L.tensorPowLeft (InvertibleSheaf.trivial X) m) ≪≫
      MonoidalCategory.tensorIso (Iso.refl L.obj) (tensorPowLeftTrivialObjIsoNpowObj L m) ≪≫
      BraidedCategory.braiding L.obj (L.npow m).obj ≪≫
      (InvertibleSheaf.tensorProductObjIso (L.npow m) L).symm

private lemma tmulSection_trivial_one_eq_npowSection {X : Scheme.{u}} (L : InvertibleSheaf X)
    (U : X.Opens) (s : Γ(L.obj, U)) :
    ∀ m : ℕ,
      (tensorPowLeftTrivialObjIsoNpowObj L m).hom.app U
        (L.tensorPowLeftSection (InvertibleSheaf.trivial X) m U s
          ((InvertibleSheaf.trivialObjIsoUnit X).inv.app U (1 : Γ(X, U)))) =
      L.npowSection m U s
  | 0 => by
    rw [InvertibleSheaf.tensorPowLeftSection_zero, InvertibleSheaf.npowSection_zero]
    rfl
  | m + 1 => by
    let O := InvertibleSheaf.trivial X
    let oneU := (InvertibleSheaf.trivialObjIsoUnit X).inv.app U (1 : Γ(X, U))
    let t := L.tensorPowLeftSection O m U s oneU
    let φ := tensorPowLeftTrivialObjIsoNpowObj L m
    rw [InvertibleSheaf.tensorPowLeftSection_succ, InvertibleSheaf.npowSection_succ]
    change (InvertibleSheaf.tensorProductObjIso L (L.tensorPowLeft O m) ≪≫
        MonoidalCategory.tensorIso (Iso.refl L.obj) φ ≪≫
        BraidedCategory.braiding L.obj (L.npow m).obj ≪≫
        (InvertibleSheaf.tensorProductObjIso (L.npow m) L).symm).hom.app U
        (L.tmulSection (L.tensorPowLeft O m) U s t) =
      (L.npow m).tmulSection L U (L.npowSection m U s) s
    rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
      MonoidalCategory.tensorIso_hom, Iso.refl_hom,
      Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      InvertibleSheaf.tensorProductObjIso_hom_app_tmulSection, InvertibleSheaf.tmulSection_def]
    refine congrArg ((InvertibleSheaf.tensorProductObjIso (L.npow m) L).inv.app U) ?_
    let F := Scheme.Modules.sectionsFunctor U
    have hcomp := (Category.assoc (Functor.LaxMonoidal.μ F L.obj (L.tensorPowLeft O m).obj)
      (F.map (MonoidalCategoryStruct.tensorHom (𝟙 L.obj) φ.hom))
      (F.map (BraidedCategory.braiding L.obj (L.npow m).obj).hom)).symm.trans
      ((Functor.LaxMonoidal.μ_natural_assoc F (𝟙 L.obj) φ.hom
        (F.map (BraidedCategory.braiding L.obj (L.npow m).obj).hom)).symm.trans
        (congrArg (MonoidalCategoryStruct.tensorHom (F.map (𝟙 L.obj)) (F.map φ.hom) ≫ ·)
          (Functor.LaxBraided.braided (F := F) L.obj (L.npow m).obj)))
    have happ := ConcreteCategory.congr_hom hcomp (s ⊗ₜ t)
    change (F.map (BraidedCategory.braiding L.obj (L.npow m).obj).hom)
      ((F.map (MonoidalCategoryStruct.tensorHom (𝟙 L.obj) φ.hom))
        (Functor.LaxMonoidal.μ F L.obj (L.tensorPowLeft O m).obj (s ⊗ₜ t))) =
      (Functor.LaxMonoidal.μ F (L.npow m).obj L.obj)
        ((BraidedCategory.braiding (F.obj L.obj) (F.obj (L.npow m).obj)).hom
          ((MonoidalCategoryStruct.tensorHom (F.map (𝟙 L.obj)) (F.map φ.hom)) (s ⊗ₜ t))) at happ
    refine happ.trans ?_
    refine congrArg (Functor.LaxMonoidal.μ F (L.npow m).obj L.obj) ?_
    have h1 : (BraidedCategory.braiding (F.obj L.obj) (F.obj (L.npow m).obj)).hom
        ((MonoidalCategoryStruct.tensorHom (F.map (𝟙 L.obj)) (F.map φ.hom)) (s ⊗ₜ t)) =
        (φ.hom.app U t) ⊗ₜ s :=
      ModuleCat.MonoidalCategory.braiding_hom_apply (M := F.obj L.obj) (N := F.obj (L.npow m).obj)
        s (φ.hom.app U t)
    exact h1.trans (congrArg (· ⊗ₜ s) (tmulSection_trivial_one_eq_npowSection L U s m))

private def iterTmulLeft {X : Scheme.{u}} (L : InvertibleSheaf X) {M : InvertibleSheaf X} {k : ℕ} :
    (q : ℕ) → (U : X.Opens) → Γ(L.obj, U) → Γ((L.tensorPowLeft M k).obj, U) →
      Γ((L.tensorPowLeft M (k + q)).obj, U)
  | 0, _, _, w => w
  | q + 1, U, s, w => L.tmulSection (L.tensorPowLeft M (k + q)) U s (iterTmulLeft L q U s w)

private lemma map_iterTmulLeft {X : Scheme.{u}} (L : InvertibleSheaf X) {M : InvertibleSheaf X}
    {k : ℕ} : ∀ (q : ℕ) {U V : X.Opens} (j : V ⟶ U) (s : Γ(L.obj, U))
      (w : Γ((L.tensorPowLeft M k).obj, U)),
      (L.tensorPowLeft M (k + q)).obj.presheaf.map j.op (iterTmulLeft L q U s w) =
        iterTmulLeft L q V (L.obj.presheaf.map j.op s)
          ((L.tensorPowLeft M k).obj.presheaf.map j.op w)
  | 0, _, _, _, _, _ => rfl
  | q + 1, U, V, j, s, w => by
    change (InvertibleSheaf.tensorProduct L (L.tensorPowLeft M (k + q))).obj.presheaf.map j.op
      (L.tmulSection _ U s (iterTmulLeft L q U s w)) =
      L.tmulSection _ V (L.obj.presheaf.map j.op s) _
    rw [InvertibleSheaf.map_tmulSection, map_iterTmulLeft L q j s w]

private lemma iterTmulLeft_tensorPowLeftSection {X : Scheme.{u}} (L M : InvertibleSheaf X)
    {k : ℕ} : ∀ (q : ℕ) (U : X.Opens) (s : Γ(L.obj, U)) (t : Γ(M.obj, U)),
      iterTmulLeft L q U s (L.tensorPowLeftSection M k U s t) =
        L.tensorPowLeftSection M (k + q) U s t
  | 0, _, _, _ => rfl
  | q + 1, U, s, t => by
    dsimp only [iterTmulLeft]
    exact (congrArg (L.tmulSection (L.tensorPowLeft M (k + q)) U s)
      (iterTmulLeft_tensorPowLeftSection L M q U s t)).trans
      (InvertibleSheaf.tensorPowLeftSection_succ L M (k + q) U s t).symm

private lemma npow_ext_section_eq {X : Scheme.{u}} (L : InvertibleSheaf X) {k d : ℕ}
    {U : X.Opens} {s : Γ(L.obj, ⊤)} {g : Γ(X, U)}
    {u₀ : Γ((L.tensorPowLeft (InvertibleSheaf.trivial X) k).obj, ⊤)}
    (hu₀ : (L.tensorPowLeft (InvertibleSheaf.trivial X) k).obj.presheaf.map U.leTop.op u₀ =
      L.tensorPowLeftSection (InvertibleSheaf.trivial X) k U
        (L.obj.presheaf.map U.leTop.op s)
        (g • (InvertibleSheaf.trivialObjIsoUnit X).inv.app U (1 : Γ(X, U)))) :
    let t : Γ((L.npow (k + d)).obj, ⊤) :=
      (tensorPowLeftTrivialObjIsoNpowObj L (k + d)).hom.app ⊤ (iterTmulLeft L d ⊤ s u₀)
    (L.npow (k + d)).obj.presheaf.map U.leTop.op t =
      g • (L.npow (k + d)).obj.presheaf.map U.leTop.op (L.npowSection (k + d) ⊤ s) := by
  intro t
  let O := InvertibleSheaf.trivial X
  let φ := tensorPowLeftTrivialObjIsoNpowObj L (k + d)
  have hnat : (L.npow (k + d)).obj.presheaf.map U.leTop.op
      (φ.hom.app ⊤ (iterTmulLeft L d ⊤ s u₀)) =
      φ.hom.app U
        ((L.tensorPowLeft O (k + d)).obj.presheaf.map U.leTop.op (iterTmulLeft L d ⊤ s u₀)) :=
    (NatTrans.naturality_apply φ.hom.mapPresheaf U.leTop.op (iterTmulLeft L d ⊤ s u₀)).symm
  dsimp only [t]
  rw [hnat, map_iterTmulLeft L d U.leTop s u₀, hu₀, iterTmulLeft_tensorPowLeftSection,
    InvertibleSheaf.tensorPowLeftSection_smul_right, Scheme.Modules.Hom.app_smul,
    tmulSection_trivial_one_eq_npowSection, InvertibleSheaf.map_npowSection]

/-- **Serre--Grothendieck Theorem, Part (a)** ( (a), general
finite-index form): let $X$ be a quasi-compact $R$-scheme and let $\mathcal{L}$ be an invertible
$\mathcal{O}_X$-module admitting a finite family of global sections $(s_k)_{k \in \iota}$ whose
nonvanishing loci $X_{s_k}$ cover $X$, are affine opens, and have finitely generated coordinate
$R$-algebras $\Gamma(X, X_{s_k})$. Then there exists an integer $m \ge 1$ such that
$\mathcal{L}^{\otimes m}$ (`L.npow m`) is very ample over $R$. -/
theorem InvertibleSheaf.exists_npow_isVeryAmple_of_finite_cover (R : Type u) [CommRing R]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))] [CompactSpace X] (L : InvertibleSheaf X)
    {ι : Type*} [Finite ι] (s : ι → Γ(L.obj, ⊤))
    (hcov : ⨆ k : ι, L.obj.nonvanishingLocus (s k) = ⊤)
    (haff : ∀ k : ι, IsAffineOpen (L.obj.nonvanishingLocus (s k)))
    (hft : ∀ k : ι,
      ((X.baseRingToStructurePresheaf R).app (op (L.obj.nonvanishingLocus (s k)))).hom.FiniteType) :
    ∃ m : ℕ, 1 ≤ m ∧ (L.npow m).IsVeryAmple R := by
  classical
  cases nonempty_fintype ι
  have : QuasiSeparatedSpace X :=
    QuasiSeparatedSpace.of_isOpenCover (IsOpenCover.mk hcov)
      (fun k ↦ Scheme.Modules.isRetrocompact_nonvanishingLocus (s k))
      (fun k ↦ (haff k).isQuasiSeparated)
  let U (k : ι) : X.Opens := L.obj.nonvanishingLocus (s k)
  let alg (k : ι) : Algebra R Γ(X, U k) :=
    ((X.baseRingToStructurePresheaf R).app (op (U k))).hom.toAlgebra
  have hfg (k : ι) : ∃ G : Finset Γ(X, U k),
      @Algebra.adjoin R Γ(X, U k) _ _ (alg k) (G : Set Γ(X, U k)) = ⊤ := by
    let _ : Algebra R Γ(X, U k) := alg k
    have hftk : Algebra.FiniteType R Γ(X, U k) := RingHom.finiteType_algebraMap.mp (hft k)
    exact hftk.out
  choose G hG using hfg
  let O := InvertibleSheaf.trivial X
  let P := Σ k : ι, G k
  have hext (p : P) : ∃ (kp : ℕ) (_ : 1 ≤ kp) (u : Γ((L.tensorPowLeft O kp).obj, ⊤)),
      (L.tensorPowLeft O kp).obj.presheaf.map (U p.1).leTop.op u =
        L.tensorPowLeftSection O kp (U p.1) (L.obj.presheaf.map (U p.1).leTop.op (s p.1))
          (p.2.val • (InvertibleSheaf.trivialObjIsoUnit X).inv.app (U p.1) (1 : Γ(X, U p.1))) := by
    obtain ⟨kp, hkp, u, hu, -⟩ := L.exists_tensorPowLeftSection_nonvanishingLocus_eq O (s p.1)
      (p.2.val • (InvertibleSheaf.trivialObjIsoUnit X).inv.app (U p.1) (1 : Γ(X, U p.1)))
    exact ⟨kp, hkp, u, hu⟩
  choose kp hkp u₀ hu₀ using hext
  let m : ℕ := Finset.univ.sup kp + 1
  have hm_ge_one : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  have hm_pos : 0 < m := hm_ge_one
  have hkp_le (p : P) : kp p ≤ m :=
    (Finset.le_sup (f := kp) (Finset.mem_univ p)).trans (Nat.le_succ _)
  let extSec (p : P) : Γ((L.npow m).obj, ⊤) :=
    (Scheme.Modules.sectionsLinearEquiv
      (eqToIso (congrArg (fun q ↦ (L.npow q).obj) (Nat.add_sub_of_le (hkp_le p)))) ⊤)
      ((tensorPowLeftTrivialObjIsoNpowObj L (kp p + (m - kp p))).hom.app ⊤
        (iterTmulLeft L (m - kp p) ⊤ (s p.1) (u₀ p)))
  have hextSec_res (p : P) :
      (L.npow m).obj.presheaf.map (U p.1).leTop.op (extSec p) =
        p.2.val • (L.npow m).obj.presheaf.map (U p.1).leTop.op (L.npowSection m ⊤ (s p.1)) := by
    have hstep := npow_ext_section_eq L (d := m - kp p) (hu₀ p)
    have hq_eq : kp p + (m - kp p) = m := Nat.add_sub_of_le (hkp_le p)
    have hcast : ∀ (q₁ q₂ : ℕ) (hq : q₁ = q₂) (x : Γ((L.npow q₁).obj, ⊤)),
        (L.npow q₂).obj.presheaf.map (U p.1).leTop.op
          ((Scheme.Modules.sectionsLinearEquiv
            (eqToIso (congrArg (fun q ↦ (L.npow q).obj) hq)) ⊤) x) =
        (Scheme.Modules.sectionsLinearEquiv
          (eqToIso (congrArg (fun q ↦ (L.npow q).obj) hq)) (U p.1))
          ((L.npow q₁).obj.presheaf.map (U p.1).leTop.op x) := by
      rintro q₁ _ rfl x; simp
    have hcast_npow : ∀ (q₁ q₂ : ℕ) (hq : q₁ = q₂),
        (Scheme.Modules.sectionsLinearEquiv
          (eqToIso (congrArg (fun q ↦ (L.npow q).obj) hq)) (U p.1))
          ((L.npow q₁).obj.presheaf.map (U p.1).leTop.op (L.npowSection q₁ ⊤ (s p.1))) =
        (L.npow q₂).obj.presheaf.map (U p.1).leTop.op (L.npowSection q₂ ⊤ (s p.1)) := by
      rintro q₁ _ rfl; simp
    dsimp only [extSec]
    rw [hcast _ _ hq_eq, hstep, map_smul, hcast_npow _ _ hq_eq]
  let idxType := Option (ι ⊕ P)
  let eIdx : idxType ≃ Fin (Fintype.card (ι ⊕ P) + 1) :=
    (Equiv.optionCongr (Fintype.equivFin (ι ⊕ P))).trans (finSuccEquiv (Fintype.card (ι ⊕ P))).symm
  let N : ℕ := Fintype.card (ι ⊕ P)
  let fam : Fin (N + 1) → Γ((L.npow m).obj, ⊤) := fun a ↦
    match eIdx.symm a with
    | none => 0
    | some (Sum.inl k) => L.npowSection m ⊤ (s k)
    | some (Sum.inr p) => extSec p
  have hfam_inl (k : ι) : fam (eIdx (some (Sum.inl k))) = L.npowSection m ⊤ (s k) := by
    simp [fam]
  have hfam_inr (p : P) : fam (eIdx (some (Sum.inr p))) = extSec p := by
    simp [fam]
  have hfam_gen : (L.npow m).IsGeneratingSectionFamily fam := by
    rw [InvertibleSheaf.isGeneratingSectionFamily_iff, eq_top_iff]
    refine hcov.symm.le.trans (iSup_le fun k ↦ (le_of_eq ?_).trans
      (le_iSup (fun a ↦ (L.npow m).obj.nonvanishingLocus (fam a)) (eIdx (some (Sum.inl k)))))
    rw [hfam_inl, InvertibleSheaf.nonvanishingLocus_npowSection_of_pos L hm_pos]
  let fProj := (L.npow m).toProjectiveSpace R fam hfam_gen
  have hImm : IsImmersion fProj := by
    have hpre_k (k : ι) : fProj ⁻¹ᵁ projectiveSpaceBasicOpen R N (eIdx (some (Sum.inl k))) =
        U k := by
      rw [InvertibleSheaf.toProjectiveSpace_preimage_basicOpen, hfam_inl,
        InvertibleSheaf.nonvanishingLocus_npowSection_of_pos L hm_pos]
    refine isImmersion_of_iSup_preimage_eq_top fProj
      (fun k : ι ↦ projectiveSpaceBasicOpen R N (eIdx (some (Sum.inl k))))
      (by simp only [hpre_k]; exact hcov) fun k ↦ ?_
    let a₀ := eIdx (some (Sum.inl k))
    have hUk_eq : (L.npow m).obj.nonvanishingLocus (fam a₀) = U k := by
      rw [hfam_inl, InvertibleSheaf.nonvanishingLocus_npowSection_of_pos L hm_pos]
    refine isClosedImmersion_morphismRestrict_of_resLE fProj
      (projectiveSpaceBasicOpen R N a₀) ((L.npow m).obj.nonvanishingLocus (fam a₀))
      ((L.npow m).toProjectiveSpace_preimage_basicOpen fam hfam_gen a₀)
      (InvertibleSheaf.isClosedImmersion_resLE_toProjectiveSpace_of_surjective (R := R) (L.npow m)
        fam hfam_gen a₀ (by rw [hUk_eq]; exact haff k) ?_)
    -- Surjectivity of `projectiveSpaceChartHom R (L.npow m) fam a₀` onto `Γ(X, X_{fam a₀})`
    let Uk' := (L.npow m).obj.nonvanishingLocus (fam a₀)
    let _ : Algebra R Γ(X, U k) := alg k
    let _ : Algebra R Γ(X, Uk') :=
      ((X.baseRingToStructurePresheaf R).app (op Uk')).hom.toAlgebra
    let chartAlg : MvPolynomial (Fin N) R →ₐ[R] Γ(X, Uk') :=
      MvPolynomial.aeval (fun j : Fin N ↦
        (L.npow m).sectionRatio (fun x ↦ x) (fam a₀) (fam (a₀.succAbove j)))
    let ρ : Γ(X, U k) →ₐ[R] Γ(X, Uk') :=
      { toRingHom := (X.presheaf.map (eqToHom hUk_eq).op).hom
        commutes' := fun r ↦
          (ConcreteCategory.congr_hom
            ((X.baseRingToStructurePresheaf R).naturality (eqToHom hUk_eq).op) r).symm }
    have hρ_surj : Function.Surjective ρ := fun y ↦
      ⟨X.presheaf.map (eqToHom hUk_eq.symm).op y, by
        change X.presheaf.map (eqToHom hUk_eq).op
          (X.presheaf.map (eqToHom hUk_eq.symm).op y) = y
        rw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp, ← op_comp, eqToHom_trans,
          eqToHom_refl, op_id, X.presheaf.map_id, ConcreteCategory.id_apply]⟩
    have hgen_hit (g : G k) : ρ g.val ∈ chartAlg.range := by
      let p : P := ⟨k, g⟩
      let a₁ := eIdx (some (Sum.inr p))
      have ha₁_ne : a₁ ≠ a₀ := fun h ↦ by
        have h' := eIdx.injective h
        cases h'
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq ha₁_ne
      refine ⟨MvPolynomial.X j, ?_⟩
      change chartAlg (MvPolynomial.X j) = ρ g.val
      rw [MvPolynomial.aeval_X, hj, hfam_inr]
      symm
      refine ((L.npow m).eq_sectionRatio_iff (fun x ↦ x) (fam a₀) (extSec p) (ρ g.val)).mpr ?_
      rw [InvertibleSheaf.sectionOnNonvanishing_def, InvertibleSheaf.sectionOnNonvanishing_def]
      have hres_eq (w : Γ((L.npow m).obj, ⊤)) :
          (L.npow m).obj.presheaf.map Uk'.leTop.op w =
            (L.npow m).obj.presheaf.map (eqToHom hUk_eq).op
              ((L.npow m).obj.presheaf.map (U k).leTop.op w) := by
        rw [← Functor.map_comp_apply, ← op_comp, Subsingleton.elim (_ ≫ _) _]
      rw [hres_eq (fam a₀), hres_eq (extSec p), hextSec_res p, (L.npow m).obj.map_smul]
      exact congrArg (ρ g.val • ·)
        (congrArg ((L.npow m).obj.presheaf.map (eqToHom hUk_eq).op)
          (congrArg ((L.npow m).obj.presheaf.map (U k).leTop.op) (hfam_inl k)))
    have hsub : Algebra.adjoin R (ρ '' (G k : Set Γ(X, U k))) ≤ chartAlg.range :=
      Algebra.adjoin_le <| by
        rintro _ ⟨x, hx, rfl⟩; exact hgen_hit ⟨x, hx⟩
    have htop_Uk' : Algebra.adjoin R (ρ '' (G k : Set Γ(X, U k))) = ⊤ := by
      rw [← AlgHom.map_adjoin, hG k, Algebra.map_top]
      exact top_unique fun y _ ↦ hρ_surj y
    intro y
    have hy : y ∈ chartAlg.range := hsub (htop_Uk'.symm ▸ Algebra.mem_top)
    obtain ⟨Q, hQ⟩ := hy
    refine ⟨Q, ?_⟩
    rw [InvertibleSheaf.projectiveSpaceChartHom_def]
    exact hQ
  exact ⟨m, hm_ge_one, (InvertibleSheaf.isVeryAmple_iff_exists_isImmersion_toProjectiveSpace R).mpr
    ⟨N, fam, hfam_gen, hImm⟩⟩

/-- `Fin r`-indexed specialization of `exists_npow_isVeryAmple_of_finite_cover`, matching the
presentation $X_{s_1}, \dots, X_{s_r}$ of (a). -/
theorem InvertibleSheaf.exists_npow_isVeryAmple_of_fin_cover (R : Type u) [CommRing R]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))] [CompactSpace X] (L : InvertibleSheaf X)
    {r : ℕ} (s : Fin r → Γ(L.obj, ⊤))
    (hcov : ⨆ k : Fin r, L.obj.nonvanishingLocus (s k) = ⊤)
    (haff : ∀ k : Fin r, IsAffineOpen (L.obj.nonvanishingLocus (s k)))
    (hft : ∀ k : Fin r,
      ((X.baseRingToStructurePresheaf R).app (op (L.obj.nonvanishingLocus (s k)))).hom.FiniteType) :
    ∃ m : ℕ, 1 ≤ m ∧ (L.npow m).IsVeryAmple R :=
  L.exists_npow_isVeryAmple_of_finite_cover R s hcov haff hft

end SerreGrothendieckPartA

/-! ### Serre--Grothendieck Part (b): asymptotic very ampleness and (quasi-)projectivity -/

section SerreGrothendieckPartB

private lemma finiteType_baseRingToStructurePresheaf_of_isAffineOpen (R : Type u) [CommRing R]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))] [LocallyOfFiniteType (X ↘ Spec (.of R))]
    {U : X.Opens} (hU : IsAffineOpen U) :
    ((X.baseRingToStructurePresheaf R).app (op U)).hom.FiniteType := by
  rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.hom_comp]
  exact ((X ↘ Spec (.of R)).finiteType_appLE (isAffineOpen_top _) hU le_top).comp
    (RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv.surjective)

section AmpleEquivAndAsymptotic

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]

/-- **Asymptotic very ampleness for ample Picard classes**
( (b)): if $p: X \to \mathrm{Spec}\,R$ is locally of finite
type and $a \in \mathrm{Pic}(X)$ is ample, then there exists an integer $N \ge 1$ such that $a^n$
is very ample over $R$ for **every** integer $n \ge N$. -/
theorem LineBundleClass.IsAmple.exists_forall_ge_pow_isVeryAmple
    [LocallyOfFiniteType (X ↘ Spec (.of R))] {a : LineBundleClass X} (ha : a.IsAmple) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, (a ^ n).IsVeryAmple R := by
  have _ : CompactSpace X := ha.compactSpace
  obtain ⟨M₀, hM₀, hgen⟩ := ha.exists_forall_ge_isGloballyGenerated (InvertibleSheaf.trivial X)
  obtain ⟨L_d, hL_d⟩ := LineBundleClass.mk_surjective (a ^ M₀)
  have hcov_aff := (hgen M₀ le_rfl L_d (by rw [LineBundleClass.mk_trivial, mul_one, hL_d])).2
  classical
  choose sec hsec_mem hsec_aff using hcov_aff
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ (L_d.obj.nonvanishingLocus (sec x) : Set X))
    (fun x ↦ (L_d.obj.nonvanishingLocus (sec x)).isOpen)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hsec_mem x⟩)
  have hFcov : ⨆ z : F, L_d.obj.nonvanishingLocus (sec z.val) = ⊤ :=
    top_unique fun x _ ↦ by
      obtain ⟨z, hzF, hxz⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
      exact Opens.mem_iSup.mpr ⟨⟨z, hzF⟩, hxz⟩
  obtain ⟨m₀, hm₀, hm₀_va⟩ := L_d.exists_npow_isVeryAmple_of_finite_cover R
    (fun z : F ↦ sec z.val) hFcov (fun z ↦ hsec_aff z.val)
    (fun z ↦ finiteType_baseRingToStructurePresheaf_of_isAffineOpen R (hsec_aff z.val))
  have hva_base : (a ^ (M₀ * m₀)).IsVeryAmple R := by
    have hclass : LineBundleClass.mk (L_d.npow m₀) = a ^ (M₀ * m₀) := by
      rw [InvertibleSheaf.mk_npow, hL_d, ← pow_mul]
    exact hclass ▸ LineBundleClass.isVeryAmple_mk_iff.mpr hm₀_va
  refine ⟨M₀ * m₀ + M₀, by omega, fun n hn ↦ ?_⟩
  let q : ℕ := n - M₀ * m₀
  have hq : M₀ ≤ q := by omega
  obtain ⟨G, hG⟩ := LineBundleClass.mk_surjective (a ^ q)
  have hG_gg : G.IsGloballyGenerated :=
    (hgen q hq G (by rw [LineBundleClass.mk_trivial, mul_one, hG])).1
  have hn_eq : n = M₀ * m₀ + q := by omega
  rw [hn_eq, pow_add, ← hG]
  exact hva_base.mul_of_isGloballyGenerated hG_gg

/-- Invertible-sheaf form of `LineBundleClass.IsAmple.exists_forall_ge_pow_isVeryAmple`: if
$X \to \mathrm{Spec}\,R$ is locally of finite type and $\mathcal{L}$ is ample on $X$, there exists
$N \ge 1$ such that $\mathcal{L}^{\otimes n}$ is very ample over $R$ for every $n \ge N$. -/
theorem InvertibleSheaf.IsAmple.exists_forall_ge_npow_isVeryAmple
    [LocallyOfFiniteType (X ↘ Spec (.of R))] {L : InvertibleSheaf X} (hL : L.IsAmple) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, (L.npow n).IsVeryAmple R := by
  obtain ⟨N, hN, hpow⟩ := (InvertibleSheaf.isAmple_iff.mp hL).exists_forall_ge_pow_isVeryAmple R
  refine ⟨N, hN, fun n hn ↦ ?_⟩
  rw [← LineBundleClass.isVeryAmple_mk_iff, InvertibleSheaf.mk_npow]
  exact hpow n hn

/-- **Serre--Grothendieck Equivalence** ( (b), unconditional
base ring): when $X \to \mathrm{Spec}\,R$ is locally of finite type, $a \in \mathrm{Pic}(X)$ is
ample if and only if $X$ is quasi-compact and some positive power $a^m$ ($m \ge 1$) is very ample
over $R$. -/
theorem LineBundleClass.isAmple_iff_compactSpace_and_exists_pow_isVeryAmple
    [LocallyOfFiniteType (X ↘ Spec (.of R))] (a : LineBundleClass X) :
    a.IsAmple ↔ CompactSpace X ∧ ∃ m : ℕ, 1 ≤ m ∧ (a ^ m).IsVeryAmple R := by
  constructor
  · intro ha
    obtain ⟨N, hN, hpow⟩ := ha.exists_forall_ge_pow_isVeryAmple R
    exact ⟨ha.compactSpace, N, hN, hpow N le_rfl⟩
  · rintro ⟨_, m, hm, hva⟩
    exact LineBundleClass.IsAmple.of_pow hm hva.isAmple

/-- On a quasi-compact scheme $X$ locally of finite type over $R$, a Picard class $a \in
\mathrm{Pic}(X)$ is ample if and only if some positive power $a^m$ ($m \ge 1$) is very ample over
$R$ ( (b)). -/
theorem LineBundleClass.isAmple_iff_exists_pow_isVeryAmple [CompactSpace X]
    [LocallyOfFiniteType (X ↘ Spec (.of R))] (a : LineBundleClass X) :
    a.IsAmple ↔ ∃ m : ℕ, 1 ≤ m ∧ (a ^ m).IsVeryAmple R := by
  rw [isAmple_iff_compactSpace_and_exists_pow_isVeryAmple R]
  exact ⟨fun ⟨_, hex⟩ ↦ hex, fun hex ↦ ⟨inferInstance, hex⟩⟩

/-- Conjunction phrasing of `LineBundleClass.isAmple_iff_exists_pow_isVeryAmple` on a
quasi-compact scheme $X$ locally of finite type over $R$. -/
theorem LineBundleClass.compactSpace_and_isAmple_iff_exists_pow_isVeryAmple [CompactSpace X]
    [LocallyOfFiniteType (X ↘ Spec (.of R))] (a : LineBundleClass X) :
    (CompactSpace X ∧ a.IsAmple) ↔ ∃ m : ℕ, 1 ≤ m ∧ (a ^ m).IsVeryAmple R := by
  rw [and_iff_right (inferInstance : CompactSpace X)]
  exact isAmple_iff_exists_pow_isVeryAmple R a

/-- Over a Noetherian ring $R$, any immersion into $\mathbb{P}^n_R$ automatically has quasi-compact
source (since $\mathbb{P}^n_R$ is Noetherian), so for $X$ locally of finite type over $R$ the
equivalence `(CompactSpace X ∧ a.IsAmple) ↔ ∃ m ≥ 1, (a ^ m).IsVeryAmple R` holds with no prior
compactness assumption on $X$. -/
theorem LineBundleClass.compactSpace_and_isAmple_iff_exists_pow_isVeryAmple_of_isNoetherianRing
    [IsNoetherianRing R] [LocallyOfFiniteType (X ↘ Spec (.of R))] (a : LineBundleClass X) :
    (CompactSpace X ∧ a.IsAmple) ↔ ∃ m : ℕ, 1 ≤ m ∧ (a ^ m).IsVeryAmple R := by
  rw [and_iff_right_of_imp LineBundleClass.IsAmple.compactSpace,
    isAmple_iff_compactSpace_and_exists_pow_isVeryAmple R]
  refine ⟨fun ⟨_, hex⟩ ↦ hex, fun hex ↦ ⟨?_, hex⟩⟩
  obtain ⟨m, -, n, i, _, _, -⟩ := hex
  have : IsNoetherian (Spec (.of R)) := inferInstance
  have : IsNoetherian (projectiveSpace R n) :=
    isNoetherian_of_finiteType (projectiveSpace R n ↘ Spec (.of R))
  have : TopologicalSpace.NoetherianSpace X := i.isEmbedding.toIsInducing.noetherianSpace
  exact inferInstance

/-- Invertible-sheaf form of `LineBundleClass.isAmple_iff_exists_pow_isVeryAmple`: on a
quasi-compact scheme $X$ locally of finite type over $R$, an invertible sheaf $\mathcal{L}$ is
ample if and only if some positive power $\mathcal{L}^{\otimes m}$ ($m \ge 1$) is very ample over
$R$. -/
theorem InvertibleSheaf.isAmple_iff_exists_npow_isVeryAmple [CompactSpace X]
    [LocallyOfFiniteType (X ↘ Spec (.of R))] (L : InvertibleSheaf X) :
    L.IsAmple ↔ ∃ m : ℕ, 1 ≤ m ∧ (L.npow m).IsVeryAmple R := by
  rw [InvertibleSheaf.isAmple_iff, LineBundleClass.isAmple_iff_exists_pow_isVeryAmple R]
  refine exists_congr fun m ↦ and_congr_right fun _ ↦ ?_
  rw [← InvertibleSheaf.mk_npow, LineBundleClass.isVeryAmple_mk_iff]

end AmpleEquivAndAsymptotic

/-! ### Quasi-projectivity and projectivity consequences -/

section MorphismConsequences

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]

/-- On a quasi-compact $R$-scheme $X$, existence of any very ample Picard class over $R$ implies
that the structure morphism $X \to \mathrm{Spec}\,R$ is quasi-projective
( (b)). -/
theorem LineBundleClass.IsVeryAmple.isQuasiProjective_over [CompactSpace X] {a : LineBundleClass X}
    (ha : a.IsVeryAmple R) : IsQuasiProjective (X ↘ Spec (.of R)) := by
  obtain ⟨n, i, _, _, -⟩ := ha
  have hqc : QuasiCompact (i ≫ (projectiveSpace R n ↘ Spec (.of R))) := by
    rw [comp_over i (Spec (.of R))]
    exact (quasiCompact_iff_compactSpace _).mpr inferInstance
  have : QuasiCompact i := QuasiCompact.of_comp i (projectiveSpace R n ↘ Spec (.of R))
  have : IsProjective (projectiveSpace R n ↘ Spec (.of R)) := inferInstance
  rw [← comp_over i (Spec (.of R))]
  exact IsQuasiProjective.comp_immersion i (projectiveSpace R n ↘ Spec (.of R))

/-- On a proper $R$-scheme $X$, existence of any very ample Picard class over $R$ implies that the
structure morphism $X \to \mathrm{Spec}\,R$ is projective
( (b)). -/
theorem LineBundleClass.IsVeryAmple.isProjective_over [IsProper (X ↘ Spec (.of R))]
    {a : LineBundleClass X} (ha : a.IsVeryAmple R) : IsProjective (X ↘ Spec (.of R)) := by
  obtain ⟨n, i, _, _, -⟩ := (LineBundleClass.isVeryAmple_iff_exists_isClosedImmersion R).mp ha
  have : IsProjective (projectiveSpace R n ↘ Spec (.of R)) := inferInstance
  rw [← comp_over i (Spec (.of R))]
  exact IsProjective.comp_closedImmersion i (projectiveSpace R n ↘ Spec (.of R))

/-- On a proper $R$-scheme $X$, existence of a very ample Picard class over $R$ implies
`X.IsProjectiveOver R`. -/
theorem LineBundleClass.IsVeryAmple.isProjectiveOver [IsProper (X ↘ Spec (.of R))]
    {a : LineBundleClass X} (ha : a.IsVeryAmple R) : X.IsProjectiveOver R := by
  have := ha.isProjective_over
  exact IsProjective.isProjectiveOver R X

/-- **Quasi-projectivity from ampleness** ( (b)): if
$p: X \to \mathrm{Spec}\,R$ is locally of finite type and $X$ carries an ample Picard class $a$,
then $p$ is quasi-projective. -/
theorem LineBundleClass.IsAmple.isQuasiProjective_over [LocallyOfFiniteType (X ↘ Spec (.of R))]
    {a : LineBundleClass X} (ha : a.IsAmple) : IsQuasiProjective (X ↘ Spec (.of R)) := by
  have _ : CompactSpace X := ha.compactSpace
  obtain ⟨N, -, hpow⟩ := ha.exists_forall_ge_pow_isVeryAmple R
  exact (hpow N le_rfl).isQuasiProjective_over

/-- **Projectivity from ampleness and properness** ( (b)):
if $p: X \to \mathrm{Spec}\,R$ is proper and $X$ carries an ample Picard class $a$, then $p$ is
projective (`IsProjective (X ↘ Spec (.of R))`). -/
theorem LineBundleClass.IsAmple.isProjective_over [IsProper (X ↘ Spec (.of R))]
    {a : LineBundleClass X} (ha : a.IsAmple) : IsProjective (X ↘ Spec (.of R)) := by
  obtain ⟨N, -, hpow⟩ := ha.exists_forall_ge_pow_isVeryAmple R
  exact (hpow N le_rfl).isProjective_over

/-- `Scheme.IsProjectiveOver` form of `LineBundleClass.IsAmple.isProjective_over`: any proper
$R$-scheme admitting an ample Picard class is projective over $R$. -/
theorem LineBundleClass.IsAmple.isProjectiveOver [IsProper (X ↘ Spec (.of R))]
    {a : LineBundleClass X} (ha : a.IsAmple) : X.IsProjectiveOver R :=
  Scheme.IsProjectiveOver.of_isAmple R ha

end MorphismConsequences

end SerreGrothendieckPartB

/-! ### Domain-authentic nontriviality witness -/

section Witnesses

/-- Active `[Nontrivial]` witness for the Serre--Grothendieck theorem on `ℙ¹_ℚ`:
`projectiveLine ℚ` is nontrivial and projective over `ℚ`, and carries an ample Picard class
`a` for which there exists `N ≥ 1` such that `a ^ n` is very ample over `ℚ` for all `n ≥ N`. -/
theorem exists_nontrivial_projective_and_forall_ge_pow_isVeryAmple_rat :
    Nontrivial (projectiveLine ℚ) ∧ (projectiveLine ℚ).IsProjectiveOver ℚ ∧
      ∃ a : LineBundleClass (projectiveLine ℚ),
        a.IsAmple ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, (a ^ n).IsVeryAmple ℚ := by
  have ha : (LineBundleClass.mk
      ⟨Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) 1,
        inferInstance⟩ : LineBundleClass (projectiveLine ℚ)).IsAmple :=
    projectiveLine.isAmple_twistingSheaf_one ℚ
  exact ⟨nontrivial_projectiveLine ℚ, Scheme.IsProjectiveOver.of_isAmple ℚ ha, _, ha,
    ha.exists_forall_ge_pow_isVeryAmple ℚ⟩

end Witnesses

end TauCeti.AlgebraicGeometry

end
