module

public import PaperLib.Geometry.Contact.AlmostContactMetric
public import PaperLib.Geometry.Contact.SasakianSphere
public import TauCeti.Geometry.Manifold.Riemannian.Killing.Basic

import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Prod

/-!
# Sasakian, Contact Metric, and K-Contact Manifolds

Fundamental `2`-form `Φ`, contact metric structures (`dη = Φ`), the cone Nijenhuis tensor `N_J`
on `M × ℝ` with Blair's tensors `N^(2), N^(3), N^(4)` and normality equivalence, Sasakian
manifolds and their covariant-derivative characterization, `K`-contact manifolds (`∇ξ = -φ`),
positive witnesses on odd spheres, and negative witnesses on flat `ℝ³`.

## Main declarations
- `AlmostContactMetricStructure.fundamentalForm`, `extDerivEta`, `IsContactMetric`,
  `isContactMetric_iff_twoDEta`
- `AlmostContactMetricStructure.coneNijenhuis`, `nijenhuisTwo`, `nijenhuisThree`, `nijenhuisFour`,
  `IsNormal.nijenhuisTwo_eq_zero`, `IsNormal.nijenhuisThree_eq_zero`,
  `IsNormal.nijenhuisFour_eq_zero`, `isNormal_iff_coneNijenhuis_eq_zero`
- `AlmostContactMetricStructure.IsSasakian`, `isSasakian_iff_isAlphaSasakian_one`,
  `isSasakian_iff_covDerivPhi`, `IsSasakian.covDerivPhi_eq`, `IsSasakian.covDeriv_ξ`,
  `IsSasakian.covDerivEta_eq`
- `AlmostContactMetricStructure.IsKContact`, `IsContactMetric.isKContact_iff_covDeriv_ξ`,
  `IsSasakian.isKContact`
- `isSasakian_stdSphereSasakianStructure`, `isContactMetric_stdSphereSasakianStructure`,
  `isKContact_stdSphereSasakianStructure`, `not_isContactMetric_standardCosymplecticR3`,
  `not_isSasakian_standardCosymplecticR3`, `not_isKContact_standardCosymplecticR3`
-/

public section

open Bundle CovariantDerivative VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

section ConeHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private def mkCone {p : M × ℝ} (u : TangentSpace I p.1) (t : ℝ) :
    TangentSpace (I.prod 𝓘(ℝ)) p := (u, t)

private def horizLift (X : Π x : M, TangentSpace I x) :
    Π p : M × ℝ, TangentSpace (I.prod 𝓘(ℝ)) p :=
  prodVectorField X (0 : Π y : ℝ, TangentSpace 𝓘(ℝ) y)

private def oneVecR : Π y : ℝ, TangentSpace 𝓘(ℝ) y := fun _ ↦ (1 : ℝ)

private def vertLift : Π p : M × ℝ, TangentSpace (I.prod 𝓘(ℝ)) p :=
  prodVectorField (0 : Π x : M, TangentSpace I x) oneVecR

private theorem mkCone_add {p : M × ℝ} (u₁ u₂ : TangentSpace I p.1) (t₁ t₂ : ℝ) :
    mkCone (I := I) (p := p) u₁ t₁ + mkCone u₂ t₂ = mkCone (u₁ + u₂) (t₁ + t₂) := rfl

private theorem mkCone_sub {p : M × ℝ} (u₁ u₂ : TangentSpace I p.1) (t₁ t₂ : ℝ) :
    mkCone (I := I) (p := p) u₁ t₁ - mkCone u₂ t₂ = mkCone (u₁ - u₂) (t₁ - t₂) := rfl

private theorem mkCone_neg {p : M × ℝ} (u : TangentSpace I p.1) (t : ℝ) :
    -mkCone (I := I) (p := p) u t = mkCone (-u) (-t) := rfl

private theorem mkCone_smul {p : M × ℝ} (c : ℝ) (u : TangentSpace I p.1) (t : ℝ) :
    c • mkCone (I := I) (p := p) u t = mkCone (c • u) (c * t) := rfl

private theorem mkCone_zero {p : M × ℝ} : mkCone (I := I) (p := p) 0 0 = 0 := rfl

private theorem horizLift_eq_mkCone (X : Π x : M, TangentSpace I x) (p : M × ℝ) :
    horizLift X p = mkCone (X p.1) 0 :=
  Prod.ext (prodVectorField_fst _ _ p) (prodVectorField_snd _ _ p)

private theorem vertLift_eq_mkCone (p : M × ℝ) : vertLift (I := I) (M := M) p = mkCone 0 1 :=
  Prod.ext (prodVectorField_fst _ _ p) (prodVectorField_snd _ _ p)

private theorem mlieBracket_vertLift_self (p : M × ℝ) :
    mlieBracket (I.prod 𝓘(ℝ)) (vertLift (I := I) (M := M)) vertLift p = 0 := by
  have hs := mlieBracket_swap_apply (I := I.prod 𝓘(ℝ)) (V := vertLift (I := I) (M := M))
    (W := vertLift) (x := p)
  linear_combination (norm := module) (2⁻¹ : ℝ) • hs

private theorem mvfderiv_comp_fst_vertLift (g : M → ℝ) (p : M × ℝ) :
    mvfderiv (I.prod 𝓘(ℝ)) (fun q : M × ℝ ↦ g q.1) p (vertLift p) = 0 := by
  change mvfderiv (I.prod 𝓘(ℝ)) (g ∘ Prod.fst) p (vertLift p) = 0
  rw [TauCeti.mvfderiv_comp_fst_apply, vertLift_eq_mkCone]; exact map_zero (mvfderiv I g p.1)

private theorem mvfderiv_comp_fst_horizLift (g : M → ℝ) (W : Π x : M, TangentSpace I x)
    (p : M × ℝ) : mvfderiv (I.prod 𝓘(ℝ)) (fun q : M × ℝ ↦ g q.1) p (horizLift W p) =
      mvfderiv I g p.1 (W p.1) := by
  change mvfderiv (I.prod 𝓘(ℝ)) (g ∘ Prod.fst) p (horizLift W p) = _
  rw [TauCeti.mvfderiv_comp_fst_apply, horizLift, prodVectorField_fst]

section Smooth
variable [IsManifold I ∞ M]

private theorem contMDiff_horizLift {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% (horizLift X)) :=
  contMDiff_prodVectorField hX (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ)))

private theorem contMDiff_vertLift : CMDiff ∞ (T% (vertLift (I := I) (M := M))) :=
  contMDiff_prodVectorField (contMDiff_zeroSection ℝ (TangentSpace I))
    ((contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞) (V := oneVecR)).2 contDiff_const)

private theorem mdiffAt_zero_R (t : ℝ) : MDiffAt (T% (0 : Π y : ℝ, TangentSpace 𝓘(ℝ) y)) t :=
  (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ))).mdifferentiableAt one_ne_zero

private theorem mdiffAt_one_R (t : ℝ) : MDiffAt (T% oneVecR) t :=
  ((contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞) (V := oneVecR)).2
    contDiff_const).contMDiffAt.mdifferentiableAt (by simp)

private theorem mlieBracket_horizLift_vertLift [CompleteSpace E] {W : Π x : M, TangentSpace I x}
    {p : M × ℝ} (hW : MDiffAt (T% W) p.1) :
    mlieBracket (I.prod 𝓘(ℝ)) (horizLift W) vertLift p = 0 := by
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  exact mlieBracket_prodVectorField_horizontal_vertical hW (mdiffAt_one_R p.2)

private theorem mlieBracket_vertLift_horizLift [CompleteSpace E] {W : Π x : M, TangentSpace I x}
    {p : M × ℝ} (hW : MDiffAt (T% W) p.1) :
    mlieBracket (I.prod 𝓘(ℝ)) vertLift (horizLift W) p = 0 := by
  rw [mlieBracket_swap_apply, mlieBracket_horizLift_vertLift hW, neg_zero]

private theorem mlieBracket_horizLift_horizLift [CompleteSpace E]
    {V W : Π x : M, TangentSpace I x} {p : M × ℝ} (hV : MDiffAt (T% V) p.1)
    (hW : MDiffAt (T% W) p.1) : mlieBracket (I.prod 𝓘(ℝ)) (horizLift V) (horizLift W) p =
      mkCone (mlieBracket I V W p.1) 0 := by
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  rw [horizLift, horizLift,
    mlieBracket_prodVectorField hV hW (mdiffAt_zero_R p.2) (mdiffAt_zero_R p.2),
    mlieBracket_zero_left]
  exact Prod.ext (prodVectorField_fst _ _ p) (prodVectorField_snd _ _ p)

private theorem mdifferentiableAt_sum_section {ι : Type*} (s : Finset ι)
    {W : ι → Π q : M × ℝ, TangentSpace (I.prod 𝓘(ℝ)) q} {p : M × ℝ}
    (hW : ∀ i ∈ s, MDiffAt (T% (W i)) p) : MDiffAt (T% (∑ i ∈ s, W i)) p := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact (contMDiff_zeroSection ℝ _).mdifferentiableAt one_ne_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact mdifferentiableAt_add_section (hW a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hW i (Finset.mem_insert_of_mem hi))

private theorem exists_local_decomp_prod [FiniteDimensional ℝ E] [T2Space M]
    {U : Π q : M × ℝ, TangentSpace (I.prod 𝓘(ℝ)) q} {p : M × ℝ} (hU : MDiffAt (T% U) p) :
    ∃ (F : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y)
      (f : Fin (Module.finrank ℝ E) → M × ℝ → ℝ) (g : M × ℝ → ℝ),
      (∀ i, CMDiff ∞ (T% (F i))) ∧ (∀ i, MDiffAt (f i) p) ∧ MDiffAt g p ∧
      U =ᶠ[𝓝 p] (((∑ i, f i • horizLift (F i)) + g • vertLift :
        Π q : M × ℝ, TangentSpace (I.prod 𝓘(ℝ)) q)) := by
  let e := trivializationAt E (TangentSpace I) p.1; let b := Module.finBasis ℝ E
  have hx : p.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p.1
  obtain ⟨F, hF, hFeq⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) b le_rfl hx
  have hprod : MDiffAt (fun q ↦ equivTangentBundleProd I M 𝓘(ℝ) ℝ (T% U q)) p :=
    ((contMDiff_equivTangentBundleProd (I := I) (M := M) (I' := 𝓘(ℝ)) (M' := ℝ)
      (n := 1)).mdifferentiable one_ne_zero _).comp p hU
  have he_diff : MDiffAt (fun q ↦ (e (equivTangentBundleProd I M 𝓘(ℝ) ℝ (T% U q)).1).2) p :=
    MDifferentiableAt.comp (g := fun v : TotalSpace E (TangentSpace I) ↦ (e v).2) p
      ((Bundle.TotalSpace.contMDiffAt_trivializationAt_snd (IB := I) (n := 1)
        (equivTangentBundleProd I M 𝓘(ℝ) ℝ (T% U p)).1).mdifferentiableAt one_ne_zero)
      (mdifferentiableAt_fst.comp p hprod)
  let f : Fin (Module.finrank ℝ E) → M × ℝ → ℝ :=
    fun i q ↦ b.repr (e (equivTangentBundleProd I M 𝓘(ℝ) ℝ (T% U q)).1).2 i
  let g : M × ℝ → ℝ := fun q ↦ ((equivTangentBundleProd I M 𝓘(ℝ) ℝ (T% U q)).2).snd
  refine ⟨F, f, g, hF,
    fun i ↦ ((b.coord i).toContinuousLinearMap.contMDiff.mdifferentiable one_ne_zero _).comp p
      he_diff,
    ((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ) (n := 1)).mdifferentiable
      one_ne_zero _).comp p (mdifferentiableAt_snd.comp p hprod), ?_⟩
  have hbase : ∀ᶠ q : M × ℝ in 𝓝 p, q.1 ∈ e.baseSet :=
    continuousAt_fst.eventually (e.open_baseSet.mem_nhds hx)
  have hFeq' : ∀ᶠ q : M × ℝ in 𝓝 p, ∀ i, F i q.1 = e.localFrame b i q.1 :=
    continuousAt_fst.eventually hFeq
  filter_upwards [hbase, hFeq'] with q hq hFq
  have hsum_mk : ∀ s : Finset (Fin (Module.finrank ℝ E)),
      (∑ i ∈ s, (f i • horizLift (F i)) q) = mkCone (∑ i ∈ s, f i q • F i q.1) 0 := by
    intro s; classical
    induction s using Finset.induction with
    | empty => simp [mkCone_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
      change f a q • horizLift (F a) q + _ = _
      rw [horizLift_eq_mkCone, mkCone_smul, mkCone_add, mul_zero, add_zero]
  rw [Pi.add_apply, Finset.sum_apply, hsum_mk]
  change U q = mkCone (∑ i, f i q • F i q.1) 0 + g q • vertLift q
  rw [vertLift_eq_mkCone, mkCone_smul, mkCone_add, smul_zero, add_zero, zero_add, mul_one]
  have hexp := b.eq_sum_repr_continuousLinearMapAt_smul_localFrame hq (U q).1
  rw [e.continuousLinearMapAt_apply_of_mem ℝ hq (U q).1] at hexp
  exact Prod.ext (by simp only [hFq]; exact hexp) rfl

end Smooth
end ConeHelpers

namespace AlmostContactMetricStructure

/-! ### Fundamental `2`-Form and Contact Metric Structures -/

section ContactMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The fundamental `2`-form `Φ(u, v) = ⟪u, φ v⟫` of an almost contact metric structure. -/
@[expose] def fundamentalForm (S : AlmostContactMetricStructure I M) (x : M)
    (u v : TangentSpace I x) : ℝ := inner ℝ u (S.φ x v)

/-- Unfolding lemma for `AlmostContactMetricStructure.fundamentalForm`. -/
theorem fundamentalForm_def (S : AlmostContactMetricStructure I M) (x : M)
    (u v : TangentSpace I x) : S.fundamentalForm x u v = inner ℝ u (S.φ x v) := rfl

/-- Skew-symmetry of the fundamental `2`-form: `Φ(u, v) = -Φ(v, u)`. -/
theorem fundamentalForm_swap (S : AlmostContactMetricStructure I M) (x : M)
    (u v : TangentSpace I x) : S.fundamentalForm x u v = -S.fundamentalForm x v u := by
  rw [fundamentalForm_def, fundamentalForm_def, S.inner_φ_right, real_inner_comm]

/-- The fundamental `2`-form vanishes on the diagonal: `Φ(u, u) = 0`. -/
@[simp, grind =]
theorem fundamentalForm_self (S : AlmostContactMetricStructure I M) (x : M)
    (u : TangentSpace I x) : S.fundamentalForm x u u = 0 := by
  rw [fundamentalForm_def, real_inner_comm, S.inner_φ_self]

/-- The fundamental `2`-form annihilates `ξ` in the first slot: `Φ(ξ, u) = 0`. -/
@[simp, grind =]
theorem fundamentalForm_ξ_left (S : AlmostContactMetricStructure I M) (x : M)
    (u : TangentSpace I x) : S.fundamentalForm x (S.ξ x) u = 0 := by
  rw [fundamentalForm_def, S.inner_ξ_left, S.η_φ]

/-- The fundamental `2`-form annihilates `ξ` in the second slot: `Φ(u, ξ) = 0`. -/
@[simp, grind =]
theorem fundamentalForm_ξ_right (S : AlmostContactMetricStructure I M) (x : M)
    (u : TangentSpace I x) : S.fundamentalForm x u (S.ξ x) = 0 := by
  rw [fundamentalForm_def, S.φ_ξ, inner_zero_right]

/-- `φ`-invariance of the fundamental `2`-form: `Φ(φ u, φ v) = Φ(u, v)`. -/
@[simp, grind =]
theorem fundamentalForm_φ_φ (S : AlmostContactMetricStructure I M) (x : M)
    (u v : TangentSpace I x) :
    S.fundamentalForm x (S.φ x u) (S.φ x v) = S.fundamentalForm x u v := by
  rw [fundamentalForm_def, fundamentalForm_def, S.inner_φ_φ', S.η_φ, mul_zero, sub_zero]

/-- The exterior derivative `dη(X, Y) = (1 / 2) * (X(η Y) - Y(η X) - η([X, Y]))` of `η`. -/
@[expose] def extDerivEta (S : AlmostContactMetricStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) : ℝ := (1 / 2 : ℝ) * S.twoDEta X Y x

/-- Unfolding lemma for `AlmostContactMetricStructure.extDerivEta`. -/
theorem extDerivEta_def (S : AlmostContactMetricStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    S.extDerivEta X Y x = (1 / 2 : ℝ) * S.twoDEta X Y x := rfl

/-- Doubling `extDerivEta` recovers `twoDEta`: `2 * dη(X, Y) = 2 dη(X, Y)`. -/
@[simp, grind =]
theorem two_mul_extDerivEta (S : AlmostContactMetricStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) : 2 * S.extDerivEta X Y x = S.twoDEta X Y x := by
  rw [extDerivEta_def]; ring

/-- Torsion-free expression for `dη(X, Y)` in terms of `covDerivEta`. -/
theorem extDerivEta_eq_covDerivEta [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M)
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.extDerivEta X Y x = (1 / 2 : ℝ) * (S.covDerivEta X Y x - S.covDerivEta Y X x) := by
  rw [extDerivEta_def, S.twoDEta_eq_covDerivEta hX hY x]

/-- An almost contact metric structure is *contact metric* if `dη = Φ` on smooth vector fields. -/
@[expose] def IsContactMetric (S : AlmostContactMetricStructure I M) : Prop :=
  ∀ ⦃X Y : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
    S.extDerivEta X Y x = S.fundamentalForm x (X x) (Y x)

/-- Unfolding lemma for `AlmostContactMetricStructure.IsContactMetric`. -/
theorem isContactMetric_def (S : AlmostContactMetricStructure I M) :
    S.IsContactMetric ↔ ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
      S.extDerivEta X Y x = S.fundamentalForm x (X x) (Y x) := Iff.rfl

/-- Characterization of contact metric structures in terms of `extDerivEta` and the metric. -/
theorem isContactMetric_iff (S : AlmostContactMetricStructure I M) :
    S.IsContactMetric ↔ ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
      S.extDerivEta X Y x = inner ℝ (X x) (S.φ x (Y x)) := Iff.rfl

/-- Characterization of contact metric structures via `twoDEta`: `2 dη = 2 Φ`. -/
theorem isContactMetric_iff_twoDEta (S : AlmostContactMetricStructure I M) :
    S.IsContactMetric ↔ ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
      S.twoDEta X Y x = 2 * S.fundamentalForm x (X x) (Y x) :=
  ⟨fun h _ _ hX hY x ↦ by rw [← S.two_mul_extDerivEta, h hX hY x],
    fun h _ _ hX hY x ↦ by rw [S.extDerivEta_def, h hX hY x]; ring⟩

/-! ### Cone Nijenhuis Tensor and Blair's Normality Equivalence -/

/-- The Nijenhuis tensor `N_J(U, V) = [JU, JV] - J[JU, V] - J[U, JV] + J²[U, V]` of `coneEndo`. -/
@[expose] def coneNijenhuis (S : AlmostContactMetricStructure I M)
    (U V : Π p : M × ℝ, TangentSpace (I.prod 𝓘(ℝ)) p) (p : M × ℝ) :
    TangentSpace (I.prod 𝓘(ℝ)) p :=
  let J : ∀ q, TangentSpace (I.prod 𝓘(ℝ)) q → TangentSpace (I.prod 𝓘(ℝ)) q := (S.coneEndo · ·)
  mlieBracket (I.prod 𝓘(ℝ)) (fun q ↦ J q (U q)) (fun q ↦ J q (V q)) p -
    J p (mlieBracket (I.prod 𝓘(ℝ)) (fun q ↦ J q (U q)) V p) -
    J p (mlieBracket (I.prod 𝓘(ℝ)) U (fun q ↦ J q (V q)) p) +
    J p (J p (mlieBracket (I.prod 𝓘(ℝ)) U V p))

/-- Unfolding lemma for `AlmostContactMetricStructure.coneNijenhuis`. -/
theorem coneNijenhuis_def (S : AlmostContactMetricStructure I M)
    (U V : Π p : M × ℝ, TangentSpace (I.prod 𝓘(ℝ)) p) (p : M × ℝ) :
    S.coneNijenhuis U V p =
      let J : ∀ q, TangentSpace (I.prod 𝓘(ℝ)) q → TangentSpace (I.prod 𝓘(ℝ)) q := (S.coneEndo · ·)
      mlieBracket (I.prod 𝓘(ℝ)) (fun q ↦ J q (U q)) (fun q ↦ J q (V q)) p -
        J p (mlieBracket (I.prod 𝓘(ℝ)) (fun q ↦ J q (U q)) V p) -
        J p (mlieBracket (I.prod 𝓘(ℝ)) U (fun q ↦ J q (V q)) p) +
        J p (J p (mlieBracket (I.prod 𝓘(ℝ)) U V p)) := rfl

/-- Blair's second normality tensor `N^(2)(X, Y) = (𝓛_{φ X} η)(Y) - (𝓛_{φ Y} η)(X)`. -/
@[expose] def nijenhuisTwo (S : AlmostContactMetricStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  (mvfderiv I (fun y ↦ S.η y (Y y)) x (S.φ x (X x)) -
      S.η x (mlieBracket I (fun y ↦ S.φ y (X y)) Y x)) -
    (mvfderiv I (fun y ↦ S.η y (X y)) x (S.φ x (Y x)) -
      S.η x (mlieBracket I (fun y ↦ S.φ y (Y y)) X x))

/-- Unfolding lemma for `AlmostContactMetricStructure.nijenhuisTwo`. -/
theorem nijenhuisTwo_def (S : AlmostContactMetricStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    S.nijenhuisTwo X Y x =
      (mvfderiv I (fun y ↦ S.η y (Y y)) x (S.φ x (X x)) -
          S.η x (mlieBracket I (fun y ↦ S.φ y (X y)) Y x)) -
        (mvfderiv I (fun y ↦ S.η y (X y)) x (S.φ x (Y x)) -
          S.η x (mlieBracket I (fun y ↦ S.φ y (Y y)) X x)) := rfl

/-- Blair's third normality tensor `N^(3)(X) = (𝓛_ξ φ)(X) = [ξ, φ X] - φ([ξ, X])`. -/
@[expose] def nijenhuisThree (S : AlmostContactMetricStructure I M)
    (X : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  mlieBracket I S.ξ (fun y ↦ S.φ y (X y)) x - S.φ x (mlieBracket I S.ξ X x)

/-- Unfolding lemma for `AlmostContactMetricStructure.nijenhuisThree`. -/
theorem nijenhuisThree_def (S : AlmostContactMetricStructure I M)
    (X : Π x : M, TangentSpace I x) (x : M) :
    S.nijenhuisThree X x =
      mlieBracket I S.ξ (fun y ↦ S.φ y (X y)) x - S.φ x (mlieBracket I S.ξ X x) := rfl

/-- Blair's fourth normality tensor `N^(4)(X) = (𝓛_ξ η)(X) = ξ(η X) - η([ξ, X])`. -/
@[expose] def nijenhuisFour (S : AlmostContactMetricStructure I M)
    (X : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  mvfderiv I (fun y ↦ S.η y (X y)) x (S.ξ x) - S.η x (mlieBracket I S.ξ X x)

/-- Unfolding lemma for `AlmostContactMetricStructure.nijenhuisFour`. -/
theorem nijenhuisFour_def (S : AlmostContactMetricStructure I M)
    (X : Π x : M, TangentSpace I x) (x : M) :
    S.nijenhuisFour X x =
      mvfderiv I (fun y ↦ S.η y (X y)) x (S.ξ x) - S.η x (mlieBracket I S.ξ X x) := rfl

private theorem mlieBracket_φ_sq_left [CompleteSpace E]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) {X W : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (x : M) :
    mlieBracket I (fun y ↦ S.φ y (S.φ y (X y))) W x =
      -mlieBracket I X W x + S.η x (X x) • mlieBracket I S.ξ W x -
        mvfderiv I (fun y ↦ S.η y (X y)) x (W x) • S.ξ x := by
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  have hφ2 : (fun y ↦ S.φ y (S.φ y (X y))) = -X + (fun y ↦ S.η y (X y)) • S.ξ :=
    funext fun y ↦ by simp [S.φ_apply_φ]
  rw [hφ2, mlieBracket_add_left (hX.neg_section.contMDiffAt.mdifferentiableAt (by simp))
      (((S.contMDiff_η_apply hX).smul_section hξ).contMDiffAt.mdifferentiableAt (by simp)),
    mlieBracket_neg_left,
    mlieBracket_smul_left (S.mdifferentiableAt_η_apply hX x) (S.mdifferentiableAt_ξ x)]
  module

/-- On any normal almost contact metric manifold, Blair's tensor `N^(4)` vanishes identically. -/
theorem IsNormal.nijenhuisFour_eq_zero {S : AlmostContactMetricStructure I M} (h : S.IsNormal)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    S.nijenhuisFour X x = 0 := by
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  have hN := congrArg (S.η x) (h hX hξ x)
  have hφξ : (fun y ↦ S.φ y (S.ξ y)) = 0 := funext S.φ_ξ
  have hηξ : (fun y ↦ S.η y (S.ξ y)) = fun _ ↦ (1 : ℝ) := funext S.η_ξ
  rw [normalityTensor_def, nijenhuisTorsion_def, twoDEta_def, hφξ, hηξ,
    mlieBracket_zero_right, mlieBracket_zero_right, mvfderiv_const, zero_apply,
    mlieBracket_swap_apply (V := X) (W := S.ξ), map_neg] at hN
  simp only [Pi.zero_apply, map_add, map_sub, map_smul, map_neg, map_zero, S.η_φ, S.η_ξ,
    smul_eq_mul, mul_one, zero_add, sub_zero, zero_sub] at hN
  rw [nijenhuisFour_def]; linarith

/-- On any normal almost contact metric manifold, Blair's tensor `N^(3)` vanishes identically. -/
theorem IsNormal.nijenhuisThree_eq_zero [CompleteSpace E]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {S : AlmostContactMetricStructure I M} (h : S.IsNormal)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    S.nijenhuisThree X x = 0 := by
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  have hφX : CMDiff ∞ (T% fun y ↦ S.φ y (X y)) := S.contMDiff_φ_apply hX
  have hN := h hφX hξ x; have h4φ := h.nijenhuisFour_eq_zero hφX x
  have hηφ0 : (fun y ↦ S.η y (S.φ y (X y))) = fun _ ↦ (0 : ℝ) := funext fun y ↦ S.η_φ y (X y)
  have hφξ : (fun y ↦ S.φ y (S.ξ y)) = 0 := funext S.φ_ξ
  have hηξ : (fun y ↦ S.η y (S.ξ y)) = fun _ ↦ (1 : ℝ) := funext S.η_ξ
  rw [nijenhuisFour_def, hηφ0, mvfderiv_const, zero_apply, zero_sub, neg_eq_zero] at h4φ
  rw [normalityTensor_def, nijenhuisTorsion_def, twoDEta_def, hφξ, hηξ, hηφ0,
    mlieBracket_zero_right, mlieBracket_zero_right, mvfderiv_const, mvfderiv_const, zero_apply,
    S.φ_apply_φ, mlieBracket_swap_apply (V := fun y ↦ S.φ y (X y)) (W := S.ξ), map_neg,
    h4φ] at hN
  simp only [Pi.zero_apply, zero_apply, map_zero, neg_zero, zero_smul, add_zero, zero_add,
    sub_zero, neg_neg, sub_self] at hN
  have hself : mlieBracket I S.ξ S.ξ x = 0 := by
    have hs := mlieBracket_swap_apply (I := I) (V := S.ξ) (W := S.ξ) (x := x)
    linear_combination (norm := module) (2⁻¹ : ℝ) • hs
  rw [S.mlieBracket_φ_sq_left hX x, hself, smul_zero, add_zero,
    mlieBracket_swap_apply (V := X) (W := S.ξ), neg_neg, map_sub, map_smul, S.φ_ξ, smul_zero,
    sub_zero] at hN
  rw [nijenhuisThree_def]; exact hN

/-- On any normal almost contact metric manifold, Blair's tensor `N^(2)` vanishes identically. -/
theorem IsNormal.nijenhuisTwo_eq_zero [CompleteSpace E]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {S : AlmostContactMetricStructure I M} (h : S.IsNormal)
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.nijenhuisTwo X Y x = 0 := by
  have hφX : CMDiff ∞ (T% fun y ↦ S.φ y (X y)) := S.contMDiff_φ_apply hX
  have hφY : CMDiff ∞ (T% fun y ↦ S.φ y (Y y)) := S.contMDiff_φ_apply hY
  have hN := congrArg (S.η x) (h hφX hY x); have h4φY := h.nijenhuisFour_eq_zero hφY x
  have hηφ0 : ∀ (U : Π y : M, TangentSpace I y),
      (fun y ↦ S.η y (S.φ y (U y))) = fun _ ↦ (0 : ℝ) := fun U ↦ funext fun y ↦ S.η_φ y (U y)
  rw [nijenhuisFour_def, hηφ0 Y, mvfderiv_const, zero_apply, zero_sub, neg_eq_zero] at h4φY
  rw [normalityTensor_def, nijenhuisTorsion_def, twoDEta_def, hηφ0 X, mvfderiv_const, zero_apply,
    sub_zero] at hN
  simp only [map_add, map_sub, map_smul, S.η_φ, S.η_ξ, smul_eq_mul, mul_one, add_zero,
    sub_zero] at hN
  rw [S.mlieBracket_φ_sq_left hX x] at hN
  simp only [map_add, map_sub, map_neg, map_smul, map_zero, h4φY, S.η_ξ, smul_eq_mul, mul_zero,
    mul_one, add_zero] at hN
  rw [nijenhuisTwo_def, mlieBracket_swap_apply (V := fun y ↦ S.φ y (Y y)) (W := X), map_neg]
  linarith

private def coneEndoLin (S : AlmostContactMetricStructure I M) (p : M × ℝ) :
    TangentSpace (I.prod 𝓘(ℝ)) p →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ)) p where
  toFun v := S.coneEndo p v
  map_add' v w := (S.coneEndo p).map_add v w
  map_smul' c v := (S.coneEndo p).map_smul c v

private theorem coneEndoLin_sq (S : AlmostContactMetricStructure I M) (p : M × ℝ)
    (v : TangentSpace (I.prod 𝓘(ℝ)) p) : S.coneEndoLin p (S.coneEndoLin p v) = -v :=
  S.coneEndo_sq p v

private theorem coneNijenhuis_eq_coneEndoLin (S : AlmostContactMetricStructure I M)
    (U V : Π p : M × ℝ, TangentSpace (I.prod 𝓘(ℝ)) p) (p : M × ℝ) :
    S.coneNijenhuis U V p =
      mlieBracket (I.prod 𝓘(ℝ)) (fun q ↦ S.coneEndoLin q (U q))
          (fun q ↦ S.coneEndoLin q (V q)) p -
        S.coneEndoLin p (mlieBracket (I.prod 𝓘(ℝ)) (fun q ↦ S.coneEndoLin q (U q)) V p) -
        S.coneEndoLin p (mlieBracket (I.prod 𝓘(ℝ)) U (fun q ↦ S.coneEndoLin q (V q)) p) +
        S.coneEndoLin p (S.coneEndoLin p (mlieBracket (I.prod 𝓘(ℝ)) U V p)) := rfl

private theorem coneEndoLin_mkCone (S : AlmostContactMetricStructure I M) {p : M × ℝ}
    (u : TangentSpace I p.1) (t : ℝ) :
    S.coneEndoLin p (mkCone u t) = mkCone (S.φ p.1 u - t • S.ξ p.1) (S.η p.1 u) := rfl

private theorem coneEndoLin_horizLift (S : AlmostContactMetricStructure I M)
    (X : Π x : M, TangentSpace I x) :
    (fun q ↦ S.coneEndoLin q (horizLift X q)) =
      horizLift (fun y ↦ S.φ y (X y)) +
        (fun q : M × ℝ ↦ S.η q.1 (X q.1)) • vertLift := by
  funext q; change S.coneEndoLin q (horizLift X q) =
    horizLift (fun y ↦ S.φ y (X y)) q + S.η q.1 (X q.1) • vertLift q
  simp only [horizLift_eq_mkCone, vertLift_eq_mkCone, S.coneEndoLin_mkCone, mkCone_smul,
    mkCone_add, zero_smul, sub_zero, smul_zero, add_zero, zero_add, mul_one]

private theorem coneEndoLin_vertLift (S : AlmostContactMetricStructure I M) :
    (fun q ↦ S.coneEndoLin q (vertLift q)) = -horizLift S.ξ := by
  funext q; change S.coneEndoLin q (vertLift q) = -horizLift S.ξ q
  simp only [vertLift_eq_mkCone, horizLift_eq_mkCone, S.coneEndoLin_mkCone, mkCone_neg, map_zero,
    one_smul, zero_sub, neg_zero]

private theorem coneNijenhuis_swap (S : AlmostContactMetricStructure I M)
    (U V : Π p : M × ℝ, TangentSpace (I.prod 𝓘(ℝ)) p) (p : M × ℝ) :
    S.coneNijenhuis U V p = -S.coneNijenhuis V U p := by
  rw [coneNijenhuis_eq_coneEndoLin, coneNijenhuis_eq_coneEndoLin,
    mlieBracket_swap_apply (V := fun q ↦ S.coneEndoLin q (U q)),
    mlieBracket_swap_apply (V := fun q ↦ S.coneEndoLin q (U q)) (W := V),
    mlieBracket_swap_apply (V := U) (W := fun q ↦ S.coneEndoLin q (V q)),
    mlieBracket_swap_apply (V := U) (W := V)]; simp only [map_neg]; abel

private theorem coneNijenhuis_congr_nhds (S : AlmostContactMetricStructure I M)
    {U₁ U₂ V₁ V₂ : Π p : M × ℝ, TangentSpace (I.prod 𝓘(ℝ)) p} {p : M × ℝ}
    (hU : U₁ =ᶠ[𝓝 p] U₂) (hV : V₁ =ᶠ[𝓝 p] V₂) :
    S.coneNijenhuis U₁ V₁ p = S.coneNijenhuis U₂ V₂ p := by
  have hJU : (fun q ↦ S.coneEndoLin q (U₁ q)) =ᶠ[𝓝 p]
      (fun q ↦ S.coneEndoLin q (U₂ q)) := hU.mono fun q hq ↦ congrArg (S.coneEndoLin q) hq
  have hJV : (fun q ↦ S.coneEndoLin q (V₁ q)) =ᶠ[𝓝 p]
      (fun q ↦ S.coneEndoLin q (V₂ q)) := hV.mono fun q hq ↦ congrArg (S.coneEndoLin q) hq
  rw [coneNijenhuis_eq_coneEndoLin, coneNijenhuis_eq_coneEndoLin,
    hJU.mlieBracket_vectorField_eq hJV, hJU.mlieBracket_vectorField_eq hV,
    hU.mlieBracket_vectorField_eq hJV, hU.mlieBracket_vectorField_eq hV]

private theorem coneNijenhuis_horizLift_horizLift [CompleteSpace E]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (p : M × ℝ) :
    S.coneNijenhuis (horizLift X) (horizLift Y) p =
      mkCone (S.normalityTensor X Y p.1) (S.nijenhuisTwo X Y p.1) := by
  have hmd : ∀ {W : Π x : M, TangentSpace I x}, CMDiff ∞ (T% W) → MDiffAt (T% W) p.1 :=
    fun hW ↦ hW.contMDiffAt.mdifferentiableAt (by simp)
  have hφX : CMDiff ∞ (T% fun y ↦ S.φ y (X y)) := S.contMDiff_φ_apply hX
  have hφY : CMDiff ∞ (T% fun y ↦ S.φ y (Y y)) := S.contMDiff_φ_apply hY
  have hTd := (contMDiff_vertLift (I := I) (M := M)).contMDiffAt.mdifferentiableAt (x := p)
    (by simp)
  have hHφXd := (contMDiff_horizLift hφX).contMDiffAt.mdifferentiableAt (x := p) (by simp)
  have hHφYd := (contMDiff_horizLift hφY).contMDiffAt.mdifferentiableAt (x := p) (by simp)
  have hfX : MDiffAt (fun q : M × ℝ ↦ S.η q.1 (X q.1)) p :=
    (S.mdifferentiableAt_η_apply hX p.1).comp p mdifferentiableAt_fst
  have hfY : MDiffAt (fun q : M × ℝ ↦ S.η q.1 (Y q.1)) p :=
    (S.mdifferentiableAt_η_apply hY p.1).comp p mdifferentiableAt_fst
  let X' := horizLift (fun y ↦ S.φ y (X y)) + (fun q : M × ℝ ↦ S.η q.1 (X q.1)) • vertLift
  let Y' := horizLift (fun y ↦ S.φ y (Y y)) + (fun q : M × ℝ ↦ S.η q.1 (Y q.1)) • vertLift
  have h1 : mlieBracket (I.prod 𝓘(ℝ)) X' Y' p =
      mkCone (mlieBracket I (fun y ↦ S.φ y (X y)) (fun y ↦ S.φ y (Y y)) p.1)
        (mvfderiv I (fun y ↦ S.η y (Y y)) p.1 (S.φ p.1 (X p.1)) -
          mvfderiv I (fun y ↦ S.η y (X y)) p.1 (S.φ p.1 (Y p.1))) := by
    rw [mlieBracket_add_left hHφXd (hfX.smul_section hTd),
      mlieBracket_add_right hHφYd (hfY.smul_section hTd),
      mlieBracket_add_right hHφYd (hfY.smul_section hTd),
      mlieBracket_horizLift_horizLift (hmd hφX) (hmd hφY), mlieBracket_smul_right hfY hTd,
      mlieBracket_smul_left hfX hTd, mlieBracket_smul_left hfX hTd, mlieBracket_smul_right hfY hTd,
      mlieBracket_horizLift_vertLift (hmd hφX), mlieBracket_vertLift_horizLift (hmd hφY),
      mlieBracket_vertLift_self, mvfderiv_comp_fst_vertLift (fun y ↦ S.η y (Y y)) p,
      mvfderiv_comp_fst_horizLift (fun y ↦ S.η y (Y y)) _ p,
      mvfderiv_comp_fst_horizLift (fun y ↦ S.η y (X y)) _ p]
    have hTfun' : mvfderiv (I.prod 𝓘(ℝ)) (fun q : M × ℝ ↦ S.η q.1 (X q.1)) p
        (((fun q : M × ℝ ↦ S.η q.1 (Y q.1)) • vertLift) p) = 0 := by
      change mvfderiv (I.prod 𝓘(ℝ)) _ p (S.η p.1 (Y p.1) • vertLift p) = 0
      rw [map_smul, mvfderiv_comp_fst_vertLift (fun y ↦ S.η y (X y)) p, smul_zero]
    rw [hTfun']
    simp only [vertLift_eq_mkCone, mkCone_smul, mkCone_add, smul_zero, zero_smul,
      neg_zero, mul_one, add_zero, zero_add]; congr 1
  have h2 : mlieBracket (I.prod 𝓘(ℝ)) X' (horizLift Y) p =
      mkCone (mlieBracket I (fun y ↦ S.φ y (X y)) Y p.1)
        (-mvfderiv I (fun y ↦ S.η y (X y)) p.1 (Y p.1)) := by
    rw [mlieBracket_add_left hHφXd (hfX.smul_section hTd),
      mlieBracket_horizLift_horizLift (hmd hφX) (hmd hY), mlieBracket_smul_left hfX hTd,
      mlieBracket_vertLift_horizLift (hmd hY),
      mvfderiv_comp_fst_horizLift (fun y ↦ S.η y (X y)) Y p]
    simp only [vertLift_eq_mkCone, mkCone_smul, mkCone_add, smul_zero, mul_one, add_zero, zero_add]
  have h3 : mlieBracket (I.prod 𝓘(ℝ)) (horizLift X) Y' p =
      mkCone (mlieBracket I X (fun y ↦ S.φ y (Y y)) p.1)
        (mvfderiv I (fun y ↦ S.η y (Y y)) p.1 (X p.1)) := by
    rw [mlieBracket_add_right hHφYd (hfY.smul_section hTd),
      mlieBracket_horizLift_horizLift (hmd hX) (hmd hφY), mlieBracket_smul_right hfY hTd,
      mlieBracket_horizLift_vertLift (hmd hX),
      mvfderiv_comp_fst_horizLift (fun y ↦ S.η y (Y y)) X p]
    simp only [vertLift_eq_mkCone, mkCone_smul, mkCone_add, smul_zero, mul_one, add_zero, zero_add]
  rw [coneNijenhuis_eq_coneEndoLin, S.coneEndoLin_horizLift X, S.coneEndoLin_horizLift Y,
    h1, h2, h3, mlieBracket_horizLift_horizLift (hmd hX) (hmd hY), S.coneEndoLin_sq,
    S.coneEndoLin_mkCone, S.coneEndoLin_mkCone, mkCone_neg, mkCone_sub, mkCone_sub, mkCone_add]
  congr 1
  · rw [normalityTensor_def, nijenhuisTorsion_def, twoDEta_def, S.φ_apply_φ]; module
  · rw [nijenhuisTwo_def, mlieBracket_swap_apply (V := fun y ↦ S.φ y (Y y)) (W := X), map_neg]
    ring

private theorem coneNijenhuis_horizLift_vertLift [CompleteSpace E]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) {X : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (p : M × ℝ) :
    S.coneNijenhuis (horizLift X) vertLift p =
      mkCone (S.nijenhuisThree X p.1) (S.nijenhuisFour X p.1) := by
  have hφX : CMDiff ∞ (T% fun y ↦ S.φ y (X y)) := S.contMDiff_φ_apply hX
  have hXd := hX.contMDiffAt.mdifferentiableAt (x := p.1) (by simp)
  have hφXd := hφX.contMDiffAt.mdifferentiableAt (x := p.1) (by simp)
  have hTd := (contMDiff_vertLift (I := I) (M := M)).contMDiffAt.mdifferentiableAt (x := p)
    (by simp)
  have hHφXd := (contMDiff_horizLift hφX).contMDiffAt.mdifferentiableAt (x := p) (by simp)
  have hfX : MDiffAt (fun q : M × ℝ ↦ S.η q.1 (X q.1)) p :=
    (S.mdifferentiableAt_η_apply hX p.1).comp p mdifferentiableAt_fst
  let X' := horizLift (fun y ↦ S.φ y (X y)) + (fun q : M × ℝ ↦ S.η q.1 (X q.1)) • vertLift
  have h1 : mlieBracket (I.prod 𝓘(ℝ)) X' (-horizLift S.ξ) p =
      mkCone (mlieBracket I S.ξ (fun y ↦ S.φ y (X y)) p.1)
        (mvfderiv I (fun y ↦ S.η y (X y)) p.1 (S.ξ p.1)) := by
    rw [mlieBracket_neg_right, mlieBracket_add_left hHφXd (hfX.smul_section hTd),
      mlieBracket_horizLift_horizLift hφXd (S.mdifferentiableAt_ξ p.1),
      mlieBracket_smul_left hfX hTd, mlieBracket_vertLift_horizLift (S.mdifferentiableAt_ξ p.1),
      mvfderiv_comp_fst_horizLift (fun y ↦ S.η y (X y)) S.ξ p,
      mlieBracket_swap_apply (V := fun y ↦ S.φ y (X y)) (W := S.ξ)]
    simp only [vertLift_eq_mkCone, mkCone_smul, mkCone_neg, mkCone_add, smul_zero,
      neg_neg, mul_one, add_zero, zero_add]
  have h2 : mlieBracket (I.prod 𝓘(ℝ)) X' vertLift p = 0 := by
    rw [mlieBracket_add_left hHφXd (hfX.smul_section hTd), mlieBracket_horizLift_vertLift hφXd,
      mlieBracket_smul_left hfX hTd, mlieBracket_vertLift_self,
      mvfderiv_comp_fst_vertLift (fun y ↦ S.η y (X y)) p]; simp
  have h3 : mlieBracket (I.prod 𝓘(ℝ)) (horizLift X) (-horizLift S.ξ) p =
      mkCone (mlieBracket I S.ξ X p.1) 0 := by
    rw [mlieBracket_neg_right, mlieBracket_horizLift_horizLift hXd (S.mdifferentiableAt_ξ p.1),
      mlieBracket_swap_apply (V := X) (W := S.ξ), mkCone_neg, neg_neg, neg_zero]
  rw [coneNijenhuis_eq_coneEndoLin, S.coneEndoLin_horizLift X, S.coneEndoLin_vertLift, h1, h2, h3,
    mlieBracket_horizLift_vertLift hXd, map_zero, map_zero, S.coneEndoLin_mkCone, sub_zero,
    add_zero, zero_smul, sub_zero, mkCone_sub]; rfl

section FiniteDim

variable [FiniteDimensional ℝ E] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem mdifferentiableAt_coneEndoLin (S : AlmostContactMetricStructure I M)
    {U : Π q : M × ℝ, TangentSpace (I.prod 𝓘(ℝ)) q} {p : M × ℝ} (hU : MDiffAt (T% U) p) :
    MDiffAt (T% (fun q ↦ S.coneEndoLin q (U q))) p := by
  obtain ⟨F, f, g, hF, hf, hg, hUeq⟩ := exists_local_decomp_prod hU
  let W : Fin (Module.finrank ℝ E) → Π q : M × ℝ, TangentSpace (I.prod 𝓘(ℝ)) q := fun i ↦
    f i • horizLift (fun y ↦ S.φ y (F i y)) +
      (fun q : M × ℝ ↦ f i q * S.η q.1 (F i q.1)) • vertLift (I := I) (M := M)
  have hJeq : (fun q ↦ S.coneEndoLin q (U q)) =ᶠ[𝓝 p]
      (((∑ i, W i) + (-g) • horizLift S.ξ : Π q : M × ℝ, TangentSpace (I.prod 𝓘(ℝ)) q)) := by
    filter_upwards [hUeq] with q hq
    have hterm : ∀ i, S.coneEndoLin q ((f i • horizLift (F i)) q) = W i q := fun i ↦ by
      change S.coneEndoLin q (f i q • horizLift (F i) q) =
        f i q • horizLift (fun y ↦ S.φ y (F i y)) q + (f i q * S.η q.1 (F i q.1)) • vertLift q
      rw [map_smul, horizLift_eq_mkCone, S.coneEndoLin_mkCone, mkCone_smul]
      simp only [horizLift_eq_mkCone, vertLift_eq_mkCone, mkCone_smul, mkCone_add, zero_smul,
        sub_zero, smul_zero, add_zero, zero_add, mul_zero, mul_one]
    have hV : S.coneEndoLin q ((g • vertLift) q) = ((-g) • horizLift S.ξ) q := by
      change S.coneEndoLin q (g q • vertLift q) = (-g q) • horizLift S.ξ q
      rw [map_smul, vertLift_eq_mkCone, S.coneEndoLin_mkCone, horizLift_eq_mkCone, mkCone_smul,
        mkCone_smul]; simp [neg_smul]
    rw [hq, Pi.add_apply, Pi.add_apply, map_add, Finset.sum_apply, Finset.sum_apply, map_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ hterm i) hV
  have hsum : MDiffAt (T% (∑ i, W i)) p :=
    mdifferentiableAt_sum_section Finset.univ fun i _ ↦ mdifferentiableAt_add_section
      ((hf i).smul_section ((contMDiff_horizLift (S.contMDiff_φ_apply (hF i))).contMDiffAt
        |>.mdifferentiableAt (by simp)))
      (((hf i).mul ((S.mdifferentiableAt_η_apply (hF i) p.1).comp p mdifferentiableAt_fst))
        |>.smul_section ((contMDiff_vertLift (I := I) (M := M)).contMDiffAt.mdifferentiableAt
          (by simp)))
  exact (mdifferentiableAt_add_section hsum (hg.neg.smul_section
    ((contMDiff_horizLift S.contMDiff_ξ).contMDiffAt.mdifferentiableAt (by simp))))
      |>.congr_of_eventuallyEq (hJeq.mono fun q hq ↦ congrArg (TotalSpace.mk' (E × ℝ) q) hq)

private theorem coneNijenhuis_add_left (S : AlmostContactMetricStructure I M)
    {U₁ U₂ V : Π q : M × ℝ, TangentSpace (I.prod 𝓘(ℝ)) q} {p : M × ℝ}
    (hU₁ : MDiffAt (T% U₁) p) (hU₂ : MDiffAt (T% U₂) p) :
    S.coneNijenhuis (U₁ + U₂) V p = S.coneNijenhuis U₁ V p + S.coneNijenhuis U₂ V p := by
  have hJU₁ := S.mdifferentiableAt_coneEndoLin hU₁; have hJU₂ := S.mdifferentiableAt_coneEndoLin hU₂
  have hJadd : (fun q ↦ S.coneEndoLin q ((U₁ + U₂) q)) =
      (fun q ↦ S.coneEndoLin q (U₁ q)) + (fun q ↦ S.coneEndoLin q (U₂ q)) :=
    funext fun q ↦ map_add (S.coneEndoLin q) (U₁ q) (U₂ q)
  rw [coneNijenhuis_eq_coneEndoLin, coneNijenhuis_eq_coneEndoLin, coneNijenhuis_eq_coneEndoLin,
    hJadd, mlieBracket_add_left hJU₁ hJU₂, mlieBracket_add_left hJU₁ hJU₂,
    mlieBracket_add_left hU₁ hU₂, mlieBracket_add_left hU₁ hU₂]; simp only [map_add]; abel

private theorem coneNijenhuis_smul_left (S : AlmostContactMetricStructure I M)
    {f : M × ℝ → ℝ} {U V : Π q : M × ℝ, TangentSpace (I.prod 𝓘(ℝ)) q} {p : M × ℝ}
    (hf : MDiffAt f p) (hU : MDiffAt (T% U) p) :
    S.coneNijenhuis (f • U) V p = f p • S.coneNijenhuis U V p := by
  have hJU := S.mdifferentiableAt_coneEndoLin hU
  have hJsmul : (fun q ↦ S.coneEndoLin q ((f • U) q)) = f • (fun q ↦ S.coneEndoLin q (U q)) :=
    funext fun q ↦ map_smul (S.coneEndoLin q) (f q) (U q)
  rw [coneNijenhuis_eq_coneEndoLin, coneNijenhuis_eq_coneEndoLin, hJsmul,
    mlieBracket_smul_left hf hJU, mlieBracket_smul_left hf hJU,
    mlieBracket_smul_left hf hU, mlieBracket_smul_left hf hU]
  simp only [map_add, map_smul, S.coneEndoLin_sq]; module

private theorem coneNijenhuis_eq_zero_left_of_basis (S : AlmostContactMetricStructure I M)
    {V : Π q : M × ℝ, TangentSpace (I.prod 𝓘(ℝ)) q} {p : M × ℝ}
    (hH : ∀ {X : Π x : M, TangentSpace I x}, CMDiff ∞ (T% X) →
      S.coneNijenhuis (horizLift X) V p = 0)
    (hT : S.coneNijenhuis vertLift V p = 0)
    {U : Π q : M × ℝ, TangentSpace (I.prod 𝓘(ℝ)) q} (hU : MDiffAt (T% U) p) :
    S.coneNijenhuis U V p = 0 := by
  obtain ⟨F, f, g, hF, hf, hg, hUeq⟩ := exists_local_decomp_prod hU
  have hTd := (contMDiff_vertLift (I := I) (M := M)).contMDiffAt.mdifferentiableAt (x := p)
    (by simp)
  have hFi : ∀ i, MDiffAt (T% (f i • horizLift (F i))) p := fun i ↦
    (hf i).smul_section ((contMDiff_horizLift (hF i)).contMDiffAt.mdifferentiableAt (by simp))
  have hsum_zero : ∀ s : Finset (Fin (Module.finrank ℝ E)),
      S.coneNijenhuis (∑ i ∈ s, f i • horizLift (F i)) V p = 0 := by
    intro s; classical
    induction s using Finset.induction with
    | empty =>
      rw [Finset.sum_empty, coneNijenhuis_eq_coneEndoLin]
      have hJ0 : (fun q ↦ S.coneEndoLin q ((0 : Π r : M × ℝ, TangentSpace (I.prod 𝓘(ℝ)) r) q)) =
          0 := funext fun q ↦ map_zero (S.coneEndoLin q)
      rw [hJ0, mlieBracket_zero_left, mlieBracket_zero_left]; simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha,
        S.coneNijenhuis_add_left (hFi a) (mdifferentiableAt_sum_section s fun i _ ↦ hFi i),
        S.coneNijenhuis_smul_left (hf a)
          ((contMDiff_horizLift (hF a)).contMDiffAt.mdifferentiableAt (by simp)),
        hH (hF a), smul_zero, ih, add_zero]
  rw [S.coneNijenhuis_congr_nhds hUeq (Filter.EventuallyEq.rfl (f := V)),
    S.coneNijenhuis_add_left (mdifferentiableAt_sum_section Finset.univ fun i _ ↦ hFi i)
      (hg.smul_section hTd),
    hsum_zero Finset.univ, S.coneNijenhuis_smul_left hg hTd, hT, smul_zero, add_zero]

/-- **Normality equivalence**: a smooth almost contact metric structure is normal (`N^(1) = 0`)
if and only if the Nijenhuis tensor `N_J` of its cone almost complex structure on `M × ℝ`
vanishes on all pairs of smooth vector fields. -/
theorem isNormal_iff_coneNijenhuis_eq_zero (S : AlmostContactMetricStructure I M) :
    S.IsNormal ↔ ∀ ⦃U V : Π p : M × ℝ, TangentSpace (I.prod 𝓘(ℝ)) p⦄,
      CMDiff ∞ (T% U) → CMDiff ∞ (T% V) → ∀ p : M × ℝ, S.coneNijenhuis U V p = 0 := by
  constructor
  · intro h U V hU hV p
    have hV' := hV.contMDiffAt.mdifferentiableAt (x := p) (by simp)
    refine S.coneNijenhuis_eq_zero_left_of_basis ?_ ?_ (hU.contMDiffAt.mdifferentiableAt (by simp))
    · intro X hX; rw [S.coneNijenhuis_swap, neg_eq_zero]
      refine S.coneNijenhuis_eq_zero_left_of_basis ?_ ?_ hV'
      · intro Y hY; rw [S.coneNijenhuis_horizLift_horizLift hY hX p, h hY hX p.1,
          h.nijenhuisTwo_eq_zero hY hX p.1, mkCone_zero]
      · rw [S.coneNijenhuis_swap, S.coneNijenhuis_horizLift_vertLift hX p,
          h.nijenhuisThree_eq_zero hX p.1, h.nijenhuisFour_eq_zero hX p.1, mkCone_zero, neg_zero]
    · rw [S.coneNijenhuis_swap, neg_eq_zero]
      refine S.coneNijenhuis_eq_zero_left_of_basis ?_ ?_ hV'
      · intro Y hY; rw [S.coneNijenhuis_horizLift_vertLift hY p, h.nijenhuisThree_eq_zero hY p.1,
          h.nijenhuisFour_eq_zero hY p.1, mkCone_zero]
      · have hs := S.coneNijenhuis_swap vertLift vertLift p
        linear_combination (norm := module) (2⁻¹ : ℝ) • hs
  · intro h X Y hX hY x
    have h0 := h (contMDiff_horizLift hX) (contMDiff_horizLift hY) (x, 0)
    rw [S.coneNijenhuis_horizLift_horizLift hX hY (x, 0)] at h0; exact congrArg Prod.fst h0

end FiniteDim

/-! ### Sasakian Manifolds and Covariant-Derivative Characterization -/

/-- A *Sasakian manifold* is a normal contact metric manifold (`dη = Φ` and `N^(1) = 0`). -/
@[expose] def IsSasakian (S : AlmostContactMetricStructure I M) : Prop :=
  S.IsContactMetric ∧ S.IsNormal

/-- Unfolding lemma for `AlmostContactMetricStructure.IsSasakian`. -/
theorem isSasakian_def (S : AlmostContactMetricStructure I M) :
    S.IsSasakian ↔ S.IsContactMetric ∧ S.IsNormal := Iff.rfl

/-- Characterization of Sasakian structures as normal contact metric structures. -/
@[simp, grind =]
theorem isSasakian_iff (S : AlmostContactMetricStructure I M) :
    S.IsSasakian ↔ S.IsContactMetric ∧ S.IsNormal := Iff.rfl

private def threeDPhi (S : AlmostContactMetricStructure I M)
    (X Y Z : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  mvfderiv I (fun y ↦ S.fundamentalForm y (Y y) (Z y)) x (X x) +
    mvfderiv I (fun y ↦ S.fundamentalForm y (Z y) (X y)) x (Y x) +
    mvfderiv I (fun y ↦ S.fundamentalForm y (X y) (Y y)) x (Z x) -
    S.fundamentalForm x (mlieBracket I X Y x) (Z x) -
    S.fundamentalForm x (mlieBracket I Y Z x) (X x) -
    S.fundamentalForm x (mlieBracket I Z X x) (Y x)

private theorem mdiffAt_inner [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {U V : Π y : M, TangentSpace I y} (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) (x : M) :
    MDiffAt (fun y ↦ inner ℝ (U y) (V y)) x :=
  (ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) hU hV :
    ContMDiff I 𝓘(ℝ) ∞ _).contMDiffAt.mdifferentiableAt (by simp)

section SasakianChar

variable [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem threeDPhi_eq_zero_of_isContactMetric {S : AlmostContactMetricStructure I M}
    (hc : S.IsContactMetric) {X Y Z : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    S.threeDPhi X Y Z x = 0 := by
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  have : IsManifold I (minSmoothness ℝ 3) M := .of_le (n := ∞) (by simp)
  have h2 := S.isContactMetric_iff_twoDEta.mp hc
  have hmd : ∀ {W : Π y : M, TangentSpace I y}, CMDiff ∞ (T% W) → MDiffAt (T% W) x :=
    fun hW ↦ hW.contMDiffAt.mdifferentiableAt (by simp)
  have hfun : ∀ {U V : Π y : M, TangentSpace I y}, CMDiff ∞ (T% U) → CMDiff ∞ (T% V) →
      (fun y ↦ 2 * S.fundamentalForm y (U y) (V y)) =
        fun y ↦ mvfderiv I (fun z ↦ S.η z (V z)) y (U y) -
          mvfderiv I (fun z ↦ S.η z (U z)) y (V y) - S.η y (mlieBracket I U V y) :=
    fun hU hV ↦ funext fun y ↦ by rw [← h2 hU hV y, twoDEta_def]
  have hderiv : ∀ {U V W : Π y : M, TangentSpace I y},
      CMDiff ∞ (T% U) → CMDiff ∞ (T% V) → CMDiff ∞ (T% W) →
      2 * mvfderiv I (fun y ↦ S.fundamentalForm y (V y) (W y)) x (U x) =
        mvfderiv I (fun y ↦ mvfderiv I (fun z ↦ S.η z (W z)) y (V y)) x (U x) -
          mvfderiv I (fun y ↦ mvfderiv I (fun z ↦ S.η z (V z)) y (W y)) x (U x) -
          mvfderiv I (fun y ↦ S.η y (mlieBracket I V W y)) x (U x) := by
    intro U V W _ hV hW
    have hΦd : MDiffAt (fun y ↦ S.fundamentalForm y (V y) (W y)) x :=
      mdiffAt_inner hV (S.contMDiff_φ_apply hW) x
    have hmul : 2 * mvfderiv I (fun y ↦ S.fundamentalForm y (V y) (W y)) x (U x) =
        mvfderiv I (fun y ↦ 2 * S.fundamentalForm y (V y) (W y)) x (U x) := by
      change 2 * _ = mvfderiv I (fun y ↦ (2 : ℝ) • S.fundamentalForm y (V y) (W y)) x (U x)
      rw [mvfderiv_const_smul hΦd, smul_apply, smul_eq_mul]
    have h1 := TauCeti.mdifferentiableAt_mvfderiv_apply
      ((S.contMDiff_η_apply hW).contMDiffAt (x := x)) (by simp) (hmd hV)
    have h2' := TauCeti.mdifferentiableAt_mvfderiv_apply
      ((S.contMDiff_η_apply hV).contMDiffAt (x := x)) (by simp) (hmd hW)
    rw [hmul, hfun hV hW]
    have h3' := S.mdifferentiableAt_η_apply (contMDiff_mlieBracket hV hW) x
    change mvfderiv I (((fun y ↦ mvfderiv I (fun z ↦ S.η z (W z)) y (V y)) -
      (fun y ↦ mvfderiv I (fun z ↦ S.η z (V z)) y (W y))) -
      (fun y ↦ S.η y (mlieBracket I V W y))) x (U x) = _
    rw [mvfderiv_sub (h1.sub h2') h3', mvfderiv_sub h1 h2']; simp
  have hbrX := mvfderiv_mlieBracket (S.contMDiff_η_apply hX).contMDiffAt (by simp) (hmd hY) (hmd hZ)
  have hbrY := mvfderiv_mlieBracket (S.contMDiff_η_apply hY).contMDiffAt (by simp) (hmd hZ) (hmd hX)
  have hbrZ := mvfderiv_mlieBracket (S.contMDiff_η_apply hZ).contMDiffAt (by simp) (hmd hX) (hmd hY)
  have hjac : S.η x (mlieBracket I (mlieBracket I X Y) Z x) +
      S.η x (mlieBracket I (mlieBracket I Y Z) X x) +
      S.η x (mlieBracket I (mlieBracket I Z X) Y x) = 0 := by
    have hηj := congrArg (S.η x) (jacobi_identity_mlieBracket_apply (I := I)
      (hX.contMDiffAt.of_le (by simp)) (hY.contMDiffAt.of_le (by simp))
      (hZ.contMDiffAt.of_le (by simp)))
    rw [mlieBracket_swap_apply (V := mlieBracket I X Y) (W := Z),
      mlieBracket_swap_apply (V := mlieBracket I Y Z) (W := X),
      mlieBracket_swap_apply (V := mlieBracket I Z X) (W := Y)]
    simp only [map_add, map_neg, map_zero] at hηj ⊢; linarith
  have hXY' := h2 (contMDiff_mlieBracket hX hY) hZ x
  have hYZ' := h2 (contMDiff_mlieBracket hY hZ) hX x
  have hZX' := h2 (contMDiff_mlieBracket hZ hX) hY x
  rw [twoDEta_def] at hXY' hYZ' hZX'
  have hd1 := hderiv hX hY hZ; have hd2 := hderiv hY hZ hX; have hd3 := hderiv hZ hX hY
  rw [threeDPhi]; linarith

private theorem blair_koszul_identity (S : AlmostContactMetricStructure I M)
    {X Y Z : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (x : M) :
    2 * inner ℝ (S.covDerivPhi X Y x) (Z x) =
      S.threeDPhi X (fun y ↦ S.φ y (Y y)) (fun y ↦ S.φ y (Z y)) x - S.threeDPhi X Y Z x +
        inner ℝ (S.normalityTensor Y Z x) (S.φ x (X x)) + S.nijenhuisTwo Y Z x * S.η x (X x) +
        S.twoDEta (fun y ↦ S.φ y (Y y)) X x * S.η x (Z x) -
        S.twoDEta (fun y ↦ S.φ y (Z y)) X x * S.η x (Y x) := by
  have hmd : ∀ {W : Π y : M, TangentSpace I y}, CMDiff ∞ (T% W) → MDiffAt (T% W) x :=
    fun hW ↦ hW.contMDiffAt.mdifferentiableAt (by simp)
  have hηXd := S.mdifferentiableAt_η_apply hX x; have hηYd := S.mdifferentiableAt_η_apply hY x
  have hηZd := S.mdifferentiableAt_η_apply hZ x
  have hcov_lhs : 2 * inner ℝ (S.covDerivPhi X Y x) (Z x) =
      TauCeti.Manifold.koszul I X (fun y ↦ S.φ y (Y y)) Z x +
        TauCeti.Manifold.koszul I X Y (fun y ↦ S.φ y (Z y)) x := by
    rw [covDerivPhi_def, inner_sub_left, S.inner_φ_left, sub_neg_eq_add, mul_add,
      two_inner_leviCivitaConnection_eq_koszul (hmd hX) (S.mdifferentiableAt_φ_apply hY x) (hmd hZ),
      two_inner_leviCivitaConnection_eq_koszul (hmd hX) (hmd hY) (S.mdifferentiableAt_φ_apply hZ x)]
  have hΦ_φY_φZ : (fun y ↦ S.fundamentalForm y (S.φ y (Y y)) (S.φ y (Z y))) =
      fun y ↦ S.fundamentalForm y (Y y) (Z y) := funext fun y ↦ S.fundamentalForm_φ_φ y (Y y) (Z y)
  have hΦ_φZ_X : (fun y ↦ S.fundamentalForm y (S.φ y (Z y)) (X y)) =
      (fun y ↦ inner ℝ (Z y) (X y)) - (fun y ↦ S.η y (Z y)) * (fun y ↦ S.η y (X y)) :=
    funext fun y ↦ by rw [fundamentalForm_def, S.inner_φ_φ']; rfl
  have hΦ_X_φY : (fun y ↦ S.fundamentalForm y (X y) (S.φ y (Y y))) =
      -(fun y ↦ inner ℝ (X y) (Y y)) + (fun y ↦ S.η y (X y)) * (fun y ↦ S.η y (Y y)) :=
    funext fun y ↦ by
      rw [fundamentalForm_def, S.φ_apply_φ, inner_add_right, inner_neg_right, inner_smul_right,
        S.inner_ξ_right]; simp [mul_comm]
  have hd_φZ_X : mvfderiv I (fun y ↦ S.fundamentalForm y (S.φ y (Z y)) (X y)) x (S.φ x (Y x)) =
      mvfderiv I (fun y ↦ inner ℝ (Z y) (X y)) x (S.φ x (Y x)) -
        S.η x (Z x) * mvfderiv I (fun y ↦ S.η y (X y)) x (S.φ x (Y x)) -
        S.η x (X x) * mvfderiv I (fun y ↦ S.η y (Z y)) x (S.φ x (Y x)) := by
    rw [hΦ_φZ_X, mvfderiv_sub (mdiffAt_inner hZ hX x) (hηZd.mul hηXd), mvfderiv_mul hηZd hηXd]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]; ring
  have hd_X_φY : mvfderiv I (fun y ↦ S.fundamentalForm y (X y) (S.φ y (Y y))) x (S.φ x (Z x)) =
      -mvfderiv I (fun y ↦ inner ℝ (X y) (Y y)) x (S.φ x (Z x)) +
        S.η x (X x) * mvfderiv I (fun y ↦ S.η y (Y y)) x (S.φ x (Z x)) +
        S.η x (Y x) * mvfderiv I (fun y ↦ S.η y (X y)) x (S.φ x (Z x)) := by
    rw [hΦ_X_φY, mvfderiv_add (mdiffAt_inner hX hY x).neg (hηXd.mul hηYd), mvfderiv_neg,
      mvfderiv_mul hηXd hηYd]; simp only [add_apply, neg_apply, smul_apply, smul_eq_mul]; ring
  have hK : ∀ (U V : Π y : M, TangentSpace I y),
      (fun y ↦ inner ℝ (S.φ y (U y)) (V y)) = -(fun y ↦ S.fundamentalForm y (U y) (V y)) :=
    fun U V ↦ funext fun y ↦ by rw [Pi.neg_apply, fundamentalForm_def, S.inner_φ_left]
  have hdecomp : ∀ w : TangentSpace I x,
      inner ℝ w (X x) = inner ℝ (S.φ x w) (S.φ x (X x)) + S.η x w * S.η x (X x) := fun w ↦ by
    rw [S.inner_φ_φ']; ring
  have hηφ0 : ∀ (U : Π y : M, TangentSpace I y),
      (fun y ↦ S.η y (S.φ y (U y))) = fun _ ↦ (0 : ℝ) := fun U ↦ funext fun y ↦ S.η_φ y (U y)
  rw [hcov_lhs, TauCeti.Manifold.koszul_apply, TauCeti.Manifold.koszul_apply,
    hK Y Z, hK Z X, mvfderiv_neg, mvfderiv_neg, threeDPhi, threeDPhi, hΦ_φY_φZ, hd_φZ_X, hd_X_φY,
    normalityTensor_def, nijenhuisTorsion_def, nijenhuisTwo_def, twoDEta_def, twoDEta_def,
    twoDEta_def, hηφ0 Y, hηφ0 Z, mvfderiv_const, zero_apply]
  simp only [neg_apply, fundamentalForm_def, S.φ_apply_φ, inner_add_right, inner_neg_right,
    inner_smul_right, inner_add_left, inner_sub_left, inner_smul_left, S.inner_ξ_right,
    S.inner_ξ_left, S.η_φ, hdecomp (mlieBracket I (fun y ↦ S.φ y (Y y)) Z x),
    hdecomp (mlieBracket I Y (fun y ↦ S.φ y (Z y)) x), RCLike.conj_to_real]
  rw [mlieBracket_swap_apply (V := fun y ↦ S.φ y (Z y)) (W := X),
    mlieBracket_swap_apply (V := Z) (W := X),
    mlieBracket_swap_apply (V := fun y ↦ S.φ y (Y y)) (W := X),
    mlieBracket_swap_apply (V := fun y ↦ S.φ y (Z y)) (W := Y),
    S.inner_φ_right x (mlieBracket I X Z x) (Y x),
    S.inner_φ_right x (-mlieBracket I X Z x) (Y x)]
  simp only [inner_neg_left, map_neg, neg_neg]; ring

/-- **Sasakian characterization (`α`-Sasakian form)**: an almost contact metric structure on a
Hausdorff finite-dimensional manifold is Sasakian if and only if it is `1`-Sasakian. -/
theorem isSasakian_iff_isAlphaSasakian_one [T2Space M] (S : AlmostContactMetricStructure I M) :
    S.IsSasakian ↔ S.IsAlphaSasakian (fun _ ↦ 1) := by
  constructor
  · rintro ⟨hc, hn⟩; rw [isAlphaSasakian_iff]
    refine ⟨contMDiff_const, fun X Y hX hY x ↦ ext_inner_right ℝ fun z ↦ ?_⟩
    obtain ⟨Z, hZ, hZz⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ z
    have hbk := S.blair_koszul_identity hX hY hZ x; have h2 := S.isContactMetric_iff_twoDEta.mp hc
    have hφY : CMDiff ∞ (T% fun y ↦ S.φ y (Y y)) := S.contMDiff_φ_apply hY
    have hφZ : CMDiff ∞ (T% fun y ↦ S.φ y (Z y)) := S.contMDiff_φ_apply hZ
    rw [threeDPhi_eq_zero_of_isContactMetric hc hX hφY hφZ x,
      threeDPhi_eq_zero_of_isContactMetric hc hX hY hZ x,
      hn hY hZ x, hn.nijenhuisTwo_eq_zero hY hZ x, h2 hφY hX x, h2 hφZ hX x,
      fundamentalForm_def, fundamentalForm_def, S.inner_φ_φ', S.inner_φ_φ'] at hbk
    simp only [inner_zero_left, zero_sub, zero_mul, add_zero, one_smul,
      inner_sub_left, inner_smul_left, S.inner_ξ_left, RCLike.conj_to_real] at hbk ⊢
    rw [hZz, real_inner_comm (X x) (Y x), real_inner_comm (X x) z] at hbk; linarith
  · intro h; refine ⟨fun X Y hX hY x ↦ ?_, h.isNormal⟩
    rw [S.extDerivEta_eq_covDerivEta hX hY x, h.covDerivEta_eq X hY x, h.covDerivEta_eq Y hX x,
      fundamentalForm_def]
    simp only [Pi.zero_apply, zero_mul, add_zero]
    rw [S.inner_φ_left, S.inner_φ_left, S.inner_φ_right x (Y x) (X x),
      real_inner_comm (X x) (S.φ x (Y x))]; ring

/-- **Sasakian characterization (covariant-derivative form)**: an almost contact metric structure
on a Hausdorff finite-dimensional manifold is Sasakian if and only if
`(∇_X φ) Y = ⟪X, Y⟫ ξ - η(Y) X` for all smooth vector fields `X, Y`. -/
theorem isSasakian_iff_covDerivPhi [T2Space M] (S : AlmostContactMetricStructure I M) :
    S.IsSasakian ↔ ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
      S.covDerivPhi X Y x = inner ℝ (X x) (Y x) • S.ξ x - S.η x (Y x) • X x := by
  rw [S.isSasakian_iff_isAlphaSasakian_one, isAlphaSasakian_iff]; simp [contMDiff_const]

namespace IsSasakian
variable [T2Space M] {S : AlmostContactMetricStructure I M}

/-- On a Sasakian manifold, `(∇_X φ) Y = ⟪X, Y⟫ ξ - η(Y) X` for smooth vector fields. -/
theorem covDerivPhi_eq (h : S.IsSasakian) {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivPhi X Y x = inner ℝ (X x) (Y x) • S.ξ x - S.η x (Y x) • X x :=
  (S.isSasakian_iff_covDerivPhi.mp h) hX hY x

/-- On a Sasakian manifold, `∇_u ξ = -φ u` for every tangent vector `u`. -/
theorem covDeriv_ξ (h : S.IsSasakian) (x : M) (u : TangentSpace I x) :
    leviCivitaConnection I M S.ξ x u = -S.φ x u := by
  simpa using (S.isSasakian_iff_isAlphaSasakian_one.mp h).covDeriv_ξ x u

/-- On a Sasakian manifold, `(∇_X η)(Y) = ⟪X, φ Y⟫` for all smooth vector fields `Y`. -/
theorem covDerivEta_eq (h : S.IsSasakian) (X : Π x : M, TangentSpace I x)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivEta X Y x = inner ℝ (X x) (S.φ x (Y x)) := by
  rw [S.covDerivEta_eq_inner_covDeriv_ξ X hY x, h.covDeriv_ξ, inner_neg_left, S.inner_φ_left,
    neg_neg]

end IsSasakian
end SasakianChar

/-! ### `K`-Contact Manifolds and Characterization -/

/-- A *`K`-contact manifold* is a contact metric manifold whose Reeb field `ξ` is Killing. -/
@[expose] def IsKContact (S : AlmostContactMetricStructure I M) : Prop :=
  S.IsContactMetric ∧ IsKillingField I S.ξ

/-- Unfolding lemma for `AlmostContactMetricStructure.IsKContact`. -/
theorem isKContact_def (S : AlmostContactMetricStructure I M) :
    S.IsKContact ↔ S.IsContactMetric ∧ IsKillingField I S.ξ := Iff.rfl

/-- Characterization of `K`-contact structures as contact metric structures with Killing `ξ`. -/
@[simp, grind =]
theorem isKContact_iff (S : AlmostContactMetricStructure I M) :
    S.IsKContact ↔ S.IsContactMetric ∧ IsKillingField I S.ξ := Iff.rfl

/-- **Characterization of `K`-contact manifolds**: a contact metric manifold is `K`-contact if
and only if `∇_u ξ = -φ u` for every tangent vector `u`. -/
theorem IsContactMetric.isKContact_iff_covDeriv_ξ [FiniteDimensional ℝ E] [T2Space M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {S : AlmostContactMetricStructure I M} (hc : S.IsContactMetric) :
    S.IsKContact ↔
      ∀ (x : M) (u : TangentSpace I x), leviCivitaConnection I M S.ξ x u = -S.φ x u := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero I (M := M)
  have hdiff : ∀ (x : M) (u v : TangentSpace I x),
      inner ℝ (leviCivitaConnection I M S.ξ x u) v -
        inner ℝ (leviCivitaConnection I M S.ξ x v) u = 2 * inner ℝ u (S.φ x v) := by
    intro x u v
    obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
    obtain ⟨Y, hY, hYv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
    have hcm := hc hX hY x
    rw [S.extDerivEta_eq_covDerivEta hX hY x, S.covDerivEta_eq_inner_covDeriv_ξ X hY x,
      S.covDerivEta_eq_inner_covDeriv_ξ Y hX x, fundamentalForm_def, hXu, hYv] at hcm; linarith
  constructor
  · intro hk x u; refine ext_inner_right ℝ fun v ↦ ?_
    have hskew := hk.2.inner_covariantDerivative_eq_neg hmc ht x v u; have hd := hdiff x u v
    rw [real_inner_comm (leviCivitaConnection I M S.ξ x u) v] at hskew
    rw [inner_neg_left, S.inner_φ_left]; linarith
  · intro hnabla
    refine ⟨hc, (hmc.isKillingField_iff ht).mpr ⟨S.contMDiff_ξ, fun x u v ↦ ?_⟩⟩
    rw [hnabla x u, hnabla x v, inner_neg_left, inner_neg_right, S.inner_φ_left, neg_neg]

/-- Every Sasakian manifold is `K`-contact. -/
theorem IsSasakian.isKContact [FiniteDimensional ℝ E] [T2Space M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {S : AlmostContactMetricStructure I M} (h : S.IsSasakian) : S.IsKContact :=
  h.1.isKContact_iff_covDeriv_ξ.mpr h.covDeriv_ξ

end ContactMetric
end AlmostContactMetricStructure

/-! ### Positive and Negative Witnesses -/

/-- Positive witness: the canonical Sasakian structure on `S²ⁿ⁺¹` is Sasakian. -/
theorem isSasakian_stdSphereSasakianStructure (n : ℕ) :
    (stdSphereSasakianStructure n).IsSasakian :=
  (stdSphereSasakianStructure n).isSasakian_iff_isAlphaSasakian_one.mpr
    (isAlphaSasakian_one_stdSphereSasakianStructure n)

/-- Positive witness: the canonical Sasakian structure on `S²ⁿ⁺¹` is contact metric. -/
theorem isContactMetric_stdSphereSasakianStructure (n : ℕ) :
    (stdSphereSasakianStructure n).IsContactMetric := (isSasakian_stdSphereSasakianStructure n).1

/-- Positive witness: the canonical Sasakian structure on `S²ⁿ⁺¹` is `K`-contact. -/
theorem isKContact_stdSphereSasakianStructure (n : ℕ) :
    (stdSphereSasakianStructure n).IsKContact :=
  (isSasakian_stdSphereSasakianStructure n).isKContact

/-- Negative witness: the standard flat cosymplectic structure on `ℝ³` is not Sasakian. -/
theorem not_isSasakian_standardCosymplecticR3 : ¬ standardCosymplecticR3.IsSasakian := fun h ↦
  not_isAlphaSasakian_one_standardCosymplecticR3
    (standardCosymplecticR3.isSasakian_iff_isAlphaSasakian_one.mp h)

/-- Negative witness: the standard flat cosymplectic structure on `ℝ³` is not contact metric. -/
theorem not_isContactMetric_standardCosymplecticR3 : ¬ standardCosymplecticR3.IsContactMetric :=
  fun h ↦ not_isSasakian_standardCosymplecticR3 ⟨h, isNormal_standardCosymplecticR3⟩

/-- Negative witness: the standard flat cosymplectic structure on `ℝ³` is not `K`-contact. -/
theorem not_isKContact_standardCosymplecticR3 : ¬ standardCosymplecticR3.IsKContact :=
  fun h ↦ not_isContactMetric_standardCosymplecticR3 h.1

end TauCeti.Manifold
